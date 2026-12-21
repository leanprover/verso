/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.NumberedBox
public import VersoStem.SideBySide
public meta import VersoStem.NumberedBox
public meta import VersoStem.SideBySide
public meta import Verso.Doc.Elab.Block
public meta import VersoStem.LengthSyntax

set_option doc.verso true

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Doc.Html (HtmlT)
open Verso.Genre (AnyStem)
open Verso.Output
open Verso.Multi

namespace Verso.Stem

/-!
This module contains a library for implementing _multi-boxes_, which are numbered boxes whose
content is in side-by-side sub-boxes. The paradigmatic example is multifigures, whose content is
subfigures. Sub-boxes are numbered with their multi-box's number followed by a letter, such as 3a,
and each has its own caption. The sub-boxes are laid out like the children of a row, and they are
laid out vertically in narrow HTML views.

A sub-box's natural width is its {lit}`width` argument, or else the width of its content, which is
then an image or diagram with an inherent size. A sub-box with a {lit}`width` lays out its blocks
in that width.

A given multi-box and its sub-boxes belong to the same series of numbered boxes, such as figures.

Each series of multi-boxes has four parts besides its {lit}`NumberedSeries`:
1. A block extension for the multi-box that takes the series, an optional tag, the layout, the name
   of the sub-boxes' directive and an optional source location. The helpers {lit}`multiBoxData`,
   {lit}`multiBoxHtml` and {lit}`multiBoxFloat` implement the common case.
2. A block extension for the sub-boxes that takes the series, an optional tag, an optional width,
   the names of the sub-boxes' and the multi-box's directives and an optional source location. The
   helpers {lit}`subBoxData`, {lit}`subBoxTraverse`, {lit}`subBoxHtml` and {lit}`subBoxTeX`
   implement it.
3. A directive for the multi-box, which is {lit}`multiBox` applied to its block extension's name,
   the series, its own name and the sub-boxes' directive's name.
4. A directive for the sub-boxes, which is {lit}`subBox` applied to their block extension's name,
   the series, their own name and the multi-box's directive's name.

Multi-boxes and sub-boxes share their series' domain, so the series' reference role finds them both.
The definitions of {lit}`Block.multifigure`, {lit}`Block.subfigure`, {lit}`multifigure` and
{lit}`subfigure` are examples.

In TeX, sub-boxes' captions use the {lit}`subcaption` package's {lit}`\subcaption`, which takes its
style from the float that contains it.
-/

/--
The data of a multi-box: a numbered box's data, its layout and its sub-boxes' directive's name.
-/
public def multiBoxData
    (series : NumberedSeries) (tag : Option String) (layout : RowConfig) (sub : String)
    (location : Option SourceLoc := none)
    : Json :=
  numberedBoxData series tag location |>.setObjVal! "layout" (toJson layout) |>.setObjVal! "sub" sub

/--
The data of a sub-box: a numbered box's data, its width, and the names of its directive and its
multi-box's directive.
-/
public def subBoxData
    (series : NumberedSeries) (tag : Option String) (width : Option Length)
    (directive parent : String)
    (location : Option SourceLoc := none)
    : Json :=
  numberedBoxData series tag location
    |>.setObjVal! "width" (toJson width)
    |>.setObjVal! "directive" directive
    |>.setObjVal! "parent" parent

/-- A sub-box's {lit}`width` argument, if it has one. -/
def subBoxGivenWidth (data : Json) : Option Length :=
  (data.getObjValAs? (Option Length) "width").toOption.join

/--
A sub-box's natural width. It's the sub-box's {lit}`width` argument, or else the width of its
content, which must be an image or diagram with an inherent size. The name of the sub-boxes'
directive is for error messages.
-/
def subBoxWidth (sub : String) (data : Json) (content : Array (Doc.Block AnyStem))
    : Except String Length :=
  match subBoxGivenWidth data with
  | some width => .ok width
  | none =>
    let problem :=
      s!"`{sub}` blocks need a `width` unless they hold only an image or diagram with an inherent \
        size, besides their caption"
    match content.filter (captionContent? · |>.isNone) with
    | #[b] => (pictureWidth? s!"`{sub}` blocks" b).getD (.error problem)
    | _ => .error problem

/--
The natural widths of a multi-box's sub-boxes and their factors, which relate their widths to that
of the first one. Problems are reported at the location of the sub-box that they concern, or of the
multi-box.
-/
def subBoxLayout [Monad m] [MonadBuildLog m] (data : Json) (subs : Array (Doc.Block AnyStem))
    : m (Option (Array (Length × Rat))) := do
  let sub := (data.getObjValAs? String "sub").toOption.getD "subbox"
  let mut widths := #[]
  for b in subs do
    let .other box content := unwrapBlock b
      | reportError s!"Expected a `{sub}` block" (numberedBoxLocation data); return none
    let box := StemGenre.toBlock box
    match subBoxWidth sub box.data content with
    | .ok width => widths := widths.push width
    | .error problem => reportError problem (numberedBoxLocation box.data); return none
  match rowFactors widths with
  | .ok factors => return some (widths.zip factors)
  | .error e =>
    let loc :=
      e.child?.bind (subs[·]?)
        |>.bind fun
          | .other box _ => numberedBoxLocation (StemGenre.toBlock box).data
          | _ => none
    reportError e.message (loc <|> numberedBoxLocation data)
    return none

/-- The layout of a multi-box's sub-boxes, from its data. -/
def multiBoxLayout (data : Json) : RowConfig :=
  (data.getObjValAs? RowConfig "layout").toOption.getD {}

/--
A sub-box's ID and blocks, if the block is a sub-box. The multi-box renders its sub-boxes' contents
and captions itself.
-/
def subBoxParts? (b : Doc.Block AnyStem) : Option (InternalId × Json × Array (Doc.Block AnyStem)) :=
  match unwrapBlock b with
  | .other box content =>
    let box := StemGenre.toBlock box
    box.id.map (·, box.data, content)
  | _ => none

/--
Renders a multi-box as an HTML figure. Its sub-boxes are side by side, with their contents in one
row and their captions in the row below.
-/
public def multiBoxHtml : BlockToHtml AnyStem BoxHtmlM :=
  numberedBoxHtmlWith fun goI goB data subs => do
    let some layout ← subBoxLayout data subs
      | return .empty
    let st ← HtmlT.state
    let children ←
      (subs.zip layout).filterMapM fun (b, width, k) => do
        let some (id, subData, content) := subBoxParts? b
          | pure none
        let .ok (series, _) := numberedBoxSeriesAndTag subData
          | pure none
        let caption ← numberedBoxCaptionHtml goI goB id series content
        let body ← (.seq ·) <$> (content.filter (captionContent? · |>.isNone)).mapM goB
        let attrs := #[("class", "verso-numbered-box")] ++ st.htmlId id
        pure (some (width, k, attrs, body, caption))
    pure (captionedGridHtml (multiBoxLayout data) children)

/--
Renders a multi-box as a TeX float in the given environment, such as {lit}`figure`. Its sub-boxes
are side by side, with their contents in one line and their captions in the line below. A sub-box
without a {lit}`width` scales its picture to its column.
-/
public def multiBoxFloat (environment : String) : BlockToTeX AnyStem (BuildLogT IO) :=
  numberedBoxTeXWith s!"\\begin\{{environment}}[tbp]" s!"\\end\{{environment}}"
    fun goI goB data subs =>
      Verso.Doc.TeX.withBlocksNotAsParagraphs do
        let some layout ← subBoxLayout data subs
          | return .empty
        let children ←
          (subs.zip layout).filterMapM fun (b, width, k) => do
            let some (id, subData, content) := subBoxParts? b
              | pure none
            let label ← numberedBoxLabelTeX id
            let text := (← numberedBoxCaptionTeX goI goB content).getD .empty
            let body ←
              match subBoxGivenWidth subData, content.filter (captionContent? · |>.isNone) with
              | none, #[picture] => fitToLineTeX <$> goB (pictureInline (unwrapConcat picture))
              | _, rest => (.seq ·) <$> rest.mapM goB
            pure (some (width, k, body, .seq #[.raw "\\subcaption{", text, .raw "}", label]))
        pure (captionedGridTeX (multiBoxLayout data) children)

/--
The multi-box that directly contains the box with the given ID, if the innermost numbered box that
contains it is a multi-box.

The traversal context includes the box itself, and a block can appear twice in it: before and after
traversal assigns its ID.
-/
def parentMultiBox? (ctx : TraverseContext) (self : InternalId) : Option InternalId := do
  let (id, b) ←
    ctx.blockContext.reverse.findSome? fun
      | .other b =>
        match b.id with
        | some id => if id != self && (numberedBoxSeries? b).isSome then some (id, b) else none
        | none => none
      | _ => none
  -- Multi-boxes' data names their sub-boxes' directive.
  if (b.data.getObjValAs? String "sub").isOk then some id else none

/--
Traverses a sub-box, which is numbered under its multi-box once the multi-box has a number. A
sub-box outside a multi-box isn't numbered.
-/
public def subBoxTraverse : BlockTraversal AnyStem := fun id data content => do
  let some parent := parentMultiBox? (← read) id
    | pure none
  if ((← get).numberOf? parent).isNone then return none
  numberedBoxTraverseUnder (some parent) id data content

/-- The CSS of sub-boxes in HTML. -/
public def subBoxCss : String :=
  r#"
figure.verso-numbered-box figure.verso-numbered-box {
  margin: 0;
}
figure.verso-numbered-box figure.verso-numbered-box > figcaption {
  text-align: center;
}
"#

/-- Reports sub-boxes that aren't numbered because they aren't in a multi-box. -/
def checkSubBoxParent
    [Monad m] [MonadBuildLog m] (state : TraverseState) (id : InternalId) (data : Json)
    : m Unit := do
  if (state.subLabel? id).isNone then
    let directive := (data.getObjValAs? String "directive").toOption.getD "subbox"
    let parent := (data.getObjValAs? String "parent").toOption.getD "multi-box"
    reportError s!"`{directive}` blocks must be directly inside a `{parent}`"
      (numberedBoxLocation data)

/--
Renders a sub-box as an HTML figure, whose caption starts with its letter, such as (a). The
multi-box scales its pictures.
-/
public def subBoxHtml : BlockToHtml AnyStem BoxHtmlM := fun goI goB id data content => do
  checkSubBoxParent (← HtmlT.state) id data
  numberedBoxHtml goI goB id data content

/--
Renders a sub-box as a {lit}`subcaptionblock` as wide as the line. A sub-box without a {lit}`width`
scales its picture to the line.
-/
public def subBoxTeX : BlockToTeX AnyStem (BuildLogT IO) := fun goI goB id data content => do
  checkSubBoxParent (← Doc.TeX.state) id data
  numberedBoxTeXWith "\\begin{subcaptionblock}{\\linewidth}" "\\end{subcaptionblock}"
    (fun _ goB data content => do
      match subBoxGivenWidth data, content with
      | none, #[picture] => fitToLineTeX <$> goB (pictureInline (unwrapConcat picture))
      | _, _ => (.seq ·) <$> content.mapM goB)
    goI goB id data content

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

/-- The arguments of a multi-box's directive. -/
public structure MultiBoxArgs where
  /-- The tag that references use. -/
  tag : Option String := none
  /-- The layout of the sub-boxes. -/
  layout : RowConfig := {}

public meta instance [MonadLog m] [MonadOptions m] [AddMessageContext m] [MonadFileMap m]
    : FromArgs MultiBoxArgs m where
  fromArgs := MultiBoxArgs.mk <$> .named `tag .string true <*> FromArgs.fromArgs

/-- The arguments of a sub-box's directive. -/
public structure SubBoxArgs where
  /-- The tag that references use. -/
  tag : Option String := none
  /-- The sub-box's width. Without one, its content is a picture, which gives its width. -/
  width : Option Length := none

public meta instance [MonadLog m] [MonadOptions m] [AddMessageContext m] [MonadFileMap m]
    : FromArgs SubBoxArgs m where
  fromArgs := SubBoxArgs.mk <$> .named `tag .string true <*> .named `width .length true

end

/--
The expander of the directive for a series' multi-boxes, which makes multi-boxes with the given
block extension. Multi-boxes must have exactly one {lit}`caption`, and their other blocks must be
sub-boxes. The names of the multi-box's directive and the sub-boxes' directive are for error
messages.
-/
public meta def multiBox (block : Name) (series : NumberedSeries) (directive sub : Name)
    : IncrementalDirectiveExpanderOf MultiBoxArgs
  | { tag, layout }, stxs => do
    let name := directive.getString!
    checkOneCaption name stxs
    let mut subs := 0
    for stx in stxs do
      if ← isDirective sub stx.raw then
        subs := subs + 1
      else
        unless ← isDirective ``caption stx.raw do
          throwErrorAt stx
            "`{name}` blocks may contain only a {.ofConstName ``caption} and {.ofConstName sub} \
              blocks"
    if subs == 0 then
      throwError "`{name}` blocks must contain at least one {.ofConstName sub}"
    let location ← directiveLocation
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other
          ($(mkCIdent block) $(quote series) $(quote tag) $(quote layout) $(quote sub.getString!)
            $location)
          $xs)

/--
The expander of the directive for a series' sub-boxes, which makes sub-boxes with the given block
extension. Sub-boxes must have exactly one {lit}`caption`. The names of the sub-boxes' directive and
the multi-box's directive are for error messages.
-/
public meta def subBox (block : Name) (series : NumberedSeries) (directive parent : Name)
    : IncrementalDirectiveExpanderOf SubBoxArgs
  | { tag, width }, stxs => do
    checkOneCaption directive.getString! stxs
    let location ← directiveLocation
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other
          ($(mkCIdent block) $(quote series) $(quote tag) $(quote width)
            $(quote directive.getString!) $(quote parent.getString!) $location)
          $xs)

public section
/-- A figure made of subfigures side by side, which is a TeX {lit}`figure` float. -/
block_extension Block.multifigure (series : NumberedSeries) (tag : Option String)
    (layout : RowConfig) (sub : String) (location : Option SourceLoc := none) where
  data := multiBoxData series tag layout sub location
  traverse := numberedBoxTraverse
  toHtml := some multiBoxHtml
  toTeX := some (multiBoxFloat "figure")
  extraCss := [numberedBoxCss, sideBySideCss, captionedGridCss]
  usePackages := ["\\usepackage{subcaption}", "\\usepackage{adjustbox}"]
  preamble := [captionedGridPreamble]

/-- A subfigure, which is part of a multifigure. -/
block_extension Block.subfigure (series : NumberedSeries) (tag : Option String)
    (width : Option Length) (directive parent : String) (location : Option SourceLoc := none) where
  data := subBoxData series tag width directive parent location
  traverse := subBoxTraverse
  toHtml := some subBoxHtml
  toTeX := some subBoxTeX
  extraCss := [numberedBoxCss, subBoxCss]
  usePackages := ["\\usepackage{subcaption}", "\\usepackage{adjustbox}"]
end

/--
A subfigure, which is part of a multifigure. It has a caption, and its content is an image or
diagram with an inherent size, or blocks that are laid out in its {lit}`width`.
-/
@[directive]
public meta def subfigure : IncrementalDirectiveExpanderOf SubBoxArgs :=
  subBox ``Block.subfigure figureSeries decl_name% `Verso.Stem.multifigure

/--
A figure made of subfigures side by side, with its own caption. The subfigures are numbered with the
figure's number followed by a letter, such as 3a.

The subfigures are laid out like the children of a row, and the layout takes a row's arguments:
{lit}`align`, {lit}`gap`, {lit}`minScale` and {lit}`scaleUp`.
-/
@[directive]
public meta def multifigure : IncrementalDirectiveExpanderOf MultiBoxArgs :=
  multiBox ``Block.multifigure figureSeries decl_name% ``subfigure
