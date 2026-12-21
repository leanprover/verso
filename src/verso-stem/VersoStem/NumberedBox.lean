/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Numbering
public meta import VersoStem.Numbering
public meta import Verso.Doc.Elab.Block
public meta import Lean.DocString.View
public meta import VersoStem.Traverse

set_option doc.verso true

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Doc.Html (HtmlT)
open Verso.Genre (AnyStem)
open Verso.Output
open Verso.Multi

namespace Verso.Stem

/-!
Numbered boxes: blocks with a number and a caption, such as figures and tables. They are figures in
HTML and floats in TeX.

Each numbered box belongs to a series, such as figures or tables, which a {lit}`NumberedSeries`
describes.

Each series has three parts besides its {lit}`NumberedSeries`:
1. A block extension that takes a {lit}`NumberedSeries`, an optional tag and an optional source
   location. It renders the boxes and says what TeX packages and preamble items they need. The
   helpers {lit}`numberedBoxData`, {lit}`numberedBoxTraverse`, {lit}`numberedBoxHtml`,
   {lit}`numberedBoxFloat` and {lit}`numberedBoxCss` implement the common case.
2. A directive, which is {lit}`numberedBox` applied to the block extension's name and the series.
   The series' domain is the directive's full name by default.
3. A reference role, which is {lit}`numberedRefRole` applied to the series' domain.

The definitions of {lit}`Block.figure`, {lit}`figure` and {lit}`figureRef` are examples.
-/

public meta instance : Quote CaptionPlacement where
  quote
    | .above => Syntax.mkCApp ``CaptionPlacement.above #[]
    | .below => Syntax.mkCApp ``CaptionPlacement.below #[]

/-- A series of numbered boxes, such as figures. -/
public structure NumberedSeries where
  /--
  The domain of references to the series' boxes. By default, it's the full name of the definition
  that the series is written in, which is usually its directive.
  -/
  domain : Name := by exact decl_name%
  /--
  The counter that numbers the boxes. Series that share a counter are numbered together. A series
  without one uses its domain as its counter.
  -/
  counter : Option Name := none
  /-- What references call the boxes. -/
  name : NumberedName
  /-- Where the caption goes, unless the genre chooses otherwise for the counter. -/
  caption : CaptionPlacement := .below
deriving Repr, ToJson, FromJson

/-- The counter that numbers a series' boxes. -/
public def NumberedSeries.counterName (series : NumberedSeries) : Name :=
  series.counter.getD series.domain

public meta instance : Quote NumberedSeries where
  quote k :=
    Syntax.mkCApp ``NumberedSeries.mk
      #[quote k.domain, quote k.counter, quote k.name, quote k.caption]

/-- The key of the boxes' caption placements in the traversal state. -/
abbrev captionsKey : Lean.Name := `Verso.Stem.captions

/-- Where each numbered box's caption goes, which is empty at first. -/
def captionPlacements (state : TraverseState) : Array (InternalId × CaptionPlacement) :=
  match state.get? captionsKey with
  | some (.ok s) => s
  | _ => #[]

/-- Where the caption of the numbered box with the given ID goes, if traversal has chosen it. -/
public def TraverseState.captionPlacement? (state : TraverseState) (id : InternalId)
    : Option CaptionPlacement :=
  (captionPlacements state).find? (·.1 == id) |>.map (·.2)

/--
Records where the caption of the box with the given ID goes, which is the context's choice for the
counter or else the series'.
-/
def placeCaption
    [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m]
    (id : InternalId) (series : NumberedSeries)
    : m Unit := do
  let placement := (← read).captionPlacements.find? series.counterName |>.getD series.caption
  let placements := captionPlacements (← get)
  unless placements.contains (id, placement) do
    modify (·.set captionsKey (placements.filter (·.1 != id) |>.push (id, placement)))

/-- The block inside any one-element {name}`Doc.Block.concat`s, which wrap directives' blocks. -/
public partial def unwrapBlock : Doc.Block AnyStem → Doc.Block AnyStem
  | .concat #[b] => unwrapBlock b
  | b => b

public section
/--
A numbered box's caption.

The caption directive is meant to be inside a numbered box, which places the caption. Elsewhere, the
caption's content is shown as it is.
-/
block_extension Block.caption where
  data := .null
  traverse _ _ _ := pure none
  toHtml := some fun _ goB _ _ content => content.mapM goB
  toTeX := some fun _ goB _ _ content => (.seq ·) <$> content.mapM goB
end

/-- The content of a caption block, if the block is one. -/
public def captionContent? (b : Doc.Block AnyStem) : Option (Array (Doc.Block AnyStem)) :=
  match unwrapBlock b with
  | .other b content => if (StemGenre.toBlock b).name == ``Block.caption then some content else none
  | _ => none

/--
A caption's content as inline elements, if it's a single paragraph.

Single paragraphs can follow a box's name and number on one line, and they can go in TeX's
{lit}`\caption`.
-/
def captionInlines? (content : Array (Doc.Block AnyStem)) : Option (Array (Doc.Inline AnyStem)) :=
  match content.map unwrapBlock with
  | #[.para inlines] => some inlines
  | _ => none

/-- The data of a numbered box: its series, its tag and its location in the source. -/
public def numberedBoxData
    (series : NumberedSeries) (tag : Option String) (location : Option SourceLoc := none)
    : Json :=
  json% { "series": $series, "tag": $tag, "location": $location }

/-- The location in the source of a numbered box, from its data. -/
public def numberedBoxLocation (data : Json) : Option SourceLoc :=
  (data.getObjValAs? (Option SourceLoc) "location").toOption.join

/-- The series and tag in a numbered box's data. -/
public def numberedBoxSeriesAndTag (data : Json)
    : Except String (NumberedSeries × Option String) := do
  let series ← data.getObjValAs? NumberedSeries "series"
  let tag := (data.getObjValAs? (Option String) "tag").toOption.join
  return (series, tag)

/-- The series of a numbered box, if the block is one. -/
public def numberedBoxSeries? (b : Block) : Option NumberedSeries :=
  (numberedBoxSeriesAndTag b.data).toOption.map (·.1)

/--
Traverses a numbered box: it numbers the box, makes it a target of references by its tag, and
chooses where its caption goes. The search box shows the caption's paragraphs.

A box with a parent is numbered under it, such as 3a. A box without one is numbered with its series'
counter.
-/
public def numberedBoxTraverseUnder (parent? : Option InternalId)
    : BlockTraversal AnyStem := fun id data content => do
  let .ok (series, tag?) := numberedBoxSeriesAndTag data
    | reportError "Expected a series in a numbered box's JSON"; pure none
  let text :=
    match content.findSome? captionContent? with
    | some cap =>
      " ".intercalate (cap.toList.filterMap fun
        | .para inlines => some (inlinesPlainText inlines)
        | _ => none)
    | none => ""
  let _ ← registerNumbered id series.domain series.counterName series.name tag? text parent?
  placeCaption id series
  pure none

/--
Traverses a numbered box: it numbers the box with its series' counter, makes it a target of
references by its tag, and chooses where its caption goes. The search box shows the caption's
paragraphs.
-/
public def numberedBoxTraverse : BlockTraversal AnyStem := numberedBoxTraverseUnder none

/-- The CSS of numbered boxes in HTML. -/
public def numberedBoxCss : String :=
  r#"
figure.verso-numbered-box {
  margin-inline: 0;
}
figure.verso-numbered-box > figcaption .verso-numbered-box-label {
  font-weight: bold;
}
"#

/-- The monad that numbered boxes are rendered to HTML in. -/
public abbrev BoxHtmlM := ReaderT AllRemotes (BuildLogT IO)

/--
Renders a numbered box's caption as an HTML {lit}`figcaption`, or as nothing if the box has no
caption. The caption starts with the series' name and the box's number, or with its letter if it's
numbered under a parent, such as (a).
-/
public def numberedBoxCaptionHtml
    (goI : Doc.Inline AnyStem → HtmlT AnyStem BoxHtmlM Html)
    (goB : Doc.Block AnyStem → HtmlT AnyStem BoxHtmlM Html) (id : InternalId)
    (series : NumberedSeries) (content : Array (Doc.Block AnyStem))
    : HtmlT AnyStem BoxHtmlM Html :=
  open Verso.Output.Html in
  do
    let st ← HtmlT.state
    let labelText :=
      match st.subLabel? id with
      | some letter => s!"({letter})"
      | none => s!"{series.name.htmlName} {(st.numberOf? id).getD "?"}."
    let label := html%{<span class="verso-numbered-box-label">{Lean.Html.text labelText}</span>}
    match content.findSome? captionContent? with
    | none => pure .empty
    | some cap =>
      match captionInlines? cap with
      | some inlines => do pure html%{<figcaption>{label} {← inlines.mapM goI}</figcaption>}
      | none => do pure html%{<figcaption>{label}{← cap.mapM goB}</figcaption>}

/--
Renders a numbered box as an HTML figure, with the given rendering of its content other than its
caption. Its caption goes above or below its content.
-/
public def numberedBoxHtmlWith
    (body : (Doc.Inline AnyStem → HtmlT AnyStem BoxHtmlM Html)
      → (Doc.Block AnyStem → HtmlT AnyStem BoxHtmlM Html) → Json → Array (Doc.Block AnyStem)
      → HtmlT AnyStem BoxHtmlM Html)
    : BlockToHtml AnyStem BoxHtmlM :=
  open Verso.Output.Html in
  fun goI goB id data content => do
    let .ok (series, _) := numberedBoxSeriesAndTag data
      | reportError "Expected a series in a numbered box's JSON" *> pure .empty
    let st ← HtmlT.state
    let caption ← numberedBoxCaptionHtml goI goB id series content
    let body ← body goI goB data (content.filter (captionContent? · |>.isNone))
    let placement := (st.captionPlacement? id).getD series.caption
    let inner := if placement == .above then #[caption, body] else #[body, caption]
    pure html%{<figure class="verso-numbered-box" {...st.htmlId id}>{inner}</figure>}

/--
Renders a numbered box as an HTML figure. Its caption, which starts with the series' name and the
box's number, goes above or below its content.
-/
public def numberedBoxHtml : BlockToHtml AnyStem BoxHtmlM :=
  numberedBoxHtmlWith fun _ goB _ content => (.seq ·) <$> content.mapM goB

/-- The TeX label of the numbered box with the given ID, or nothing if it has none. -/
public def numberedBoxLabelTeX (id : InternalId)
    : Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX := do
  match (← Doc.TeX.state).numberedLabel? id with
  | some label => pure <| .raw s!"\\label\{{label}}"
  | none => pure .empty

/-- Renders the text of a numbered box's caption in TeX, if the box has a caption. -/
public def numberedBoxCaptionTeX
    (goI : Doc.Inline AnyStem → Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX)
    (goB : Doc.Block AnyStem → Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX)
    (content : Array (Doc.Block AnyStem))
    : Doc.TeX.TeXT AnyStem (BuildLogT IO) (Option Output.TeX) :=
  content.findSome? captionContent?
    |>.mapM fun cap =>
      match captionInlines? cap with
      | some inlines => (.seq ·) <$> inlines.mapM goI
      | none => Verso.Doc.TeX.withBlocksNotAsParagraphs <| (.seq ·) <$> cap.mapM goB

/--
Renders a numbered box in TeX, between the given beginning and end and with the given rendering of
its content other than its caption. The caption and label go above or below the content.
-/
public def numberedBoxTeXWith
    (begin «end» : String)
    (body : (Doc.Inline AnyStem → Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX)
      → (Doc.Block AnyStem → Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX) → Json
      → Array (Doc.Block AnyStem)
      → Doc.TeX.TeXT AnyStem (BuildLogT IO) Output.TeX)
    : BlockToTeX AnyStem (BuildLogT IO) :=
  open Verso.Output.TeX in
  fun goI goB id data content => do
    let .ok (series, _) := numberedBoxSeriesAndTag data
      | reportError "Expected a series in a numbered box's JSON" *> pure .empty
    let st ← Doc.TeX.state
    let label ← numberedBoxLabelTeX id
    let caption :=
      match ← numberedBoxCaptionTeX goI goB content with
      | none => .empty
      | some captionText => .seq #[.raw "\\caption{", captionText, .raw "}", label, .raw "\n"]
    let body ← body goI goB data (content.filter (captionContent? · |>.isNone))
    let placement := (st.captionPlacement? id).getD series.caption
    let inner := if placement == .above then #[caption, body] else #[body, caption]
    pure <| .seq #[
      .raw s!"{begin}\
        \n\\centering\n",
      .seq inner, .raw s!"{«end»}\n"
    ]

/--
Renders a numbered box as a TeX float in the given environment, such as {lit}`figure`. The float's
caption and label go above or below its content. The environment must exist, so a block extension
that uses a new environment declares it in its preamble items.
-/
public def numberedBoxFloat (environment : String) : BlockToTeX AnyStem (BuildLogT IO) :=
  numberedBoxTeXWith s!"\\begin\{{environment}}[tbp]" s!"\\end\{{environment}}"
    fun _ goB _ content => (.seq ·) <$> content.mapM goB

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

/-- The arguments of a numbered box's directive. -/
public structure NumberedBoxArgs where
  /-- The tag that references use. -/
  tag : Option String := none

public meta instance : FromArgs NumberedBoxArgs m where
  fromArgs := NumberedBoxArgs.mk <$> .named `tag .string true

end

/-- A numbered box's caption, which the box places above or below its content. -/
@[directive]
public meta def caption : IncrementalDirectiveExpanderOf Unit
  | (), stxs =>
    return Incremental.elabChildrenThen stxs fun xs => ``(Verso.Doc.Block.other Block.caption $xs)

/-- Whether a block's syntax is a use of the given directive. -/
public meta def isDirective (directive : Name) (stx : Syntax) : DocElabM Bool := do
  let some v := Lean.Doc.DirectiveView.of ⟨stx⟩
    | return false
  let some c ← try some <$> realizeGlobalConstNoOverload v.name catch _ => pure none
    | return false
  return c == directive

/--
Checks that the blocks of a numbered box's directive include exactly one {lit}`caption`. The
directive's name is for error messages.
-/
public meta def checkOneCaption (directive : String) (stxs : Array VersoBlock) : DocElabM Unit := do
  let captions ← stxs.filterM (isDirective ``caption ·.raw)
  if captions.isEmpty then
    throwError "`{directive}` blocks must have exactly one {.ofConstName ``caption}"
  if h : captions.size > 1 then
    throwErrorAt captions[1] "`{directive}` blocks must have exactly one {.ofConstName ``caption}"

/-- The location of the directive being elaborated, as a term of type {lit}`Option SourceLoc`. -/
public meta def directiveLocation : DocElabM Term := do
  let file ← getFileName
  let pos? := (← getFileMap).utf8PosToLspPos <$> (← getRef).getPos?
  ``(some (SourceLoc.mk $(quote file) ($(quote pos?) : Option Lean.Lsp.Position)))

/--
The expander of a series' directive, which makes boxes with the given block extension. The block
extension takes the series, an optional tag and the directive's location. Numbered boxes must have
exactly one {lit}`caption`.
-/
public meta def numberedBox (block : Name) (series : NumberedSeries)
    : IncrementalDirectiveExpanderOf NumberedBoxArgs
  | { tag }, stxs => do
    checkOneCaption series.domain.getString! stxs
    let location ← directiveLocation
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other ($(mkCIdent block) $(quote series) $(quote tag) $location) $xs)

public section
/-- A numbered figure, which is a TeX {lit}`figure` float. -/
block_extension Block.figure (series : NumberedSeries) (tag : Option String)
    (location : Option SourceLoc := none) where
  data := numberedBoxData series tag location
  traverse := numberedBoxTraverse
  toHtml := some numberedBoxHtml
  toTeX := some (numberedBoxFloat "figure")
  extraCss := [numberedBoxCss]

/-- A numbered table, which is a TeX {lit}`table` float. -/
block_extension Block.numberedTable (series : NumberedSeries) (tag : Option String)
    (location : Option SourceLoc := none) where
  data := numberedBoxData series tag location
  traverse := numberedBoxTraverse
  toHtml := some numberedBoxHtml
  toTeX := some (numberedBoxFloat "table")
  extraCss := [numberedBoxCss]
end

/--
The series of figures, whose captions are below them. Figures and multifigures are both in the
domain of the {lit}`figure` directive, which is defined after it.
-/
public meta def figureSeries : NumberedSeries where
  domain := `Verso.Stem.figure
  name := { htmlName := "Figure", htmlPlural := "Figures", texName := "\\figurename" }
  caption := .below

/-- A numbered figure, with its caption below it. -/
@[directive]
public meta def figure : IncrementalDirectiveExpanderOf NumberedBoxArgs :=
  numberedBox ``Block.figure figureSeries

/--
Refers to a figure by its tag. A reference with text is a link with that text. A reference without
text is a link that shows the figure's number, such as “Figure 3”.
-/
@[role]
public meta def figureRef : RoleExpanderOf NumberedRefArgs := numberedRefRole ``figure

/--
A numbered table, with its caption above it. Its content is usually a {lit}`table`, which gives the
table's cells.
-/
@[directive]
public meta def numberedTable : IncrementalDirectiveExpanderOf NumberedBoxArgs :=
  numberedBox ``Block.numberedTable {
    name := { htmlName := "Table", htmlPlural := "Tables", texName := "\\tablename" }
    caption := .above
  }

/--
Refers to a numbered table by its tag. A reference with text is a link with that text. A reference
without text is a link that shows the table's number, such as “Table 3”.
-/
@[role]
public meta def tableRef : RoleExpanderOf NumberedRefArgs := numberedRefRole ``numberedTable
