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

Each kind of numbered box has three parts:
1. A block extension that takes a {lit}`NumberedBoxKind` and an optional tag. It renders the boxes
   and says what TeX packages and preamble items they need. The helpers {lit}`numberedBoxData`,
   {lit}`numberedBoxTraverse`, {lit}`numberedBoxHtml`, {lit}`numberedBoxFloat` and
   {lit}`numberedBoxCss` implement the common case.
2. A directive, which is {lit}`numberedBox` applied to the block extension's name and the kind. The
   kind's domain is the directive's full name by default.
3. A reference role, which is {lit}`numberedRefRole` applied to the kind's domain.

The definitions of {lit}`Block.figure`, {lit}`figure` and {lit}`figureRef` are examples.
-/

public meta instance : Quote CaptionPlacement where
  quote
    | .above => Syntax.mkCApp ``CaptionPlacement.above #[]
    | .below => Syntax.mkCApp ``CaptionPlacement.below #[]

/-- A kind of numbered box, such as figures. -/
public structure NumberedBoxKind where
  /--
  The domain of references to the kind's boxes. By default, it's the full name of the definition that
  the kind is written in, which is usually its directive.
  -/
  domain : Name := by exact decl_name%
  /--
  The counter that numbers the boxes. Kinds that share a counter share one sequence. A kind without
  one uses its domain as its counter.
  -/
  counter : Option Name := none
  /-- What references call the boxes. -/
  name : NumberedName
  /-- Where the caption goes, unless the genre chooses otherwise for the counter. -/
  caption : CaptionPlacement := .below
deriving Repr, ToJson, FromJson

/-- The counter that numbers a kind's boxes. -/
public def NumberedBoxKind.counterName (kind : NumberedBoxKind) : Name :=
  kind.counter.getD kind.domain

public meta instance : Quote NumberedBoxKind where
  quote k :=
    Syntax.mkCApp ``NumberedBoxKind.mk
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
counter or else the kind's.
-/
def placeCaption
    [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m]
    (id : InternalId) (kind : NumberedBoxKind)
    : m Unit := do
  let placement := (← read).captionPlacements.find? kind.counterName |>.getD kind.caption
  let placements := captionPlacements (← get)
  unless placements.contains (id, placement) do
    modify (·.set captionsKey (placements.filter (·.1 != id) |>.push (id, placement)))

/-- The block inside any one-element {name}`Doc.Block.concat`s, which wrap directives' blocks. -/
partial def unwrapBlock : Doc.Block AnyStem → Doc.Block AnyStem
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
def captionContent? (b : Doc.Block AnyStem) : Option (Array (Doc.Block AnyStem)) :=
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

/-- The data of a numbered box: its kind and its tag. -/
public def numberedBoxData (kind : NumberedBoxKind) (tag : Option String) : Json :=
  json% { "kind": $kind, "tag": $tag }

/-- The kind and tag in a numbered box's data. -/
def numberedBoxKindAndTag (data : Json) : Except String (NumberedBoxKind × Option String) := do
  let kind ← data.getObjValAs? NumberedBoxKind "kind"
  let tag := (data.getObjValAs? (Option String) "tag").toOption.join
  return (kind, tag)

/--
Traverses a numbered box: it numbers the box with its kind's counter, makes it a target of references
by its tag, and chooses where its caption goes. The search box shows the caption's paragraphs.
-/
public def numberedBoxTraverse : BlockTraversal AnyStem := fun id data content => do
  let .ok (kind, tag?) := numberedBoxKindAndTag data
    | reportError "Expected a kind in a numbered box's JSON"; pure none
  let text :=
    match content.findSome? captionContent? with
    | some cap =>
      " ".intercalate (cap.toList.filterMap fun
        | .para inlines => some (inlinesPlainText inlines)
        | _ => none)
    | none => ""
  let _ ← registerNumbered id kind.domain kind.counterName kind.name tag? text
  placeCaption id kind
  pure none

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

/--
Renders a numbered box as an HTML figure. Its caption, which starts with the kind's name and the
box's number, goes above or below its content.
-/
public def numberedBoxHtml : BlockToHtml AnyStem (ReaderT AllRemotes (BuildLogT IO)) :=
  open Verso.Output.Html in
  fun goI goB id data content => do
    let .ok (kind, _) := numberedBoxKindAndTag data
      | reportError "Expected a kind in a numbered box's JSON" *> pure .empty
    let st ← HtmlT.state
    let number := (st.numberOf? id).getD "?"
    let label :=
      html%{
        <span class="verso-numbered-box-label">
          {Lean.Html.text s!"{kind.name.htmlName} {number}."}
        </span>
      }
    let caption ←
      match content.findSome? captionContent? with
      | none => pure .empty
      | some cap =>
        match captionInlines? cap with
        | some inlines => do pure html%{<figcaption>{label} {← inlines.mapM goI}</figcaption>}
        | none => do pure html%{<figcaption>{label}{← cap.mapM goB}</figcaption>}
    let body ← content.filter (captionContent? · |>.isNone) |>.mapM goB
    let placement := (st.captionPlacement? id).getD kind.caption
    let inner := if placement == .above then #[caption, .seq body] else #[.seq body, caption]
    pure html%{<figure class="verso-numbered-box" {...st.htmlId id}>{inner}</figure>}

/--
Renders a numbered box as a TeX float in the given environment, such as {lit}`figure`. The float's
caption and label go above or below its content. The environment must exist, so a block extension
that uses a new environment declares it in its preamble items.
-/
public def numberedBoxFloat (environment : String) : BlockToTeX AnyStem (BuildLogT IO) :=
  open Verso.Output.TeX in
  fun goI goB id data content => do
    let .ok (kind, _) := numberedBoxKindAndTag data
      | reportError "Expected a kind in a numbered box's JSON" *> pure .empty
    let st ← Doc.TeX.state
    let label :=
      match st.numberedLabel? id with
      | some label => .raw s!"\\label\{{label}}"
      | none => .empty
    let caption ←
      match content.findSome? captionContent? with
      | none => pure .empty
      | some cap => do
        let text ←
          match captionInlines? cap with
          | some inlines => (.seq ·) <$> inlines.mapM goI
          | none => Verso.Doc.TeX.withBlocksNotAsParagraphs <| (.seq ·) <$> cap.mapM goB
        pure <| .seq #[.raw "\\caption{", text, .raw "}", label, .raw "\n"]
    let body ← content.filter (captionContent? · |>.isNone) |>.mapM goB
    let placement := (st.captionPlacement? id).getD kind.caption
    let inner := if placement == .above then #[caption, .seq body] else #[.seq body, caption]
    pure <| .seq #[
      .raw s!"\\begin\{{environment}}[tbp]\
        \n\\centering\n",
      .seq inner,
      .raw s!"\\end\{{environment}}\n"
    ]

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

/-- Whether a block's syntax is a {lit}`caption` directive. -/
meta def isCaption (stx : Syntax) : DocElabM Bool := do
  let some v := Lean.Doc.DirectiveView.of ⟨stx⟩
    | return false
  let some c ← try some <$> realizeGlobalConstNoOverload v.name catch _ => pure none
    | return false
  return c == ``caption

/--
The expander of a kind of numbered box's directive, which makes boxes with the given block extension.
The block extension takes the kind and an optional tag. Numbered boxes must have exactly one
{lit}`caption`.
-/
public meta def numberedBox (block : Name) (kind : NumberedBoxKind)
    : IncrementalDirectiveExpanderOf NumberedBoxArgs
  | { tag }, stxs => do
    let captions ← stxs.filterM (isCaption ·.raw)
    if captions.isEmpty then
      throwError "`{kind.domain.getString!}` blocks must have exactly one {.ofConstName ``caption}"
    if h : captions.size > 1 then
      throwErrorAt captions[1]
        "`{kind.domain.getString!}` blocks must have exactly one {.ofConstName ``caption}"
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other ($(mkCIdent block) $(quote kind) $(quote tag)) $xs)

public section
/-- A numbered figure, which is a TeX {lit}`figure` float. -/
block_extension Block.figure (kind : NumberedBoxKind) (tag : Option String) where
  data := numberedBoxData kind tag
  traverse := numberedBoxTraverse
  toHtml := some numberedBoxHtml
  toTeX := some (numberedBoxFloat "figure")
  extraCss := [numberedBoxCss]

/-- A numbered table, which is a TeX {lit}`table` float. -/
block_extension Block.numberedTable (kind : NumberedBoxKind) (tag : Option String) where
  data := numberedBoxData kind tag
  traverse := numberedBoxTraverse
  toHtml := some numberedBoxHtml
  toTeX := some (numberedBoxFloat "table")
  extraCss := [numberedBoxCss]
end

/-- A numbered figure, with its caption below it. -/
@[directive]
public meta def figure : IncrementalDirectiveExpanderOf NumberedBoxArgs :=
  numberedBox ``Block.figure {
    name := { htmlName := "Figure", htmlPlural := "Figures", texName := "\\figurename" }
    caption := .below
  }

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
