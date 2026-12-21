/-
Copyright (c) 2024-2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module

public import VersoStem.Extension
public import VersoStem.AnyStem
public import VersoStem.Image
public import VersoStem.Diagrams
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab
meta import Verso.Instances.Deriving
public meta import VersoStem.LengthSyntax

public section

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Genre (AnyStem)
open Verso.Output

namespace Verso.Stem

/-!
Children laid out side by side and scaled by one factor, which rows and multi-boxes such as
multifigures share.
-/

/--
Blocks with a width, which can be a child of a row.

Outside a row, the blocks are as wide as the given width.
-/
block_extension Block.cell (width : Length) where
  data := Lean.toJson width
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ blockHtml _ data content => do
      let .ok (width : Length) := Lean.fromJson? data
        | reportError "Expected a length as a cell's JSON" *> pure .empty
      pure html%{
        <div class="verso-cell" style={s!"width: {width.toCss}"}>
          {← content.mapM blockHtml}
        </div>
      }
  toTeX :=
    some <| fun _ go _ data content => do
      let .ok (width : Length) := Lean.fromJson? data
        | reportError "Expected a length as a cell's JSON" *> pure .empty
      pure <| .seq #[
        .raw s!"\\begin\{minipage}\{{width.toTeX}}", .seq (← content.mapM go), .raw "\\end{minipage}"
      ]

def isWhitespace : Doc.Inline AnyStem → Bool
  | .text s => s.all Char.isWhitespace
  | .linebreak _ => true
  | .concat inls => inls.all isWhitespace
  | _ => false

/-- The block inside any one-element {name}`Doc.Block.concat`s, which wrap directives' blocks. -/
partial def unwrapConcat : Doc.Block AnyStem → Doc.Block AnyStem
  | .concat #[b] => unwrapConcat b
  | b => b

inductive RowChild where
  /-- A sized image or a diagram, which is scaled to the cell's width. -/
  | picture
  /-- A cell, whose blocks are laid out in the cell's width. -/
  | cell

/--
The inherent width of a picture, which is an image in a paragraph of its own or a diagram, or
{name}`none` if the block isn't a picture. Pictures that lack an inherent size are errors, whose
messages say where the picture is, such as {lit}`a row`.
-/
def pictureWidth? (place : String) (b : Doc.Block AnyStem) : Option (Except String Length) :=
  match unwrapConcat b with
  | .para inlines =>
    match inlines.filter (! isWhitespace ·) with
    | #[.other i _] =>
      let i := StemGenre.toInline i
      if i.name == ``Inline.image then
        some <| match i.data.getObjValAs? PictureSize "size" with
          | .ok size =>
            if size.maxHeight.isSome then
              .error s!"Images in {place} can't have a maximum height"
            else
              .ok size.width
          | .error _ =>
            .error s!"Images in {place} need an inherent size. Use the `image` role instead of \
              `![...](...)` syntax."
      else
        none
    | _ => none
  | .other b _ =>
    let b := StemGenre.toBlock b
    if b.name == ``Block.diagram then
      some <| match b.data with
        | .arr #[_, _, _, _, width] =>
          match Lean.fromJson? (α := Option Length) width with
          | .ok (some w) => .ok w
          | _ =>
            .error s!"Diagrams in {place} need an inherent size. Give the diagram a `unit` \
              argument, which is the length of one diagram unit, such as `(unit := \"1mm\")`."
        | _ => .error "Expected five-element JSON for a diagram"
    else
      none
  | _ => none

/-- A row child's natural width and kind. -/
def rowChild (b : Doc.Block AnyStem) : Except String (Length × RowChild) :=
  if let some width := pictureWidth? "a row" b then
    (·, .picture) <$> width
  else
    match unwrapConcat b with
    | .other b _ =>
      let b := StemGenre.toBlock b
      if b.name == ``Block.cell then
        match Lean.fromJson? b.data with
        | .ok width => .ok (width, .cell)
        | .error e => .error s!"Expected a length as a cell's JSON: {e}"
      else
        notACell
    | _ => notACell
where
  notACell :=
    .error "A row's children must be images or diagrams with inherent sizes, or cells. Put other \
      content in a `cell` with a width."

/-- A problem with a row, and the index of the child that it concerns. -/
structure RowError where
  /-- The index of the child that the problem concerns, if there is one. -/
  child? : Option Nat
  message : String

/--
The factors that relate side-by-side children's widths to that of the first child.

The widths must be parallel, so that one factor scales them all.
-/
def rowFactors (widths : Array Length) : Except RowError (Array Rat) := do
  let some base := widths[0]?
    | throw { child? := none, message := "A row needs at least one child" }
  widths.mapIdxM fun i width => do
    let some k := width.ratio? base
      | throw {
          child? := some i
          message :=
            s!"The widths of a row's children must be multiples of one length, so they \
              can share a scale, but `{width.toSource}` isn't a multiple of `{base.toSource}`"
        }
    unless k > 0 do
      throw {
        child? := some i
        message := s!"A row child's width must be positive, but it's `{width.toSource}`"
      }
    pure k

/--
The layout of a row's children: each child's natural width and kind along with the factor that
relates its width to that of the first child.
-/
def rowLayout (content : Array (Doc.Block AnyStem))
    : Except RowError (Array (Length × RowChild × Rat)) := do
  let children ←
    content.mapIdxM fun i b =>
      match rowChild b with
      | .ok child => pure child
      | .error message => throw { child? := some i, message }
  let factors ← rowFactors (children.map (·.1))
  return children.zipWith (fun (w, kind) k => (w, kind, k)) factors

/-- The source locations of a row and of its children. -/
structure RowLocations where
  /-- The row's location. -/
  row : Option SourceLoc := none
  /-- The children's locations, in order. -/
  children : Array SourceLoc := #[]
deriving ToJson, FromJson

/-- Reports a problem with a row at the location of the child that it concerns, or of the row. -/
def RowLocations.report [Monad m] [MonadBuildLog m] (locs : RowLocations) (e : RowError) : m Unit :=
  reportError e.message (e.child?.bind (locs.children[·]?) <|> locs.row)

/--
Sets a diagram's {lit}`inline` flag, so that TeX includes it without the {lit}`center` environment,
which can't go inside the {lit}`\adjustbox` that scales a row's pictures.
-/
def pictureInline : Doc.Block AnyStem → Doc.Block AnyStem
  | .other b content =>
    let d := StemGenre.toBlock b
    if d.name == ``Block.diagram then
      match d.data with
      | .arr #[svg, css, tex, _, width] =>
        .other (StemGenre.ofBlock { d with data := .arr #[svg, css, tex, .bool true, width] })
          content
      | _ => .other b content
    else
      .other b content
  | other => other

/-- The vertical alignment of a row's children. -/
inductive RowAlign where
  /-- The children's tops line up. -/
  | top
  /-- The children's middles line up. -/
  | middle
  /-- The children's bottoms line up. -/
  | bottom
deriving DecidableEq, Repr, ToJson, FromJson, FromArgVal

export RowAlign (top middle bottom)

/-- The configuration of a row. -/
structure RowConfig where
  /-- The vertical alignment of the children. -/
  align : RowAlign := .top
  /-- Whether the children may be scaled above their natural widths. -/
  scaleUp : Bool := false
  /-- The smallest scale before the children stack. -/
  minScale : Rat := 1 / 2
  /-- The space between neighboring children. -/
  gap : Length := { em := 1 }

instance : ToJson RowConfig where
  toJson c :=
    json% {
      "align": $c.align,
      "scaleUp": $c.scaleUp,
      "minScale": [$c.minScale.num, $c.minScale.den],
      "gap": $c.gap
    }

instance : FromJson RowConfig where
  fromJson? j := do
    let align ← j.getObjValAs? RowAlign "align"
    let scaleUp ← j.getObjValAs? Bool "scaleUp"
    let (num, den) ← j.getObjValAs? (Int × Nat) "minScale"
    let gap ← j.getObjValAs? Length "gap"
    pure { align, scaleUp, minScale := mkRat num den, gap }

meta instance : Quote RowAlign where
  quote
    | .top => Syntax.mkCApp ``RowAlign.top #[]
    | .middle => Syntax.mkCApp ``RowAlign.middle #[]
    | .bottom => Syntax.mkCApp ``RowAlign.bottom #[]

open Verso.Stem.LengthSyntax in
meta instance : Quote RowConfig where
  quote c :=
    Syntax.mkCApp ``RowConfig.mk #[quote c.align, quote c.scaleUp, quote c.minScale, quote c.gap]

/-- The CSS of children laid out side by side. -/
def sideBySideCss : String :=
  r#"
.verso-row-content img.verso-image,
.verso-row-content .diagram {
  width: 100% !important;
  height: auto;
}
.verso-row-content > p {
  margin: 0;
}
"#

open Verso.Output.Html in
/--
Lays out children side by side in HTML, all scaled by the same factor. Each child has its natural
width, its factor relative to the first child, and its content.

The factor is the largest one that fits the children in the line, and it's at most 1 unless
{name}`RowConfig.scaleUp` is set. When the factor would be below {name}`RowConfig.minScale`, the
children are put one above the other. They still share a factor, which makes the widest child as
wide as the line.
-/
def sideBySideHtml (config : RowConfig) (children : Array (Length × Rat × Html)) : Html :=
  let alignItems :=
    match config.align with
    | .top => "flex-start"
    | .middle => "center"
    | .bottom => "flex-end"
  let kMax := children.foldl (fun m (_, k, _) => max m k) 0
  let kSum := children.foldl (fun s (_, k, _) => s + k) 0
  let total := children.foldl (fun s (w, _, _) => s + w) (0 : Length)
  -- The row's width at its minimum scale. Every cell's flex basis is negative, and so zero, in
  -- a wider row, where the cells share the width in proportion to their natural widths. In a
  -- narrower row the bases are huge, so the cells stack all at once.
  let gaps := ((children.size - 1 : Nat) : Rat) * config.gap
  let threshold := config.minScale * total + gaps
  let basis := s!"calc(({threshold.toCss} - 100%) * 999)"
  -- The row is a container, so in its cells, `cqi` is a fraction of the row's width. A
  -- stacked child's width is such a fraction, and a line width is the row's width.
  let cells :=
    children.map fun (width, k, inner) =>
      let stacked := s!"{Length.decimal (100 * k / kMax)}cqi"
      let maxWidth :=
        if config.scaleUp then
          stacked
        else
          s!"min({width.toCss (lineWidthUnit := "cqi")}, {stacked})"
      html%{
      <div class="verso-row-cell" style={s!"flex: {Length.decimal (k / kSum * 100)} 1 {basis}"}>
        <div class="verso-row-content" style={s!"max-width: {maxWidth}; margin-inline: auto"}>
          {inner}
        </div>
      </div>
    }
  html%{
    <div class="verso-row"
        style={s!"display: flex; flex-wrap: wrap; gap: {config.gap.toCss}; align-items: {alignItems}; container-type: inline-size"}>
      {cells}
    </div>
  }

/--
Lays out children side by side in TeX, all scaled by the same factor. Each child has its natural
width, its factor relative to the first child, and its content, which is set in a
{lit}`minipage` as wide as the child.

TeX keeps the children side by side even below {name}`RowConfig.minScale`, and warns.
-/
def sideBySideTeX (config : RowConfig) (children : Array (Length × Rat × Output.TeX))
    : Output.TeX := Id.run do
  let pos :=
    match config.align with
    | .top => "t"
    | .middle => "c"
    | .bottom => "b"
  -- Integer shares of the line, from the factors with a common denominator.
  let den := children.foldl (fun d (_, k, _) => d.lcm k.den) 1
  let shares := children.map fun (_, k, _) => (k * den).floor.toNat
  let shareSum := shares.foldl (· + ·) 0
  let available := s!"\\linewidth - {(((children.size - 1 : Nat) : Rat) * config.gap).toTeX}"
  let total := children.foldl (fun s (w, _, _) => s + w) (0 : Length)
  let mut parts : Array Output.TeX := #[.raw "\\par\\noindent "]
  for h : i in [0:children.size] do
    let (width, _, inner) := children[i]
    let share := shares[i]!
    let scaled := s!"\\dimexpr({available})*{share}/{shareSum}\\relax"
    let cellWidth :=
      if config.scaleUp then
        scaled
      else
        s!"\\dimexpr\\ifdim{width.toTeX}<{scaled}{width.toTeX}\\else{scaled}\\fi\\relax"
    if i > 0 then parts := parts.push (.raw s!"\\hspace\{{config.gap.toTeX}}%\n")
    parts :=
      parts.push <| .seq #[
        .raw s!"\\begin\{minipage}[{pos}]\{{cellWidth}}",
        .raw (if pos == "t" then "\\vspace{0pt}" else ""),
        inner,
        .raw "\\end{minipage}%\n"
      ]
  parts :=
    parts.push <| .raw s!"\\par\
      \n\\ifdim\\dimexpr {(config.minScale * total).toTeX}\\relax>\\dimexpr \
      {available}\\relax\\PackageWarning\{verso}\{A row is below its minimum scale}\\fi\n"
  return .seq parts

/-- Scales a picture's TeX to the line's width. It needs the {lit}`adjustbox` package. -/
def fitToLineTeX (picture : Output.TeX) : Output.TeX :=
  .seq #[.raw "\\adjustbox{width=\\linewidth}{", picture, .raw "}"]

/-- The CSS of captioned grids in HTML. -/
def captionedGridCss : String :=
  r#"
.verso-captioned-grid > figure {
  display: grid;
  grid-row: span 2;
  grid-template-rows: subgrid;
  row-gap: 0.5em;
  justify-items: center;
  margin: 0;
}
.verso-captioned-grid > figure > figcaption {
  align-self: start;
  text-align: center;
  contain: inline-size;
  width: 100%;
}
"#

open Verso.Output.Html in
/--
Lays out captioned children side by side in a grid with two rows, all scaled by the same factor. The
first row holds the children's contents, aligned by {name}`RowConfig.align`, and the second holds
their captions, which are aligned at their tops. Each child has its natural width, its factor
relative to the first child, the attributes of its HTML element, its content and its caption.

Each column is as wide as its child's content plus an equal share of the line's remaining width, and
the content is centered in it. The factor is the largest one that fits the children in the line, and
it's at most 1 unless {name}`RowConfig.scaleUp` is set. When the factor would be below
{name}`RowConfig.minScale`, the children are put one above the other, each with its caption below
it. They still share a factor, which makes the widest child as wide as the line.
-/
def captionedGridHtml
    (config : RowConfig) (children : Array (Length × Rat × Array (String × String) × Html × Html))
    : Html :=
  let align :=
    match config.align with
    | .top => "start"
    | .middle => "center"
    | .bottom => "end"
  let kMax := children.foldl (fun m (_, k, _) => max m k) 0
  let kSum := children.foldl (fun s (_, k, _) => s + k) 0
  let total := children.foldl (fun s (w, _, _) => s + w) (0 : Length)
  let gaps := ((children.size - 1 : Nat) : Rat) * config.gap
  -- The row's width at its minimum scale. In a wider row, `huge` is negative, so the columns'
  -- minimum width is zero and they fit side by side. In a narrower row, it's huge, so a column
  -- takes the whole row and the children stack. The grid stretches its columns, which are `auto`,
  -- by sharing the row's remaining width equally.
  let threshold := config.minScale * total + gaps
  let huge (base : String) := s!"calc(({threshold.toCss} - {base}) * 999)"
  let column := s!"min(100%, max(0px, {huge "100%"}))"
  -- The grid is a container, so `cqi` is a fraction of its width. Side by side, a child gets its
  -- share of the row. Stacked, the widest child is as wide as the row.
  let cells :=
    children.map fun (width, k, attrs, content, caption) =>
      let sideBySide := s!"calc((100cqi - {gaps.toCss}) * {Length.decimal (k / kSum)})"
      let stacked := s!"{Length.decimal (100 * k / kMax)}cqi"
      let scaled := s!"max({sideBySide}, min({stacked}, {huge "100cqi"}))"
      let contentWidth :=
        if config.scaleUp then
          scaled
        else
          s!"min({width.toCss (lineWidthUnit := "cqi")}, {scaled})"
      html%{
        <figure {...attrs}>
          <div class="verso-row-content" style={s!"width: {contentWidth}; align-self: {align}"}>
            {content}
          </div>
          {caption}
        </figure>
      }
  html%{
    <div class="verso-captioned-grid"
        style={s!"display: grid; grid-template-columns: repeat(auto-fit, minmax({column}, auto)); column-gap: {config.gap.toCss}; row-gap: 1em; container-type: inline-size"}>
      {cells}
    </div>
  }

/--
The TeX preamble item that captioned grids need, which declares the length that each column gets
besides its content.
-/
def captionedGridPreamble : String := "\\newdimen\\versoGridShare"

/--
Lays out captioned children side by side in TeX, all scaled by the same factor, in two lines of
{lit}`minipage`s. The first line holds the children's contents, aligned by
{name}`RowConfig.align`, and the second holds their captions, which are aligned at their tops. Each
child has its natural width, its factor relative to the first child, its content and its caption,
which is usually a {lit}`\subcaption`.

Each column is as wide as its child's content plus an equal share of the line's remaining width,
and the content is centered in it. The document's preamble must include
{name}`captionedGridPreamble`. TeX keeps the children side by side even below
{name}`RowConfig.minScale`, and warns.
-/
def captionedGridTeX
    (config : RowConfig) (children : Array (Length × Rat × Output.TeX × Output.TeX))
    : Output.TeX := Id.run do
  let pos :=
    match config.align with
    | .top => "t"
    | .middle => "c"
    | .bottom => "b"
  let top := if pos == "t" then "\\vspace{0pt}" else ""
  -- Integer shares of the line, from the factors with a common denominator.
  let den := children.foldl (fun d (_, k, _) => d.lcm k.den) 1
  let shares := children.map fun (_, k, _) => (k * den).floor.toNat
  let shareSum := shares.foldl (· + ·) 0
  let available := s!"\\linewidth - {(((children.size - 1 : Nat) : Rat) * config.gap).toTeX}"
  let total := children.foldl (fun s (w, _, _) => s + w) (0 : Length)
  let contentWidths :=
    children.mapIdx fun i (width, _) =>
      let scaled := s!"\\dimexpr({available})*{shares[i]!}/{shareSum}\\relax"
      if config.scaleUp then
        scaled
      else
        s!"\\dimexpr\\ifdim{width.toTeX}<{scaled}{width.toTeX}\\else{scaled}\\fi\\relax"
  -- Each column's share of the line's remaining width.
  let remaining := contentWidths.foldl (fun s w => s!"{s} - {w}") available
  let mut contents : Array Output.TeX := #[
    .raw s!"\\versoGridShare=\\dimexpr({remaining})/{children.size}\\relax\
      \n\\par\\noindent "
  ]
  let mut captions : Array Output.TeX := #[.raw "\\par\\noindent "]
  for h : i in [0:children.size] do
    let (_, _, content, caption) := children[i]
    let column := s!"\\dimexpr{contentWidths[i]!}+\\versoGridShare\\relax"
    -- The columns can add up to a hair more than the line, because TeX rounds their widths, so
    -- the gaps aren't places to break the line.
    if i > 0 then
      contents := contents.push (.raw s!"\\nobreak\\hspace\{{config.gap.toTeX}}%\n")
      captions := captions.push (.raw s!"\\nobreak\\hspace\{{config.gap.toTeX}}%\n")
    -- Inside the column, the line width is the column's width.
    contents :=
      contents.push <| .seq #[
        .raw s!"\\begin\{minipage}[{pos}]\{{column}}{top}\\centering\
          \\begin\{minipage}[{pos}]\{\\dimexpr\\linewidth-\\versoGridShare\\relax}{top}",
        content,
        .raw "\\end{minipage}\\end{minipage}%\n"
      ]
    captions :=
      captions.push <| .seq #[
        .raw s!"\\begin\{minipage}[t]\{{column}}\\vspace\{0pt}", caption,
        .raw "\\end{minipage}%\n"
      ]
  return .seq <|
    contents ++ captions
      ++ #[
        .raw s!"\\par\
          \n\\ifdim\\dimexpr {(config.minScale * total).toTeX}\\relax>\\dimexpr \
          {available}\\relax\\PackageWarning\{verso}\{A row is below its minimum scale}\\fi\n"
      ]

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

/-- The exact value of a decimal number such as {lit}`0.75`. -/
meta def parseDecimal? (s : String) : Option Rat :=
  match s.splitOn "." with
  | [whole] => whole.toNat?.map fun n => (n : Rat)
  | [whole, frac] => do
    let w ← if whole.isEmpty then pure 0 else whole.toNat?
    let f ← frac.toNat?
    pure ((w : Rat) + mkRat f (10 ^ frac.length))
  | _ => none

/-- A number between 0 and 1, such as {lit}`"0.5"`, given as a string or as {lit}`1`. -/
meta def ValDesc.scale : ValDesc m Rat where
  description := "a number between 0 and 1, such as \"0.5\""
  signature := { ident := false, string := true, num := true }
  get
    | .num n => do
      let k : Rat := n.getNat
      unless 0 < k ∧ k ≤ 1 do
        throwErrorAt n "Expected a number between 0 and 1"
      pure k
    | .str s => do
      let some k := parseDecimal? s.getString
        | throwErrorAt s "Expected a number between 0 and 1, such as \"0.5\""
      unless 0 < k ∧ k ≤ 1 do
        throwErrorAt s "Expected a number between 0 and 1"
      pure k
    | other => throwError "Expected a number, got {repr other}"

meta instance [MonadLog m] [MonadOptions m] [AddMessageContext m] [MonadFileMap m]
    : FromArgs RowConfig m where
  fromArgs :=
    RowConfig.mk <$> .namedD `align fromArgVal .top <*> .flag `scaleUp false
      <*> .namedD `minScale ValDesc.scale (1 / 2) <*> .namedD `gap .length { em := 1 }
end
