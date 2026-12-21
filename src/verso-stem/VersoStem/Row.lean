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
public meta import Verso.Doc.Elab.Block
public meta import VersoStem.LengthSyntax

public section

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Doc.Html (HtmlT)
open Verso.Genre (AnyStem)
open Verso.Output

namespace Verso.Stem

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

private def isWhitespace : Doc.Inline AnyStem → Bool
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

/-- A row child's natural width and kind. -/
def rowChild (b : Doc.Block AnyStem) : Except String (Length × RowChild) := go (unwrapConcat b)
where
  go : Doc.Block AnyStem → Except String (Length × RowChild)
    | .para inlines =>
      match inlines.filter (! isWhitespace ·) with
      | #[.other i _] =>
        let i := StemGenre.toInline i
        if i.name == ``Inline.image then
          match i.data.getObjValAs? PictureSize "size" with
          | .ok size =>
            if size.maxHeight.isSome then
              .error "An image in a row can't have a maximum height"
            else
              .ok (size.width, .picture)
          | .error _ => .error "An image in a row needs a size, which the `image` role gives it"
        else
          notACell
      | _ => notACell
    | .other b _ =>
      let b := StemGenre.toBlock b
      if b.name == ``Block.cell then
        match Lean.fromJson? b.data with
        | .ok width => .ok (width, .cell)
        | .error e => .error s!"Expected a length as a cell's JSON: {e}"
      else if b.name == ``Block.diagram then
        match b.data with
        | .arr #[_, _, _, _, width] =>
          match Lean.fromJson? (α := Option Length) width with
          | .ok (some w) => .ok (w, .picture)
          | _ => .error "A diagram in a row needs a `unit`"
        | _ => .error "Expected five-element JSON for a diagram"
      else
        notACell
    | _ => notACell
  notACell :=
    .error "A row's children must be images with sizes, diagrams with units, or cells. \
      Put other content in a `cell` with a width."

/-- A problem with a row, and the index of the child that it concerns. -/
structure RowError where
  /-- The index of the child that the problem concerns, if there is one. -/
  child? : Option Nat
  message : String

/--
The layout of a row's children: each child's natural width and kind along with the factor that
relates its width to that of the first child.

The children's widths must be parallel, so that one factor scales them all.
-/
def rowLayout (content : Array (Doc.Block AnyStem))
    : Except RowError (Array (Length × RowChild × Rat)) := do
  let children ←
    content.mapIdxM fun i b =>
      match rowChild b with
      | .ok child => pure child
      | .error message => throw { child? := some i, message }
  let some (base, _) := children[0]?
    | throw { child? := none, message := "A row needs at least one child" }
  children.mapIdxM fun i (width, kind) => do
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
    pure (width, kind, k)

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

/--
A row of pictures and cells, all scaled by the same factor.

The factor is the largest one that fits the children side by side in the line, with
{name}`RowConfig.gap` between neighbors. The factor is at most 1 unless {name}`RowConfig.scaleUp` is set, so children
are no wider than their natural widths by default.

When the factor would be below {name}`RowConfig.minScale`, HTML puts the children one above the
other. They still share a factor, which makes the widest child as wide as the line. TeX keeps the
children side by side and warns.
-/
block_extension Block.row (config : RowConfig) (locations : RowLocations := {}) where
  data := json% {"config": $config, "locations": $locations}
  extraCss := [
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
  ]
  usePackages := ["\\usepackage{adjustbox}"]
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ blockHtml _ data content => do
      let .ok (config : RowConfig) := data.getObjValAs? RowConfig "config"
        | reportError "Expected a row configuration in a row's JSON" *> pure .empty
      let locations := (data.getObjValAs? RowLocations "locations").toOption.getD {}
      let alignItems :=
        match config.align with
        | .top => "flex-start"
        | .middle => "center"
        | .bottom => "flex-end"
      let layout ← match rowLayout content with
        | .ok layout => pure layout
        | .error e => locations.report e *> pure #[]
      if layout.isEmpty then return .empty
      let kMax := layout.foldl (fun m (_, _, k) => max m k) 0
      let kSum := layout.foldl (fun s (_, _, k) => s + k) 0
      let total := layout.foldl (fun s (w, _, _) => s + w) (0 : Length)
      -- The row's width at its minimum scale. Every cell's flex basis is negative, and so zero, in
      -- a wider row, where the cells share the width in proportion to their natural widths. In a
      -- narrower row the bases are huge, so the cells stack all at once.
      let gaps := ((layout.size - 1 : Nat) : Rat) * config.gap
      let threshold := config.minScale * total + gaps
      let basis := s!"calc(({threshold.toCss} - 100%) * 999)"
      -- The row is a container, so in its cells, `cqi` is a fraction of the row's width. A
      -- stacked child's width is such a fraction, and a line width is the row's width.
      let cells ← (content.zip layout).mapM fun (child, width, kind, k) => do
        let stacked := s!"{Length.decimal (100 * k / kMax)}cqi"
        let maxWidth :=
          if config.scaleUp then stacked
          else s!"min({width.toCss (lineWidthUnit := "cqi")}, {stacked})"
        let inner ← match kind, unwrapConcat child with
          | .cell, .other _ blocks => blocks.mapM blockHtml
          | _, _ => (#[·]) <$> blockHtml child
        pure html%{
          <div class="verso-row-cell"
              style={s!"flex: {Length.decimal (k / kSum * 100)} 1 {basis}"}>
            <div class="verso-row-content" style={s!"max-width: {maxWidth}; margin-inline: auto"}>
              {inner}
            </div>
          </div>
        }
      pure html%{
        <div class="verso-row"
            style={s!"display: flex; flex-wrap: wrap; gap: {config.gap.toCss}; align-items: {alignItems}; container-type: inline-size"}>
          {cells}
        </div>
      }
  toTeX :=
    some <| fun _ go _ data content => Verso.Doc.TeX.withBlocksNotAsParagraphs do
      let .ok (config : RowConfig) := data.getObjValAs? RowConfig "config"
        | reportError "Expected a row configuration in a row's JSON" *> pure .empty
      let locations := (data.getObjValAs? RowLocations "locations").toOption.getD {}
      let layout ← match rowLayout content with
        | .ok layout => pure layout
        | .error e => locations.report e *> pure #[]
      if layout.isEmpty then return .empty
      let pos :=
        match config.align with
        | .top => "t"
        | .middle => "c"
        | .bottom => "b"
      -- Integer shares of the line, from the factors with a common denominator.
      let den := layout.foldl (fun d (_, _, k) => d.lcm k.den) 1
      let shares := layout.map fun (_, _, k) => (k * den).floor.toNat
      let shareSum := shares.foldl (· + ·) 0
      let available := s!"\\linewidth - {(((layout.size - 1 : Nat) : Rat) * config.gap).toTeX}"
      let total := layout.foldl (fun s (w, _, _) => s + w) (0 : Length)
      let mut parts : Array Output.TeX := #[.raw "\\par\\noindent "]
      for h : i in [0:content.size] do
        let child := content[i]
        let some (width, kind, _) := layout[i]? | continue
        let share := shares[i]!
        let scaled := s!"\\dimexpr({available})*{share}/{shareSum}\\relax"
        let cellWidth :=
          if config.scaleUp then scaled
          else s!"\\dimexpr\\ifdim{width.toTeX}<{scaled}{width.toTeX}\\else{scaled}\\fi\\relax"
        let inner ← match kind, unwrapConcat child with
          | .cell, .other _ blocks => (.seq ·) <$> blocks.mapM go
          | _, _ =>
            pure <| .seq #[.raw "\\adjustbox{width=\\linewidth}{", ← go (pictureInline (unwrapConcat child)), .raw "}"]
        if i > 0 then parts := parts.push (.raw s!"\\hspace\{{config.gap.toTeX}}%\n")
        parts := parts.push <| .seq #[
          .raw s!"\\begin\{minipage}[{pos}]\{{cellWidth}}",
          .raw (if pos == "t" then "\\vspace{0pt}" else ""),
          inner,
          .raw "\\end{minipage}%\n"
        ]
      parts := parts.push <| .raw s!"\\par\n\\ifdim\\dimexpr {(config.minScale * total).toTeX}\\relax>\\dimexpr {available}\\relax\\PackageWarning\{verso}\{A row is below its minimum scale}\\fi\n"
      pure (.seq parts)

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

/-- The width of a cell. -/
structure CellConfig where
  width : Length

meta instance [MonadLog m] [MonadOptions m] [AddMessageContext m] [MonadFileMap m]
    : FromArgs CellConfig m where
  fromArgs := CellConfig.mk <$> .named `width .length false

end

/--
Places pictures and cells side by side, all scaled by the same factor.

Each child is one of these:
 * a paragraph that holds only an image with a size from the `image` role
 * a diagram with a `unit`
 * a `cell`

The children's widths must be multiples of one length.

The factor is the largest one that fits the children in the line, with `gap` (1em by default)
between neighbors. The factor is at most 1 unless `+scaleUp` is given, so children are no wider than their
natural widths by default.

When the factor would be below `minScale` (0.5 by default), HTML puts the children one above the
other. They still share a factor, which makes the widest child as wide as the line. TeX keeps the
children side by side and warns.

The `align` argument is the children's vertical alignment: `top` (the default), `middle` or
`bottom`.
-/
@[directive]
meta def row : IncrementalDirectiveExpanderOf RowConfig
  | config, stxs => do
    let file ← getFileName
    let text ← getFileMap
    let loc (stx : Syntax) : DocElabM Term :=
      let pos? := text.utf8PosToLspPos <$> stx.getPos?
      ``(SourceLoc.mk $(quote file) ($(quote pos?) : Option Lean.Lsp.Position))
    let rowLoc ← loc (← getRef)
    let childLocs ← stxs.mapM (loc ·.raw)
    let locations ← ``(RowLocations.mk (some $rowLoc) #[$childLocs,*])
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other (Block.row $(quote config) $locations) $xs)

/--
Blocks that are the given width, such as text beside pictures in a row.

The width is a length, such as `(width := "0.4textwidth")`.
-/
@[directive]
meta def cell : IncrementalDirectiveExpanderOf CellConfig
  | config, stxs =>
    return Incremental.elabChildrenThen stxs fun xs =>
      ``(Verso.Doc.Block.other (Block.cell $(quote config.width)) $xs)
