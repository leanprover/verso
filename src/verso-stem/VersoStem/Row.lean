/-
Copyright (c) 2024-2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module

public import VersoStem.Extension
public import VersoStem.SideBySide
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
  extraCss := [sideBySideCss]
  usePackages := ["\\usepackage{adjustbox}"]
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ blockHtml _ data content => do
      let .ok (config : RowConfig) := data.getObjValAs? RowConfig "config"
        | reportError "Expected a row configuration in a row's JSON" *> pure .empty
      let locations := (data.getObjValAs? RowLocations "locations").toOption.getD {}
      let layout ← match rowLayout content with
        | .ok layout => pure layout
        | .error e => locations.report e *> pure #[]
      if layout.isEmpty then return .empty
      let children ← (content.zip layout).mapM fun (child, width, kind, k) => do
        let inner ← match kind, unwrapConcat child with
          | .cell, .other _ blocks => blocks.mapM blockHtml
          | _, _ => (#[·]) <$> blockHtml child
        pure (width, k, Html.seq inner)
      pure (sideBySideHtml config children)
  toTeX :=
    some <| fun _ go _ data content => Verso.Doc.TeX.withBlocksNotAsParagraphs do
      let .ok (config : RowConfig) := data.getObjValAs? RowConfig "config"
        | reportError "Expected a row configuration in a row's JSON" *> pure .empty
      let locations := (data.getObjValAs? RowLocations "locations").toOption.getD {}
      let layout ← match rowLayout content with
        | .ok layout => pure layout
        | .error e => locations.report e *> pure #[]
      if layout.isEmpty then return .empty
      let children ← (content.zip layout).mapM fun (child, width, kind, k) => do
        let inner ← match kind, unwrapConcat child with
          | .cell, .other _ blocks => (.seq ·) <$> blocks.mapM go
          | _, child => fitToLineTeX <$> go (pictureInline child)
        pure (width, k, inner)
      pure (sideBySideTeX config children)

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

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
 * a paragraph that holds only an image with an inherent size, which the `image` role's `width`
   argument gives it
 * a diagram with an inherent size, which its `unit` argument gives it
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
