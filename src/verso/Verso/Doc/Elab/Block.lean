/-
Copyright (c) 2023-2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Doc.Elab.Monad
meta import Verso.Doc.Elab.Monad
public import Verso.Doc.Elab.Incremental
public import Lean.DocString.Syntax
import Verso.Doc.Concrete.BlockOutline
import Verso.Doc.PartialDirectiveView
import Verso.Doc.Elab.Inline

namespace Verso.Doc.Elab

open Lean Elab
open PartElabM
open DocElabM
open Lean.Doc (BlockView VersoBlock)
open Lean.Doc.Parser
open Verso.ArgParse (SigDoc)

set_option backward.privateInPublic false

/-- Records the delimiters of a block that has both, so that each hover mentions the other. -/
def decorateClosing : BlockView → DocElabM Unit
  | .directive v => unless v.closer.raw.isMissing do closes v.opener v.closer
  | .codeblock v => closes v.openFence v.closeFence
  | .metadata v => closes v.opener v.closer
  | _ => pure ()

/--
The view of a block, also of a directive that parse error recovery left partial.

A partial directive's view has {name}`Syntax.missing` in place of a missing name or closing
delimiter.
-/
public def blockView? (stx : Syntax) : Option BlockView :=
  BlockView.of ⟨stx⟩ <|> (PartialDirectiveView.of ⟨stx⟩).map fun v =>
    let name : Ident := match v.openingLine with
      | .named name _ => name
      | .nameMissing => ⟨.missing⟩
    .directive {
      stx := v.stx, opener := v.opener, name := name, args := v.openingLine.args
      content := v.content
      closer := v.closer?.getD ⟨.missing⟩ }


/--
Elaborates a parsed block into syntax that denotes an expression of type `Block genre`.

Blocks whose elaboration fails, either due to an exception thrown by its expander or all expanders
deciding not to attempt it, are reported. They elaborate to `Block.empty`.

`Syntax.missing` elaborates to `Block.empty` without a new logged message because Lean has already
reported the parse error.
-/
public partial def elabBlock (block : VersoBlock) : DocElabM (TSyntax `term) := do
  -- A block whose kind doesn't have an incremental expander runs its expanders without the bundle.
  let snap? ← match (← readThe DocElabContext).snap? with
    | none => pure none
    | some snap => if ← hasIncrementalExpander block then pure (some snap) else pure none
  withTheReader DocElabContext ({ · with snap? := none }) <|
  withTraceNode `Elab.Verso.block (fun _ => pure m!"Block {block}") <|
  withRef block <| withFreshMacroScope <| withIncRecDepth <|
  elabOrEmpty ``Verso.Doc.Block.empty do
  match block.raw with
  | .missing => return mkCIdent ``Verso.Doc.Block.empty
  | stx@(.node _ kind _) => do
    let env ← getEnv
    match (← liftMacroM (expandMacroImpl? env stx)) with
    | some (_decl, stxNew?) => -- TODO terminfo here? Right now, we suppress most uses of it.
      let stxNew ← liftMacroM <| liftExcept stxNew?
      withMacroExpansionInfo stx stxNew <|
        withRef stxNew <|
          elabBlock ⟨stxNew⟩
    | none =>
      let some view := blockView? stx
        | throwUnexpected stx
      decorateClosing view
      let exp ← blockExpandersFor kind
      for e in exp do
        try
          let termStx ← withTheReader DocElabContext ({ · with snap? }) <|
            withFreshMacroScope <| e view
          return termStx
        catch
          | ex@(.internal id) =>
            if id == unsupportedSyntaxExceptionId then continue
            else throw ex
          | ex => throw ex
      throwUnexpected block
  | _ =>
    throwUnexpected block

/--
Reports the trace record ({name}`Concrete.BlockElabOutline`) of a child of a list, a
description list, a block quote, or an item of a list or a description list in the trace class
{lit}`Elab.Verso.blocks`, at the range of the child's text.

The record has the child's place in the order of elaboration, {name}`place`. The language server
reports a reused child's record again unchanged, so the record's time is that of the elaboration
that produced it.
-/
def traceChildRecord (stx : Syntax) (place : Nat) : DocElabM Unit := do
  if ← isTracingEnabledFor `Elab.Verso.blocks then
    let msg ← Concrete.BlockOutline.describeElaborated (← getFileMap) stx (blockChild := true)
      (place? := some place)
    let ref := match Concrete.BlockOutline.blockTextRange? stx with
      | some r => Syntax.atom (.synthetic r.start r.stop) ""
      | none => stx
    withRef ref do trace[Elab.Verso.blocks] msg

/--
Elaborates the children of a list, a description list, a block quote, a directive, or an item of a
list or a description list with {name}`Incremental.elabChildrenByPriority`, by descending
{name}`priority`. Each child that has a snapshot of its own reports its trace record in it.
-/
public def Incremental.elabChildrenWithTraceRecords (children : Array Syntax)
    (act : Syntax → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → DocElabM Nat := fun _ => pure 0) : DocElabM (Array Term) := do
  let traced := (← Incremental.unusedBundle?).isSome
  Incremental.elabChildrenByPriority children (nonIncremental := nonIncremental)
    (priority := priority) fun stx place => do
      if traced then traceChildRecord stx place
      act stx

/--
Elaborates {name}`blocks` as {lit}`blocks.mapM elabBlock` does, and in the language server reuses the
blocks before an edit with {name}`Incremental.elabChildrenByPriority`. The blocks are elaborated by
descending {name}`priority` and in source order among equal priorities, and their terms are
returned in source order.

Each block that has a snapshot of its own reports its trace record in it.
-/
public def Incremental.elabChildren (blocks : Array VersoBlock)
    (priority : VersoBlock → DocElabM Nat := fun _ => pure 0) :
    DocElabM (Array (TSyntax `term)) :=
  Incremental.elabChildrenWithTraceRecords (blocks.map (·.raw)) (elabBlock ⟨·⟩)
    (nonIncremental := fun stx => return !(← hasIncrementalExpander ⟨stx⟩))
    (priority := (priority ⟨·⟩))

/-- The opening line of the directive {name}`stx` as syntax, or {name}`stx` for another block. -/
def directiveOpeningLine (stx : Syntax) : Syntax :=
  match (PartialDirectiveView.of ⟨stx⟩).map PartialDirectiveView.openingLine with
  | some (.named name args) => mkNullNode #[name, mkNullNode args]
  | some .nameMissing => mkNullNode #[.missing, mkNullNode]
  | none => stx

/--
Elaborates the children described by {name}`c` as those of the block {name}`stx`, as
{name}`Incremental.elabChildrenThen` describes, and returns the term made by
{name}`ChildrenThen.toResult`.

A part command calls it to elaborate a directive's children incrementally, and must have the
attribute {lit}`incremental`.
-/
public def Incremental.ChildrenThen.elab (c : ChildrenThen) (stx : Syntax) : DocElabM Term := do
  let env ← getEnv
  try
    let some candidate := (← readThe DocElabContext).candidate?
      | throwError m!"`Incremental.ChildrenThen.elab` runs only in an expander or a part command \
          that has the attribute `incremental`"
    unless ← isIncrementalElab candidate do
      throwError m!"`{.ofConstName candidate}` elaborates children with \
        `Incremental.ChildrenThen.elab` and doesn't have the attribute `incremental`. Add the \
        attribute `incremental` to `{.ofConstName candidate}`."
    -- Hovers in the children find their definitions after the environment is set back.
    let elabChildren :=
      if c.withoutModifyingEnv then
        withSaveInfoContext <| Incremental.elabChildren c.children c.priority
      else Incremental.elabChildren c.children c.priority
    let terms ← match PartialDirectiveView.of ⟨stx⟩ with
      | some _ => Incremental.withNarrowedReuse directiveOpeningLine stx elabChildren
      | none => elabChildren
    c.toResult (← ``(#[$terms,*]))
  finally
    if c.withoutModifyingEnv then setEnv env
    c.cleanup

/--
The directive expander that runs {name}`expander` and then elaborates the children described by its
result.
-/
public def IncrementalDirectiveExpander.toDirectiveExpander
    (expander : IncrementalDirectiveExpander) : DirectiveExpander :=
  fun args blocks => do
    let children ← withTheReader DocElabContext ({ · with snap? := none }) (expander args blocks)
    let some stx := (← readThe DocElabContext).directive?
      | throwError "An incremental directive expander runs only as the expander of a directive"
    return #[← children.elab stx]
