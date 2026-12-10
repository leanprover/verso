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
      let mut snap? := snap?
      for e in exp do
        let before ← CandidateState.save
        try
          let termStx ← withTheReader DocElabContext ({ · with snap? }) <|
            withFreshMacroScope <| e view
          return termStx
        catch
          | ex@(.internal id) =>
            if id == unsupportedSyntaxExceptionId then
              snap? ← before.bundleForLaterCandidates snap?
              continue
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
list or a description list by descending {name}`priority`, as {name}`Incremental.elabChildArray`
does. Returns the term of the array of their terms, which have the type {name}`elemType`.

Each child that has a snapshot of its own reports its trace record in that snapshot.
-/
public def Incremental.elabChildrenWithTraceRecords (children : Array Syntax)
    (act : Syntax → DocElabM Term) (elemType : Term)
    (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → CallbackM Nat := fun _ => pure 0) : DocElabM Term := do
  let traced := (← Incremental.unusedBundle?).isSome
  Incremental.elabChildArray children (elemType := elemType) (nonIncremental := nonIncremental)
    (priority := priority) fun stx place => do
      if traced then traceChildRecord stx place
      act stx

/--
Elaborates {name}`blocks` as {lit}`blocks.mapM elabBlock` does, and returns the term of the array of
their blocks. In the language server, it reuses the blocks before an edit with
{name}`Incremental.elabChildArray`. The blocks are elaborated by descending {name}`priority` and in
source order among equal priorities, and the array has them in source order.

Each block that has a snapshot of its own reports its trace record in that snapshot.
-/
public def Incremental.elabChildren (blocks : Array VersoBlock)
    (priority : VersoBlock → CallbackM Nat := fun _ => pure 0) : DocElabM Term := do
  let genre : Term := ⟨(← readThe DocElabContext).genreSyntax⟩
  Incremental.elabChildrenWithTraceRecords (blocks.map (·.raw)) (elabBlock ⟨·⟩)
    (← ``(Verso.Doc.Block $genre))
    (nonIncremental := fun stx => return !(← hasIncrementalExpander ⟨stx⟩))
    (priority := (priority ⟨·⟩))

/--
The opening line of the directive {name}`stx` as syntax, with its opening delimiter, or
{name}`none` for another block.
-/
def directiveOpeningLine (stx : Syntax) : Option Syntax :=
  (PartialDirectiveView.of ⟨stx⟩).map fun v => match v.openingLine with
    | .named name args => mkNullNode #[v.opener, name, mkNullNode args]
    | .nameMissing => mkNullNode #[v.opener, .missing, mkNullNode]

/--
Elaborates the children described by {name}`c` with {name}`elabChildren` and returns the term made by
{name}`ChildrenThen.toResult`, restoring the environment afterwards when
{name}`ChildrenThen.withoutModifyingEnv` is true.
-/
def Incremental.ChildrenThen.elabUsing (c : ChildrenThen) (elabChildren : DocElabM Term) :
    DocElabM Term := do
  let env ← getEnv
  try
    let result := do c.toResult (← elabChildren)
    -- Hovers in the children and in the result find their definitions after the environment is set
    -- back. Chunks of the children would be removed with it, so the children don't get any.
    if c.withoutModifyingEnv then
      withSaveInfoContext <|
        withTheReader DocElabContext ({ · with childDefinitionPrefix := .anonymous }) result
    else result
  finally
    if c.withoutModifyingEnv then setEnv env

/--
Elaborates the children described by {name}`c` as those of the block {name}`stx`, as
{name}`Incremental.elabChildrenThen` describes, and returns the term made by
{name}`ChildrenThen.toResult`.

A part command that calls this function to elaborate a directive's children incrementally must have
the attribute {lit}`incremental`.
-/
public def Incremental.ChildrenThen.elab (c : ChildrenThen) (stx : Syntax) : DocElabM Term := do
  try
    let some candidate := (← readThe DocElabContext).candidate?
      | throwError m!"`Incremental.ChildrenThen.elab` runs only in an expander or a part command \
          that has the attribute `incremental`"
    unless ← isIncrementalElab candidate do
      throwError m!"`{.ofConstName candidate}` elaborates children with \
        `Incremental.ChildrenThen.elab` and doesn't have the attribute `incremental`. Add the \
        attribute `incremental` to `{.ofConstName candidate}`."
    c.elabUsing do
      if (PartialDirectiveView.of ⟨stx⟩).isSome then
        Incremental.withNarrowedReuse directiveOpeningLine stx
          (Incremental.elabChildren c.children c.priority)
      else Incremental.elabChildren c.children c.priority
  finally
    c.cleanup

/--
The directive expander that runs {name}`expander` and then elaborates the children described by its
result.

Outside of a directive's elaboration, as for a caller of {name}`directiveExpandersFor`, the children
run without a snapshot bundle.
-/
public def IncrementalDirectiveExpander.toDirectiveExpander
    (expander : IncrementalDirectiveExpander) : DirectiveExpander :=
  fun args blocks => do
    let some stx := (← readThe DocElabContext).directive?
      | withTheReader DocElabContext ({ · with snap? := none }) do
          let children ← expander args blocks
          try
            return #[← children.elabUsing
              (Incremental.elabChildren children.children children.priority)]
          finally children.cleanup
    let children ← withTheReader DocElabContext ({ · with snap? := none }) (expander args blocks)
    -- A reused child keeps what it observed, so the children don't observe the directive's syntax.
    withTheReader DocElabContext ({ · with directive? := none }) do
      return #[← children.elab stx]
