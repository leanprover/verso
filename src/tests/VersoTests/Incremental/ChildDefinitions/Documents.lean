/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
public meta import VersoTests.Incremental.DocsCommandSnapshots
public meta import VersoTests.Incremental.Children.Reuse

set_option doc.verso true

/-!
Directives, documents and readers of elaborated documents for the tests of the chunks that are made
of the children of blocks and of the top-level blocks of documents.
-/

namespace Verso.Tests.Incremental.ChildDefinitions

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)

/-- The term for the concatenation of the blocks {name}`xs`. -/
meta def concat (xs : Term) : DocElabM Term := ``(Verso.Doc.Block.concat $xs)

/-- A directive whose value is its children's blocks. -/
@[directive]
public meta def kept : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat

/--
A directive whose value is its children's blocks. It discards their changes to the environment, so
they don't have chunks.
-/
@[directive]
public meta def discarded : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents concat (withoutModifyingEnv := true)

/--
A directive whose value is its children's blocks. It discards their changes to the environment when
it has exactly 64 children, which is the size of a chunk.
-/
@[directive]
public meta def discardedAtSixtyFour : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents concat (withoutModifyingEnv := contents.size == 64)

/-- Priority 1 for a block that contains the word {lit}`Pines`, and 0 for every other block. -/
meta def pinesFirst (b : Lean.Doc.VersoBlock) : CallbackM Nat :=
  return if (b.raw.find? fun s => s.isAtom && (s.getAtomVal.splitOn "Pines").length > 1).isSome
    then 1 else 0

/--
A directive whose value is its children's blocks, which elaborates the blocks that contain the word
{lit}`Pines` first.
-/
@[directive]
public meta def ranked : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat (priority := pinesFirst)

/-- A directive whose value is its children's blocks, which it elaborates one after another. -/
@[directive]
public meta def sequence : DirectiveExpanderOf Unit
  | (), contents => do concat (← `(#[$(← contents.mapM elabBlock),*]))

/--
A directive without the attribute {lit}`incremental` whose value is its children's blocks. It
discards their changes to the environment.
-/
@[directive]
public meta def discardsEnvironmentWithoutIncremental : DirectiveExpanderOf Unit
  | (), contents => do
    let blocks ← withoutModifyingEnv <| contents.mapM elabBlock
    ``(Verso.Doc.Block.concat #[$blocks,*])

/--
A part command for the directive {lit}`swapSecondAndThirdBlocks`, which swaps the second and the
third of the current part's blocks.
-/
@[part_command Lean.Doc.Parser.Block.directive]
public meta def swapSecondAndThirdBlocks : PartCommand
  | .directive v => do
    unless v.name.getId == `swapSecondAndThirdBlocks do throwUnsupportedSyntax
    modifyThe PartElabM.State fun st =>
      let bs := st.partContext.blocks
      { st with partContext.blocks := (bs.set 1 (bs.get! 2)).set 2 (bs.get! 1) }
  | _ => throwUnsupportedSyntax

/--
A part command for the directives {lit}`firstVersionOfFirstBlock` and
{lit}`secondVersionOfFirstBlock`, which replace the current part's first block by the application
of {lit}`Values.versionedBlock` to {name}`true` or to {name}`false`, and for the directive
{lit}`popLastBlock`, which removes the part's last block. The module
{lit}`VersoTests.Incremental.ChildDefinitions.Values` defines {lit}`Values.versionedBlock`.
-/
@[part_command Lean.Doc.Parser.Block.directive]
public meta def replaceOrRemoveBlocks : PartCommand
  | .directive v => do
    match v.name.getId with
    | `firstVersionOfFirstBlock | `secondVersionOfFirstBlock =>
      let first := mkCIdent (if v.name.getId == `firstVersionOfFirstBlock then ``true else ``false)
      let block ← `($(mkIdent `Values.versionedBlock) $first)
      modifyThe PartElabM.State fun st =>
        { st with partContext.blocks := st.partContext.blocks.set 0 block }
    | `popLastBlock =>
      modifyThe PartElabM.State fun st =>
        { st with partContext.blocks := st.partContext.blocks.pop }
    | _ => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-- A {lit}`#docs` document with the given blocks, which can use the directives of this module. -/
public meta def docs (blocks : String) : String :=
  s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.ChildDefinitions\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{blocks}:::::::\n"

/--
The lines of {name}`n` paragraphs, each about a tree with its number and the verb {name}`verb`,
separated by blank lines. Each line starts with {name}`first` for the first paragraph and with
{name}`rest` for the others.
-/
public meta def paragraphs (n : Nat) (verb := "grows") (first rest : String := "") : String :=
  String.join <| (List.range n).map fun i =>
    s!"{if i == 0 then first else rest}Tree number {i} {verb} in the forest.\n\n"

meta unsafe def evalDocUnsafe (env : Environment) (opts : Options) (n : Name) :
    IO (Verso.Doc.VersoDoc Verso.Doc.Genre.none) :=
  IO.ofExcept <| env.evalConst (Verso.Doc.VersoDoc Verso.Doc.Genre.none) opts n
    (checkMeta := false)

/--
Evaluates the document that the constant {name}`n` of {name}`env` defines. The constant needn't be
{lit}`meta`, since the test module imports Verso's code as {lit}`meta`.
-/
@[implemented_by evalDocUnsafe]
meta opaque evalDoc (env : Environment) (opts : Options) (n : Name) :
    IO (Verso.Doc.VersoDoc Verso.Doc.Genre.none)

/-- The messages of the elaboration {name}`st`, once its snapshots are finished. -/
public meta def messagesOf (st : IncrementalState) : CommandElabM (Array String) := do
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  tree.getAll.flatMap (·.diagnostics.msgLog.toArray) |>.mapM (·.data.toString)

/--
The constant of the document {lit}`trees` in the environment {name}`env`. A private constant counts
with its name in the source.
-/
meta def treesConstant? (env : Environment) : Option Name :=
  env.constants.map₂.toList.findSome? fun (c, _) =>
    if privateToUserName c == `trees then some c else none

/--
The root part of the document {lit}`trees` after the elaboration {name}`st`. Throws an error with
the elaboration's messages when the document isn't defined.
-/
public meta def rootPart (st : IncrementalState) :
    CommandElabM (Verso.Doc.Part Verso.Doc.Genre.none) := do
  let env := st.commandState.env
  let some name := treesConstant? env
    | throwError "The document is not defined: {← messagesOf st}"
  return (← evalDoc env (← getOptions) name).toPart

/-- The root part of the document {lit}`trees` after the elaboration {name}`st`, as text. -/
public meta def partOf (st : IncrementalState) : CommandElabM String :=
  return toString (repr (← rootPart st))

/--
The constants whose names extend the name of the document {lit}`trees` after the elaboration
{name}`st`, with their names in the source, other than the document's own constant.
-/
public meta def definitionsOf (st : IncrementalState) : Array (Name × ConstantInfo) :=
  st.commandState.env.constants.map₂.toList.toArray.filterMap fun (c, info) =>
    let c := privateToUserName c
    if c != `trees && (`trees).isPrefixOf c then some (c, info) else none

/-- The names of {name}`definitionsOf`, sorted. -/
public meta def definitionNames (st : IncrementalState) : Array Name :=
  (definitionsOf st).map (·.1) |>.qsort Name.lt

/-- The document of the blocks {name}`blocks` elaborated with the options of the language server. -/
public meta def elabDocs (blocks : String) : CommandElabM IncrementalState := do
  let st ← elabInput (docs blocks) none
  waitForAll (toSnapshotTree st.initialSnap)
  return st
