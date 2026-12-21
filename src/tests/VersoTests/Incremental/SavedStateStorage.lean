/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import all VersoTests.Incremental.DocsCommandSnapshots

set_option doc.verso true

/-!
Tests that the storage of the link and footnote tables in the states saved after the top-level
blocks of a {lit}`#docs` document grows about linearly with the number of blocks. The states that
are saved after consecutive blocks share the parts of the tables that they have in common.

A failure means that a block's saved state has its own copy of the uses or definitions of the
earlier blocks, so the storage grows quadratically. The tests elaborate documents with Lean's
incremental processing of commands under the options of the language server.
-/

namespace Verso.Tests.Incremental.SavedStateStorage

open Lean Elab Command Language
open Verso.Doc.Elab
open Verso.Doc.Concrete (DocElabEnvironment docEnvironmentExt)
open Verso.Tests.Incremental.DocsCommandSnapshots (docsParent elabInput)

/--
Counts the slots of the heap arrays of a value that haven't been counted yet. The state is the set
of the addresses of the arrays that have been counted.
-/
class CountNewArraySlots (σ : Type) where
  countNewArraySlots : σ → StateT (Std.HashSet USize) IO Nat

open CountNewArraySlots

meta unsafe def countNewSlotsOfArrayUnsafe {α : Type} (a : Array α) :
    StateT (Std.HashSet USize) IO Nat := do
  let p := ptrAddrUnsafe a
  if (← get).contains p then return 0
  modify (·.insert p)
  return a.size

/-- The slots of the array {name}`a`, or 0 if {name}`a` has been counted. -/
@[implemented_by countNewSlotsOfArrayUnsafe]
meta opaque countNewSlotsOfArray {α : Type} (a : Array α) : StateT (Std.HashSet USize) IO Nat

meta instance : CountNewArraySlots (Array α) := ⟨countNewSlotsOfArray⟩

/-- The slots of the arrays of a persistent array's nodes that haven't been counted yet. -/
meta partial def countNewSlotsOfArrayNode {α : Type} :
    PersistentArrayNode α → StateT (Std.HashSet USize) IO Nat
  | .leaf vs => countNewSlotsOfArray vs
  | .node cs => do
    let n ← countNewSlotsOfArray cs
    -- The children of an array that has been counted have been counted too.
    if n == 0 then return 0
    cs.foldlM (init := n) fun n c => return n + (← countNewSlotsOfArrayNode c)

meta instance : CountNewArraySlots (PersistentArray α) where
  countNewArraySlots a :=
    return (← countNewSlotsOfArrayNode a.root) + (← countNewSlotsOfArray a.tail)

/--
The slots of the arrays of a persistent hash map's nodes and of its values that haven't been counted
yet.
-/
meta partial def countNewSlotsOfHashMapNode {α β : Type} [CountNewArraySlots β] :
    PersistentHashMap.Node α β → StateT (Std.HashSet USize) IO Nat
  | .entries es => do
    let n ← countNewSlotsOfArray es
    -- The entries of an array that has been counted have been counted too.
    if n == 0 then return 0
    es.foldlM (init := n) fun n e => match e with
      | .entry _ v => return n + (← countNewArraySlots v)
      | .ref c => return n + (← countNewSlotsOfHashMapNode c)
      | .null => return n
  | .collision ks vs _ => do
    let n := (← countNewSlotsOfArray ks) + (← countNewSlotsOfArray vs)
    vs.foldlM (init := n) fun n v => return n + (← countNewArraySlots v)

meta instance [BEq α] [Hashable α] [CountNewArraySlots β] :
    CountNewArraySlots (PersistentHashMap α β) := ⟨(countNewSlotsOfHashMapNode ·.root)⟩

meta instance : CountNewArraySlots DocUses := ⟨(countNewArraySlots ·.useSites)⟩

meta instance : CountNewArraySlots (DocDef α) := ⟨fun _ => pure 0⟩

/-- The slots of the arrays of the link, footnote and image tables of a document's state. -/
meta def countNewSlotsOfTables (st : DocElabEnvironment) : StateT (Std.HashSet USize) IO Nat := do
  return (← countNewArraySlots st.docState.linkRefs) +
    (← countNewArraySlots st.docState.footnoteRefs) +
    (← countNewArraySlots st.docState.imageRefs) +
    (← countNewArraySlots st.partState.linkDefs) +
    (← countNewArraySlots st.partState.footnoteDefs) +
    (← countNewArraySlots st.partState.footnoteUses)

/--
The number of array slots that the link, footnote and image tables occupy in all the states saved
after the top-level blocks of the {lit}`#docs` command {name}`input`.
-/
meta def tableSlots (input : String) : CommandElabM Nat := do
  let some parent := docsParent (← elabInput input none) | throwError "The document has no children"
  let mut counted : Std.HashSet USize := {}
  let mut slots := 0
  for c in parent.children do
    let some s := (← IO.wait c.task.task).state? | continue
    let (n, counted') ← (countNewSlotsOfTables (docEnvironmentExt.getState s.env)).run counted
    slots := slots + n
    counted := counted'
  return slots

/--
A {lit}`#docs` document with {name}`n` paragraphs, each made by {name}`paragraph` from its number,
followed by {name}`ending`.
-/
meta def docs (n : Nat) (paragraph : Nat → String) (ending : String) : String := Id.run do
  let mut s := "#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n"
  for i in 1...=n do
    s := s ++ paragraph i
  return s ++ ending ++ ":::::::\n"

/--
Whether the storage of the tables for each paragraph is less than twice as large at 256 paragraphs
as at 64. With quadratic storage, it is four times as large.
-/
meta def growsLinearly (paragraph : Nat → String) (ending : String := "") : CommandElabM Bool := do
  let small ← tableSlots (docs 64 paragraph ending)
  let large ← tableSlots (docs 256 paragraph ending)
  return large / 256 < 2 * (small / 64)

/-
The link and footnote tables of the saved states grow about linearly when every paragraph uses the
same link and footnote, and when every paragraph uses and defines its own.
-/
/--
info: the same labels: true
---
info: a label for each paragraph: true
-/
#test_msgs in
run_cmd do
  let same (i : Nat) := s!"Tree {i} [see][oak] and[^acorn].\n\n"
  let definitions := "[oak]: https://example.com/oak\n\n[^acorn]: Acorns.\n\n"
  logInfo m!"the same labels: {← growsLinearly same definitions}"
  let each (i : Nat) :=
    s!"Tree {i} [see][oak{i}] and[^acorn{i}].\n\n[oak{i}]: https://example.com/{i}\n\n\
      [^acorn{i}]: Acorn {i}.\n\n"
  logInfo m!"a label for each paragraph: {← growsLinearly each}"
