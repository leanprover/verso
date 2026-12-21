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
meta import VersoTests.Incremental.ChildDefinitions.Documents

set_option doc.verso true

/-!
Tests of the chunks that an edit makes again. A chunk of the children of a block is kept when the
children that it contains are reused, and a chunk of top-level blocks is kept when the blocks are
reused.

A failure means that an edit compiles chunks whose children didn't change, or keeps a chunk whose
children did. The tests elaborate {lit}`#docs` documents with Lean's incremental
processing of commands under the options of the language server.
-/

namespace Verso.Tests.Incremental.ChildDefinitions.Edits

open Lean Elab Command Language
open Verso.Tests.Incremental.ChildDefinitions
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)

meta unsafe def sameObjectUnsafe (a b : ConstantInfo) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Whether {name}`a` and {name}`b` are the same object in memory. -/
@[implemented_by sameObjectUnsafe]
meta opaque sameObject (a b : ConstantInfo) : Bool

/--
Describes the edit from the document of {name}`old` to that of {name}`new`: how many chunks of
children and of top-level blocks it keeps and makes, and whether the definitions' names and the
document's value equal those of a fresh elaboration of {name}`new`.
-/
meta def afterEdit (old new : String) : CommandElabM String := do
  let before ← elabDocs old
  let after ← elabInput (docs new) (some before)
  waitForAll (toSnapshotTree after.initialSnap)
  let fresh ← elabDocs new
  let oldDefs := definitionsOf before
  -- The definitions of top-level blocks have blocks as values, and the chunks arrays.
  let ofArray (info : ConstantInfo) := match info.type with
    | .forallE _ _ body _ => body.isAppOf ``Array
    | _ => false
  let made := (definitionsOf after).filter (ofArray ·.2)
  let kept := made.filter fun (n, info) =>
    oldDefs.any fun (n', info') => n == n' && sameObject info info'
  return s!"{kept.size} kept, {made.size - kept.size} made, \
    names as fresh: {definitionNames after == definitionNames fresh}, \
    value as fresh: {(← partOf after) == (← partOf fresh)}"

/-
An edit in a child makes the chunk of 64 children that contains it again, and those after it, and
keeps those before. The directive has 200 children, which make three chunks. A child added after
128 children keeps their two chunks.
-/
/--
info: edit in the last child: 3 kept, 0 made, names as fresh: true, value as fresh: true
edit in the first child: 0 kept, 3 made, names as fresh: true, value as fresh: true
edit in the 101st child: 1 kept, 2 made, names as fresh: true, value as fresh: true
a child added after 128: 2 kept, 0 made, names as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let directive (n : Nat) (edited : Nat) :=
    s!":::kept\n{(paragraphs n).replace s!"number {edited} grows" s!"number {edited} rises"}:::\n"
  let mut lines := #[]
  for (name, n, edited) in [("the last child", 200, 199), ("the first child", 200, 0),
      ("the 101st child", 200, 100)] do
    lines := lines.push s!"edit in {name}: {← afterEdit (directive n n) (directive n edited)}"
  lines := lines.push s!"a child added after 128: \
    {← afterEdit (directive 128 128) (directive 129 129)}"
  logInfo ("\n".intercalate lines.toList)

/-
An edit in a top-level block makes the chunks of blocks that contain it again, and those after it,
and keeps those before. The document has 130 top-level blocks, of which the first 128 are in two
chunks.
-/
/--
info: edit in the last block: 2 kept, 0 made, names as fresh: true, value as fresh: true
edit in the first block: 0 kept, 2 made, names as fresh: true, value as fresh: true
edit in the 101st block: 1 kept, 1 made, names as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let blocks (edited : Nat) :=
    (paragraphs 130).replace s!"number {edited} grows" s!"number {edited} rises"
  let mut lines := #[]
  for (name, edited) in
      [("the last block", 129), ("the first block", 0), ("the 101st block", 100)] do
    lines := lines.push s!"edit in {name}: {← afterEdit (blocks 130) (blocks edited)}"
  logInfo ("\n".intercalate lines.toList)
