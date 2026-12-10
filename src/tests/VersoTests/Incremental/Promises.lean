/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
public import Verso.Doc.Elab.Incremental

set_option doc.verso true

/-!
Tests of {name}`Verso.Doc.Elab.Incremental.runChildren`, which runs the children of an incremental
command and reports each through a snapshot of its own. The tests are named after the promises for
the children's snapshots.

A failure means that a child's snapshot is missing, wrong, or never resolved, which keeps the
language server from completing its elaboration of the file. It can also mean that a child is
reused when it shouldn't be or elaborated when it could be reused, or that an old child that no
command uses keeps running. The tests run {lit}`runChildren` directly in an empty environment, with
a snapshot bundle made for the test, and read the snapshots from the bundle's promise.
-/

open Lean Elab Command Language Errata Verso.Doc.Elab.Incremental

namespace Verso.Tests.Incremental.Promises

/--
Runs a command elaboration action in an empty environment, with the snapshot bundle {name}`snap`.
-/
def runCommand (snap : SnapshotBundle DynamicSnapshot) (act : CommandElabM Unit) :
    IO (Except Exception Command.State) := do
  let env ← mkEmptyEnvironment
  let ctx : Command.Context := {
    fileName := "<test>", fileMap := default, snap? := some snap, cancelTk? := none }
  return (← (act ctx |>.run (Command.mkState env)).toBaseIO).map (·.2)

/--
A child with an atom as its syntax. It counts its runs in {name}`runs`, logs a message, and then
throws {name}`fail` if it is given.
-/
def child (name : String) (runs : IO.Ref Nat) (fail : Option Exception := none) : CommandChild where
  stx := mkAtom name
  desc := name
  act _ := do
    runs.modify (· + 1)
    logInfo m!"{name} ran"
    if let some e := fail then throw e

/--
Runs {name}`children` with a new bundle whose old snapshot is {name}`old?`. Returns the parent
snapshot and the command state afterwards, which is {name}`none` when {lit}`runChildren` threw.
-/
def runWith (children : Array CommandChild) (old? : Option CommandChildrenSnapshot := none) :
    IO (CommandChildrenSnapshot × Option Command.State) := do
  let new ← IO.Promise.new
  let old? := old?.map fun old =>
    { stx := .missing, val := .finished none (DynamicSnapshot.ofTyped old) }
  let res ← runCommand { old?, new } (runChildren { old?, new } "parent" children)
  let some dyn := new.result?.get | throw <| .userError "the parent snapshot wasn't resolved"
  let some parent := dyn.toTyped? CommandChildrenSnapshot
    | throw <| .userError "the parent snapshot isn't a CommandChildrenSnapshot"
  return (parent, res.toOption)

/-- The texts of a child snapshot's messages. -/
def messages (s : CommandChildSnapshot) : IO (Array String) :=
  s.diagnostics.msgLog.toArray.mapM (·.data.toString)

/-- Whether every child's snapshot task has finished, and if so, the children's descriptions. -/
def finished (parent : CommandChildrenSnapshot) : IO (Bool × Array String) := do
  let done ← parent.children.allM (IO.hasFinished ·.task)
  return (done, if done then parent.children.map (·.get.desc) else #[])

/--
An exception in a child becomes one of its messages, and the children after it run and their
snapshots are resolved.
-/
@[test]
def promisesAfterException: Test := do
  let runs ← IO.mkRef 0
  let (parent, state?) ← runWith
    #[child "a" runs, child "b" runs (some (.error .missing "b failed")), child "c" runs]
  assertTrue state?.isSome "runChildren threw"
  assertBEq (true, #["a", "b", "c"]) (← finished parent)
  assertBEq #["b ran", "b failed"] (← messages parent.children[1]!.get)
  assertBEq 3 (← runs.get)

/--
An interrupt in a child is rethrown, and the children after it don't run. The interrupted child's
snapshot is resolved without a saved state, and the snapshots of the children after it are resolved
empty.
-/
@[test]
def promisesAfterInterrupt: Test := do
  let runs ← IO.mkRef 0
  let (parent, state?) ← runWith
    #[child "a" runs, child "b" runs (some (.internal interruptExceptionId)), child "c" runs]
  assertTrue state?.isNone "runChildren didn't rethrow the interrupt"
  assertBEq (true, #["a", "b", ""]) (← finished parent)
  assertTrue parent.children[1]!.get.state?.isNone "the interrupted child has a saved state"
  assertBEq 2 (← runs.get)

/--
A child whose syntax equals the old child's is reused with its messages and doesn't run. The first
child whose syntax differs or that isn't reusable runs, and so does every child after it.
-/
@[test]
def promisesReuse: Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[child "a" runs, child "b" runs]
  result "same syntax" do
    runs.set 0
    let (parent, _) ← runWith #[child "a" runs, child "b" runs] (old? := some old)
    assertBEq 0 (← runs.get)
    assertBEq #["b ran"] (← messages parent.children[1]!.get)
  result "the first child changed" do
    runs.set 0
    let (parent, _) ← runWith #[child "x" runs, child "b" runs] (old? := some old)
    assertBEq 2 (← runs.get)
    assertBEq (true, #["x", "b"]) (← finished parent)
  result "a child that isn't reusable" do
    runs.set 0
    discard <| runWith #[{ child "a" runs with reusable := false }, child "b" runs]
      (old? := some old)
    assertBEq 2 (← runs.get)

/--
Each child's snapshot is resolved before the next child finishes, so that the language server can
report each child as soon as it is done. The first child's snapshot is finished while the second
child is still running.
-/
@[test]
def promisesResolvedInOrder: Test := do
  let started ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let waiting : CommandChild := { stx := mkAtom "b", desc := "b", act _ := do
    started.resolve ()
    discard <| IO.wait release.result? }
  let new ← IO.Promise.new
  let run ← IO.asTask <| runCommand { old? := none, new }
    (runChildren { old? := none, new } "parent" #[child "a" (← IO.mkRef 0), waiting])
  try
    discard <| IO.wait started.result?
    let some dyn ← IO.wait new.result? | failHere "the parent snapshot wasn't resolved"
    let some parent := dyn.toTyped? CommandChildrenSnapshot
      | failHere "not a CommandChildrenSnapshot"
    let some first := parent.children[0]? | failHere "the parent snapshot has no children"
    assertTrue (← IO.hasFinished first.task)
      "the first child's snapshot isn't resolved while the second child runs"
  finally
    release.resolve ()
    discard <| IO.wait run

/-- Waits for at most five seconds for {name}`task` to finish, and returns whether it did. -/
def finishesInTime (task : Task α) : IO Bool := do
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) - start ≥ 5000 then return false
    IO.sleep 10
  return true

/--
A command that is cancelled while it waits for an old child that it could reuse stops waiting, and
the old child, which isn't used by any command, is cancelled.
-/
@[test]
def promisesCancelWaitedOldChild: Test := do
  let runs ← IO.mkRef 0
  let oldCancelTk ← IO.CancelToken.new
  let running ← IO.Promise.new (α := CommandChildSnapshot)
  let oldChild : SnapshotTask CommandChildSnapshot :=
    { stx? := some (mkAtom "a"), task := running.resultD default, cancelTk? := some oldCancelTk }
  let old : CommandChildrenSnapshot := { diagnostics := .empty, children := #[oldChild] }
  let old? := some { stx := .missing, val := .finished none (DynamicSnapshot.ofTyped old) }
  let new ← IO.Promise.new
  let run ← IO.asTask <|
    runCommand { old?, new } (runChildren { old?, new } "parent" #[child "a" runs])
  try
    let some dyn ← IO.wait new.result? | failHere "the parent snapshot wasn't resolved"
    let some parent := dyn.toTyped? CommandChildrenSnapshot
      | failHere "not a CommandChildrenSnapshot"
    -- The language server cancels a command through its snapshot tree.
    for c in parent.children do c.cancelRec
    assertTrue (← finishesInTime run) "the cancelled command kept waiting for the old child"
    assertTrue (← oldCancelTk.isSet) "the old child wasn't cancelled"
    assertBEq 0 (← runs.get)
  finally
    running.resolve default

/-- Whether each child's snapshot task has a cancellation token that is set. -/
public def cancelled (parent : CommandChildrenSnapshot) : IO (Array Bool) :=
  parent.children.mapM fun t => match t.cancelTk? with
    | some tk => tk.isSet
    | none => pure false

/--
An old child that has no new child at its position is cancelled, and the reused child before it
isn't. In a document, this happens to the child that closes the document's parts and checks its
links, when a block is added after the last block. The old last block's command then becomes
{lit}`addBlockCmd`, the Lean command of a top-level block that isn't the last.
-/
@[test]
def promisesCancelOldChildren: Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[child "a" runs, child "b" runs]
  assertBEq #[false, false] (← cancelled old)
  discard <| runWith #[child "a" runs] (old? := some old)
  assertBEq #[false, true] (← cancelled old)

/--
An old child whose syntax differs from the new child's is cancelled, so that the work for text that
is gone stops.
-/
@[test]
def promisesCancelChangedOldChild: Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[child "a" runs]
  discard <| runWith #[child "x" runs] (old? := some old)
  assertBEq #[true] (← cancelled old)

/--
A reused child's changes to the environment are in the command state after it, as after the run that
elaborated it, although the child doesn't run again.
-/
@[test]
def promisesRestoreState: Test := do
  let named : CommandChild :=
    { stx := mkAtom "a", desc := "a", act _ := modifyEnv (·.setMainModule `a) }
  let (old, _) ← runWith #[named]
  let (_, state?) ← runWith #[{ named with act _ := pure () }] (old? := some old)
  assertBEq (some `a) (state?.map (·.env.mainModule))

/--
A child runs without the command's snapshot bundle, so that a Lean command elaborated inside it
can't resolve or cancel the snapshots of the command that runs it.
-/
@[test]
def promisesChildWithoutBundle: Test := do
  let sawBundle ← IO.mkRef true
  discard <| runWith #[{ stx := mkAtom "a", desc := "a", act _ := do
    sawBundle.set (← read).snap?.isSome }]
  assertBEq false (← sawBundle.get)

/-- The value of the custom info that {lit}`marking` adds to the info trees. -/
structure Marker where
  name : String
deriving TypeName

/-- A child that adds a custom info with a {name}`Marker` to the info trees. -/
def marking (name : String) : CommandChild where
  stx := mkAtom name
  desc := name
  act _ := pushInfoLeaf (.ofCustomInfo { stx := mkAtom name, value := Dynamic.mk (Marker.mk name) })

/-- The names of the markers in an info tree, filling its holes from {name}`lazy`. -/
partial def markers (lazy : PersistentHashMap MVarId (Task InfoTree)) : InfoTree → Array String
  | .context _ t => markers lazy t
  | .node i cs =>
    let here := match i with
      | .ofCustomInfo ⟨_, d⟩ => (d.get? Marker).toArray.map (·.name)
      | _ => #[]
    cs.foldl (init := here) fun acc c => acc ++ markers lazy c
  | .hole id => (lazy.find? id).map (markers lazy ·.get) |>.getD #[]

/--
A reused child's snapshot has its info tree, which the language server reads for hovers before the
command is finished.
-/
@[test]
def promisesReusedInfoInSnapshot: Test := do
  let (old, _) ← runWith #[marking "a"]
  let (parent, _) ← runWith #[marking "a"] (old? := some old)
  let some tree := parent.children[0]!.get.info.get.infoTree? | failHere "no info tree"
  assertBEq #["a"] (markers {} tree)

/--
Two children's info trees are both in the command's info trees, each once. Verso's language server
handlers read the command's info trees, so each child's tree must be there.
-/
@[test]
def promisesTwoChildrenInCommand: Test := do
  let (_, state?) ← runWith #[marking "a", marking "b"]
  let some s := state? | failHere "runChildren threw"
  assertBEq #["a", "b"] (s.infoState.trees.foldl (init := #[]) fun acc t =>
    acc ++ markers s.infoState.lazyAssignment t)

/--
A child with {name}`stx` as its syntax. It counts its runs in {name}`runs` and adds a custom info
with a marker at its syntax.
-/
def markingAt (stx : Syntax) (runs : IO.Ref Nat) : CommandChild where
  stx
  desc := "a"
  act key := do
    runs.modify (· + 1)
    pushInfoLeaf (.ofCustomInfo { stx := key, value := Dynamic.mk (Marker.mk "a") })

/-- An atom {lit}`a` at the start of {name}`text`, with the rest of the text as its whitespace. -/
def atomIn (text : String) : Syntax :=
  let stop := (0 : String.Pos.Raw) + 'a'
  .atom (.original ⟨text, 0, 0⟩ 0 ⟨text, stop, text.rawEndPos⟩ stop) "a"

/--
The end of the trailing whitespace of each marker's syntax in an info tree, filling its holes from
{name}`lazy`.
-/
partial def trailingEnds (lazy : PersistentHashMap MVarId (Task InfoTree)) :
    InfoTree → Array String.Pos.Raw
  | .context _ t => trailingEnds lazy t
  | .node i cs =>
    let here := match i with
      | .ofCustomInfo ⟨stx, d⟩ =>
        if (d.get? Marker).isSome then stx.getTrailingTailPos?.toArray else #[]
      | _ => #[]
    cs.foldl (init := here) fun acc c => acc ++ trailingEnds lazy c
  | .hole id => (lazy.find? id).map (trailingEnds lazy ·.get) |>.getD #[]

/--
An elaborated child's info tree in the command's info trees has the child's trailing whitespace, as
in the snapshot tree. Hovers and references in the whitespace after a block depend on it.
-/
@[test]
def promisesInfoTrailing: Test := do
  let text := "a\n"
  let (parent, state?) ← runWith #[markingAt (atomIn text) (← IO.mkRef 0)]
  let some s := state? | failHere "runChildren threw"
  assertBEq #[text.rawEndPos] (s.infoState.trees.foldl (init := #[]) fun acc t =>
    acc ++ trailingEnds s.infoState.lazyAssignment t)
  let some tree := (toSnapshotTree parent.children[0]!.get).children[0]!.get.element.infoTree?
    | failHere "no info tree"
  assertBEq #[text.rawEndPos] (trailingEnds {} tree)

/--
A child that is reused after its trailing whitespace changed has the new trailing whitespace in the
command's info trees, as an elaboration of the new text gives it. Its snapshot tree keeps the old
trailing whitespace. The child's action runs only once, so the second elaboration reused the child.
-/
@[test]
def promisesReusedInfoTrailing: Test := do
  let oldText := "a\n"
  let newText := "a\n\n"
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[markingAt (atomIn oldText) runs]
  let (parent, state?) ← runWith #[markingAt (atomIn newText) runs] (old? := some old)
  let some s := state? | failHere "runChildren threw"
  assertBEq 1 (← runs.get)
  assertBEq #[newText.rawEndPos] (s.infoState.trees.foldl (init := #[]) fun acc t =>
    acc ++ trailingEnds s.infoState.lazyAssignment t)
  let some tree := (toSnapshotTree parent.children[0]!.get).children[0]!.get.element.infoTree?
    | failHere "no info tree"
  assertBEq #[oldText.rawEndPos] (trailingEnds {} tree)

/-- The names of the markers outside of holes ({name}`InfoTree.hole`) in a command's info trees. -/
def markersOutsideHoles (s : Command.State) : Array String :=
  s.infoState.trees.foldl (init := #[]) fun acc t => acc ++ markers {} t

/--
A child's info trees are in the command's info trees outside of holes, both when the child is
elaborated and when it is reused. To find proofs to fold, for example, Lean's language server reads
the command's info trees without filling in holes. Verso's language server handlers read the
command's info trees for link and footnote highlights and references.
-/
@[test]
def promisesInfoInCommand: Test := do
  let runs ← IO.mkRef 0
  let (old, elaborated?) ← runWith #[markingAt (mkAtom "a") runs]
  let (_, reused?) ← runWith #[markingAt (mkAtom "a") runs] (old? := some old)
  assertBEq 1 (← runs.get)
  result "elaborated" do
    let some s := elaborated? | failHere "runChildren threw"
    assertBEq #["a"] (markersOutsideHoles s)
  result "reused" do
    let some s := reused? | failHere "runChildren threw"
    assertBEq #["a"] (markersOutsideHoles s)

/--
A child that counts its runs in {name}`runs` and adds a hole to the command's info trees.

The command's {name}`InfoState.lazyAssignment` maps the hole to a finished task whose tree is a
custom info node with a {name}`Marker`. Lean records the info trees of asynchronous elaboration
tasks this way.
-/
def markingLazily (runs : IO.Ref Nat) : CommandChild where
  stx := mkAtom "a"
  desc := "a"
  act _ := do
    runs.modify (· + 1)
    let hole ← liftCoreM mkFreshMVarId
    let tree : InfoTree :=
      .node (.ofCustomInfo { stx := mkAtom "a", value := Dynamic.mk (Marker.mk "a") }) {}
    modifyInfoState fun s => { s with
      trees := s.trees.push (.hole hole)
      lazyAssignment := s.lazyAssignment.insert hole (.pure tree) }

/--
After a child is reused, a reader that fills in holes finds the info trees of the child's
asynchronous elaboration tasks in the command's info trees. The child's snapshot has them in the
filled holes of {name}`CommandChildSnapshot.info`. The language server fills in holes to answer
hovers inside proofs that are elaborated as asynchronous elaboration tasks.
-/
@[test]
def promisesReusedLazyInfo: Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[markingLazily runs]
  let (parent, state?) ← runWith #[markingLazily runs] (old? := some old)
  assertBEq 1 (← runs.get)
  result "the command's info trees" do
    let some s := state? | failHere "runChildren threw"
    assertBEq #["a"] (s.infoState.substituteLazy.get.trees.foldl (init := #[]) fun acc t =>
      acc ++ markers {} t)
  result "the snapshot's info tree" do
    let some tree := parent.children[0]!.get.info.get.infoTree? | failHere "no info tree"
    assertBEq #["a"] (markers {} tree)

/-- The names of the markers in the info trees that the snapshot tree {name}`t` reports. -/
def reportedMarkers (t : SnapshotTree) : Array String :=
  t.getAll.foldl (init := #[]) fun acc s => acc ++ (s.infoTree?.map (markers {}) |>.getD #[])

/-- The names of the markers in the command's info trees. -/
def commandMarkers (s : Command.State) : Array String :=
  s.infoState.trees.foldl (init := #[]) fun acc t => acc ++ markers s.infoState.lazyAssignment t

/--
Every child's info tree is in the command's info trees once. Among the info trees that the
snapshots report, it is there once when the child's snapshot reports it, and not at all otherwise.
-/
@[test]
def promisesInfoReportedOnce: Test := do
  let (parent, state?) ← runWith #[marking "a", { marking "b" with reportsInfo := false }]
  let some s := state? | failHere "runChildren threw"
  assertBEq #["a", "b"] (commandMarkers s)
  assertBEq #["a"] (reportedMarkers (toSnapshotTree parent))

/--
A reused child's snapshot reports the child's info tree exactly when the new child's
{name}`CommandChild.reportsInfo` says so, also when the old child's said otherwise.
-/
@[test]
def promisesReusedReportsInfo: Test := do
  for (name, before, after) in [("now reported", false, true), ("no longer reported", true, false)] do
    result name do
      let runs ← IO.mkRef 0
      let child (reportsInfo : Bool) := { markingAt (mkAtom "a") runs with reportsInfo }
      let (old, _) ← runWith #[child before]
      let (parent, state?) ← runWith #[child after] (old? := some old)
      let some s := state? | failHere "runChildren threw"
      assertBEq 1 (← runs.get)
      assertBEq #["a"] (commandMarkers s)
      assertBEq (if after then #["a"] else #[]) (reportedMarkers (toSnapshotTree parent))
