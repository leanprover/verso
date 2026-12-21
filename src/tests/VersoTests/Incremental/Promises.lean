/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Lean.Language.Lean.Util
import Lean.Server.References
public import Verso.Doc.Elab.Incremental
import all Verso.Doc.Elab.Incremental
import all Verso.Doc.Elab.CallbackM
import Verso.Doc.Elab.Extraction

set_option doc.verso true

/-!
Tests of {name}`Verso.Doc.Elab.Incremental.runChildren` and {lit}`elabChildrenByPriority`, which run
children and report each through a snapshot of its own. The language server waits on every child's
snapshot task, so a task that never finishes keeps the language server from completing its
elaboration of the file. A failure means that a child's snapshot is missing, wrong or never
resolved, that a child is reused when it shouldn't be or elaborated when it could be reused, or that
an old child that isn't used keeps running.

The tests run these functions directly in an empty environment, with a snapshot bundle made for the
test, and read the snapshots from the bundle's promise.
-/

open Lean Elab Command Language Errata Verso.Doc.Elab.Incremental

namespace Verso.Tests.Incremental.Promises

/--
Waits for {name}`task` and returns its value. Throws an error that names the task as {name}`what`
when the task hasn't finished within a minute, so that a task that never finishes fails the test
that waits for it.
-/
public def waitInTime (task : Task α) (what := "a task") : IO α := do
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) - start ≥ 60000 then
      throw <| .userError s!"{what} didn't finish within a minute"
    IO.sleep 10
  return task.get

/--
Runs a command elaboration action in an empty environment, with the snapshot bundle {name}`snap`
and the cancellation token {name}`cancelTk?`.
-/
def runCommand (snap : SnapshotBundle DynamicSnapshot) (act : CommandElabM Unit)
    (cancelTk? : Option IO.CancelToken := none) : IO (Except Exception Command.State) := do
  let env ← mkEmptyEnvironment
  let ctx : Command.Context := {
    fileName := "<test>", fileMap := default, snap? := some snap, cancelTk? }
  return (← (act ctx |>.run (Command.mkState env)).toBaseIO).map (·.2)

/--
A child with an atom as its syntax. It counts its runs in {name}`runs`, logs a message, and then
throws {name}`fail` if it is given.
-/
def child (name : String) (runs : IO.Ref Nat) (fail : Option Exception := none) : CommandChild where
  stx := mkAtom name
  desc := name
  act _ _ := do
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
  let done ← parent.children.allM (IO.hasFinished ·.task.task)
  return (done, if done then parent.children.map (·.task.get.desc) else #[])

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
  assertBEq #["b ran", "b failed"] (← messages parent.children[1]!.task.get)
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
  assertTrue parent.children[1]!.task.get.state?.isNone "the interrupted child has a saved state"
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
    assertBEq #["b ran"] (← messages parent.children[1]!.task.get)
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
  let resume ← IO.Promise.new (α := Unit)
  let waiting : CommandChild := { stx := mkAtom "b", desc := "b", act _ _ := do
    started.resolve ()
    discard <| waitInTime resume.result? }
  let new ← IO.Promise.new
  let run ← IO.asTask <| runCommand { old? := none, new }
    (runChildren { old? := none, new } "parent" #[child "a" (← IO.mkRef 0), waiting])
  try
    discard <| waitInTime started.result?
    let some dyn ← waitInTime new.result? | failHere "the parent snapshot wasn't resolved"
    let some parent := dyn.toTyped? CommandChildrenSnapshot
      | failHere "not a CommandChildrenSnapshot"
    let some first := parent.children[0]? | failHere "the parent snapshot has no children"
    assertTrue (← IO.hasFinished first.task.task)
      "the first child's snapshot isn't resolved while the second child runs"
  finally
    resume.resolve ()
    discard <| waitInTime run

/-- Waits for at most five seconds for {name}`task` to finish, and returns whether it did. -/
def finishesInTime (task : Task α) : IO Bool := do
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) - start ≥ 5000 then return false
    IO.sleep 10
  return true

/-- Whether each child's snapshot task has a cancellation token that is set. -/
public def cancelled (parent : CommandChildrenSnapshot) : IO (Array Bool) :=
  parent.children.mapM fun t => match t.task.cancelTk? with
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
The old child at the position of a child that throws an interrupt is cancelled, and so are the old
children after it. The reused child's old snapshot isn't cancelled.
-/
@[test]
def promisesCancelAfterInterrupt: Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[child "a" runs, child "b" runs, child "c" runs]
  discard <| runWith
    #[child "a" runs, child "x" runs (some (.internal interruptExceptionId)), child "c" runs]
    (old? := some old)
  assertBEq #[false, true, true] (← cancelled old)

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
    { stx := mkAtom "a", desc := "a", act _ _ := modifyEnv (·.setMainModule `a) }
  let (old, _) ← runWith #[named]
  let (_, state?) ← runWith #[{ named with act _ _ := pure () }] (old? := some old)
  assertBEq (some `a) (state?.map (·.env.mainModule))

/--
A child runs without the command's snapshot bundle, so that a Lean command elaborated inside it
can't resolve or cancel the snapshots of the command that runs it.
-/
@[test]
def promisesChildWithoutBundle: Test := do
  let sawBundle ← IO.mkRef true
  discard <| runWith #[{ stx := mkAtom "a", desc := "a", act _ _ := do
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
  act _ _ :=
    pushInfoLeaf (.ofCustomInfo { stx := mkAtom name, value := Dynamic.mk (Marker.mk name) })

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
  let some tree := parent.children[0]!.task.get.info.get.infoTree? | failHere "no info tree"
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
  act key _ := do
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
  let child := toSnapshotTree parent.children[0]!.task.get
  let some tree := child.children[0]!.get.element.infoTree? | failHere "no info tree"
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
  let child := toSnapshotTree parent.children[0]!.task.get
  let some tree := child.children[0]!.get.element.infoTree? | failHere "no info tree"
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
  act _ _ := do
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
    let some tree := parent.children[0]!.task.get.info.get.infoTree? | failHere "no info tree"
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

/--
A child that runs children of its own with {name}`runChildren` reports only its own info trees
through its snapshot, and its children report theirs. Among the info trees that the snapshots
report, each marker is there once, and so it is in the command's info trees.
-/
@[test]
def promisesNestedInfoReportedOnce: Test := do
  let outer : CommandChild := { stx := mkAtom "outer", desc := "outer", act _ bundle? := do
    pushInfoLeaf (.ofCustomInfo { stx := mkAtom "outer", value := Dynamic.mk (Marker.mk "outer") })
    let some bundle := bundle? | throwError "the outer child has no bundle"
    runChildren bundle "inner" #[marking "a", marking "b"] }
  let (parent, state?) ← runWith #[outer, marking "c"]
  let some s := state? | failHere "runChildren threw"
  assertBEq #["outer", "a", "b", "c"] (commandMarkers s)
  assertBEq #["a", "b", "outer", "c"] (reportedMarkers (toSnapshotTree parent))

/-! # The Children of a Block -/

/--
Runs a document elaboration action in an empty environment, with the snapshot bundle {name}`snap` in
its context. The action runs as the candidate {lit}`test`, so that children are reused, and with
{name}`inParseErrorRecovery` as the context's
{name}`Verso.Doc.Elab.DocElabContext.inParseErrorRecovery`. Its cancellation token is
{name}`cancelTk?`.
-/
def runDoc (snap : SnapshotBundle DynamicSnapshot) (act : Verso.Doc.Elab.DocElabM α)
    (inParseErrorRecovery : Bool := false) (cancelTk? : Option IO.CancelToken := none) :
    IO (Except Exception α) := do
  let env ← mkEmptyEnvironment
  let ctx : Verso.Doc.Elab.DocElabContext := { (default : Verso.Doc.Elab.DocElabContext) with
    snap? := some snap, candidate? := some `test, inParseErrorRecovery }
  let coreCtx : Core.Context := { fileName := "<test>", fileMap := default, cancelTk? }
  let x : CoreM α := (·.1) <$> ((act.run ctx {} default).run').run'
  (x.run' coreCtx { env }).toBaseIO

/--
The action of a child of a block, given the child's syntax, an atom. It counts its runs in
{name}`runs`, logs a message, and throws {name}`fail` for the child {name}`failing`.
-/
def counting (runs : IO.Ref Nat) (failing : String := "") (fail : Exception := .error .missing "")
    (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
  runs.modify (· + 1)
  logInfo m!"{stx.getAtomVal} ran"
  if stx.getAtomVal == failing then throw fail
  return quote stx.getAtomVal

/--
Runs {name}`elabChildrenByPriority` on atoms with the names {name}`names` and the action
{name}`act`, and returns the snapshot of the children and the terms or the exception.

The bundle is new, and its old snapshot is {name}`old?`. The children run in a block that ends at a
parse error when {name}`inParseErrorRecovery` is true.
-/
def runBlockChildrenWith (names : Array String) (act : Syntax → Verso.Doc.Elab.DocElabM Term)
    (old? : Option BlockChildrenSnapshot := none)
    (nonIncremental : Syntax → Verso.Doc.Elab.DocElabM Bool := fun _ => pure false)
    (inParseErrorRecovery := false) :
    IO (BlockChildrenSnapshot × Except Exception (Array Term)) := do
  let new ← IO.Promise.new
  let old? := old?.map fun old =>
    { stx := .missing, val := .finished none (DynamicSnapshot.ofTyped old) }
  let res ← runDoc { old?, new }
    (elabChildrenByPriority (names.map mkAtom) (fun stx _ => act stx) nonIncremental)
    inParseErrorRecovery
  let some dyn := new.result?.get
    | throw <| .userError "the snapshot of the children wasn't resolved"
  let some parent := dyn.toTyped? BlockChildrenSnapshot
    | throw <| .userError "the snapshot of the children isn't a BlockChildrenSnapshot"
  return (parent, res)

/--
Whether every snapshot task of the children has finished, the snapshot trees of their own children
included, and if so, the atoms of the children's syntax.
-/
def blockChildrenFinished (parent : BlockChildrenSnapshot) : IO (Bool × Array String) := do
  let done ← parent.children.allM fun c =>
    IO.hasFinished c.task.task <&&> c.inner.elim (pure true) (IO.hasFinished ·.task)
  return (done, if done then parent.children.map (·.task.get.stx.getAtomVal) else #[])

/-- Whether each child of a block has a snapshot task with a cancellation token that is set. -/
def blockChildrenCancelled (parent : BlockChildrenSnapshot) : IO (Array Bool) :=
  parent.children.mapM fun c => match c.task.cancelTk? with
    | some tk => tk.isSet
    | none => pure false

/--
An exception or an interrupt in a child of a block is rethrown. The child and the children before it
have their snapshots, and the children after it have empty snapshots.
-/
@[test]
def blockChildPromisesResolved: Test := do
  let runs ← IO.mkRef 0
  for (name, fail) in [("exception", Exception.error .missing "b failed"),
      ("interrupt", .internal interruptExceptionId)] do
    result name do
      let (parent, res) ← runBlockChildrenWith #["a", "b", "c"] (counting runs "b" fail)
      assertTrue (res matches .error _) "the exception wasn't rethrown"
      assertBEq #["a", "b", ""] (parent.children.map (·.task.get.stx.getAtomVal))

/--
A child of a block whose syntax equals the old child's is reused: it doesn't run, and its old term
is returned. The old child at the first changed child's position and the old children after it are
cancelled, also when the changed child throws an exception or an interrupt. The reused child's old
snapshot isn't cancelled.
-/
@[test]
def blockChildPromisesReuseAndCancel: Test := do
  for (name, fail?) in [("normal return", none),
      ("exception", some (Exception.error .missing "x failed")),
      ("interrupt", some (.internal interruptExceptionId))] do
    result name do
      let runs ← IO.mkRef 0
      let (old, _) ← runBlockChildrenWith #["a", "b", "c"] (counting runs)
      runs.set 0
      let act := match fail? with
        | some fail => counting runs "x" fail
        | none => counting runs
      let (_, res) ← runBlockChildrenWith #["a", "x", "c"] act (old? := some old)
      if fail?.isNone then
        assertBEq (some #[some "a", some "x", some "c"])
          (res.toOption.map (·.map (·.raw.isStrLit?)))
        assertBEq 2 (← runs.get)
      assertBEq #[false, true, true] (← blockChildrenCancelled old)

/--
A child of a block that doesn't run children of its own has an empty snapshot tree for them, and the
old child's snapshot tree is cancelled. The old child ran children, and the new child, which
changed, doesn't.
-/
@[test]
def blockChildPromisesUnusedBundle: Test := do
  let runs ← IO.mkRef 0
  let withChildren (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    discard <| elabChildrenByPriority #[mkAtom "inner"] fun stx _ => counting runs (stx := stx)
    return quote stx.getAtomVal
  let (old, _) ← runBlockChildrenWith #["a"] withChildren
  let some oldInner :=
    (old.children[0]?.bind (·.inner)).bind (·.get.toTyped? BlockChildrenSnapshot)
    | failHere "the old child has no snapshot of its own children"
  let (parent, _) ← runBlockChildrenWith #["b"] (counting runs) (old? := some old)
  assertBEq (true, #["b"]) (← blockChildrenFinished parent)
  assertBEq #[true] (← blockChildrenCancelled oldInner)

/--
A child for which {lit}`nonIncremental` is true runs without a bundle and doesn't have a snapshot
task for its own children. The old child at its position ran children, and its snapshot tree of
them is cancelled.
-/
@[test]
def blockChildNonIncrementalAfterChildren : Test := do
  let runs ← IO.mkRef 0
  let withChildren (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    discard <| elabChildrenByPriority #[mkAtom "inner"] fun stx _ => counting runs (stx := stx)
    return quote stx.getAtomVal
  let (old, _) ← runBlockChildrenWith #["a"] withChildren
  let some oldInner :=
    (old.children[0]?.bind (·.inner)).bind (·.get.toTyped? BlockChildrenSnapshot)
    | failHere "the old child has no snapshot of its own children"
  let sawBundle ← IO.mkRef false
  let nonIncrementalAct (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if (← readThe Verso.Doc.Elab.DocElabContext).snap?.isSome then sawBundle.set true
    counting runs (stx := stx)
  let (parent, _) ←
    runBlockChildrenWith #["b"] nonIncrementalAct (old? := some old)
      (nonIncremental := fun _ => pure true)
  assertBEq false (← sawBundle.get)
  assertBEq 1 (toSnapshotTree parent).children.size
  assertBEq #[true] (← blockChildrenCancelled oldInner)

/--
A child of a block is reused only when it ends at a parse error exactly when the old child did. The
last child of a block that ends at a parse error ends there too, so it runs again once the block no
longer ends at a parse error, while the first child is reused.
-/
@[test]
def blockChildParseErrorRecoveryReuse : Test := do
  for (name, inParseErrorRecovery, expected) in [("same", true, 0), ("different", false, 1)] do
    result name do
      let runs ← IO.mkRef 0
      let (old, _) ←
        runBlockChildrenWith #["a", "b"] (counting runs) (inParseErrorRecovery := true)
      runs.set 0
      let (_, res) ← runBlockChildrenWith #["a", "b"] (counting runs) (old? := some old)
        (inParseErrorRecovery := inParseErrorRecovery)
      assertBEq (some #[some "a", some "b"]) (res.toOption.map (·.map (·.raw.isStrLit?)))
      assertBEq expected (← runs.get)
      assertBEq #[false, expected == 1] (← blockChildrenCancelled old)

/-- An atom with the text {name}`val` at {name}`start` in {name}`text`, without whitespace. -/
def atomAt (text : String) (start : String.Pos.Raw) (val : String) : Syntax :=
  let stop := start + val
  .atom (.original ⟨text, start, start⟩ start ⟨text, stop, stop⟩ stop) val

/--
The action of a child of a block that adds a custom info with a {name}`Marker` at the child's syntax
and logs a message. It also adds a reference to the constant {name}`Nat` at the child's syntax.
-/
def markingChild (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
  pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk (Marker.mk stx.getAtomVal) })
  pushInfoLeaf (.ofTermInfo
    { elaborator := .anonymous, stx, lctx := {}, expectedType? := none, expr := mkConst ``Nat })
  logInfo m!"{stx.getAtomVal} ran"
  return quote stx.getAtomVal

/--
The ranges of the references found in the info trees of {name}`t` by a reference request at
{name}`pos`. The language server's handlers find them in the info trees of its snapshots in this way.
-/
def referencesAt (t : SnapshotTree) (fileMap : FileMap) (pos : String.Pos.Raw) :
    Array Lsp.Range := Id.run do
  let lspPos := fileMap.utf8PosToLspPos pos
  let mut ranges := #[]
  for (_, info) in Lean.Server.findModuleRefs fileMap (t.getAll.filterMap (·.infoTree?)) do
    let refs := info.definition.toArray ++ info.usages
    if refs.any fun r => r.range.start ≤ lspPos && lspPos < r.range.end then
      ranges := ranges ++ refs.map (·.range)
  return ranges

/--
The messages and info trees of a block's children are on finished snapshots before the block ends,
and they are found only once after it ends. While the third child runs, the language server finds
the first child's info tree for a hover. After the block ends, a hover at the first child finds its
marker once, and a reference request there finds each child's reference to {name}`Nat` once.
-/
@[test]
def blockChildEarlyInfo : Test := do
  let text := "a b c"
  let atoms := #["a", "b", "c"].map fun v => atomAt text (text.find v).offset v
  let started ← IO.Promise.new (α := Unit)
  let resume ← IO.Promise.new (α := Unit)
  let act (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if stx.getAtomVal == "c" then
      started.resolve ()
      discard <| waitInTime resume.result?
    markingChild stx
  let block : CommandChild := { stx := mkAtom "block", desc := "block", act _ bundle? := do
    discard <| liftTermElabM do
      (elabChildrenByPriority atoms fun stx _ => act stx).run
        { (default : Verso.Doc.Elab.DocElabContext) with snap? := bundle? } {} default }
  let new ← IO.Promise.new
  let run ← IO.asTask <| runCommand { old? := none, new } (runChildren { old? := none, new }
    "parent" #[block])
  let fileMap := FileMap.ofString text
  let aPos := (text.find "a").offset
  try
    discard <| waitInTime started.result?
    let some dyn ← waitInTime new.result? | failHere "the parent snapshot wasn't resolved"
    let some parent := dyn.toTyped? CommandChildrenSnapshot
      | failHere "not a CommandChildrenSnapshot"
    let some inner := parent.children[0]?.bind (·.inner)
      | failHere "the block has no snapshot tree of its own children"
    let some children := (← waitInTime inner.task).toTyped? BlockChildrenSnapshot
      | failHere "the block's snapshot tree isn't a BlockChildrenSnapshot"
    let early ← children.children.extract 0 2 |>.mapM fun c => do
      if ← IO.hasFinished c.task.task then
        let s := c.task.get
        let tree? := s.info.get.infoTree?
        return some ((← s.diagnostics.msgLog.toArray.mapM (·.data.toString)),
          (tree?.map (markers {}) |>.getD #[]))
      else return none
    assertBEq #[some (#["a ran"], #["a"]), some (#["b ran"], #["b"])] early
    let some tree := (toSnapshotTree parent).findInfoTreeAtPos fileMap aPos false |>.get
      | failHere "no info tree for a hover in the first child while the third child runs"
    assertBEq #["a"] (markers {} tree)
  finally
    resume.resolve ()
    discard <| waitInTime run
  let some dyn := new.result?.get | failHere "the parent snapshot wasn't resolved"
  let some parent := dyn.toTyped? CommandChildrenSnapshot | failHere "not a CommandChildrenSnapshot"
  let some tree := (toSnapshotTree parent).findInfoTreeAtPos fileMap aPos false |>.get
    | failHere "no info tree for a hover in the first child after the block ended"
  assertBEq #["a"] (markers {} tree)
  let ranges := atoms.filterMap fun a => a.getRange?.map (·.toLspRange fileMap)
  assertBEq ranges (referencesAt (toSnapshotTree parent) fileMap aPos)

/--
A block's children report their info trees through their own snapshots, and the snapshot of the
command's child that runs the block reports only the block's own info trees. Each marker is once
among the info trees that the snapshots report, and once in the command's info trees.
-/
@[test]
def blockChildInfoReportedOnce : Test := do
  let block : CommandChild := { stx := mkAtom "block", desc := "block", act _ bundle? := do
    pushInfoLeaf (.ofCustomInfo { stx := mkAtom "block", value := Dynamic.mk (Marker.mk "block") })
    discard <| liftTermElabM do
      (elabChildrenByPriority #[mkAtom "a", mkAtom "b"] fun stx _ => markingChild stx).run
        { (default : Verso.Doc.Elab.DocElabContext) with snap? := bundle? } {} default }
  let (parent, state?) ← runWith #[block, marking "c"]
  let some s := state? | failHere "runChildren threw"
  assertBEq #["block", "a", "b", "c"] (commandMarkers s)
  assertBEq #["a", "b", "block", "c"] (reportedMarkers (toSnapshotTree parent))

/-! # Versions That Are Interrupted -/

/--
Starts {name}`runChildren` on {name}`children` in a task of its own, with a new bundle whose old
snapshot is {name}`old?`. Returns the parent snapshot once it is resolved, and the task.
-/
def startWith (children : Array CommandChild) (old? : Option CommandChildrenSnapshot := none) :
    IO (CommandChildrenSnapshot × Task (Except IO.Error (Except Exception Command.State))) := do
  let new ← IO.Promise.new
  let old? := old?.map fun old =>
    { stx := .missing, val := .finished none (DynamicSnapshot.ofTyped old) }
  let run ← IO.asTask (prio := .dedicated) <|
    runCommand { old?, new } (runChildren { old?, new } "parent" children)
  let some dyn ← waitInTime new.result? | throw <| .userError "the parent snapshot wasn't resolved"
  let some parent := dyn.toTyped? CommandChildrenSnapshot
    | throw <| .userError "the parent snapshot isn't a CommandChildrenSnapshot"
  return (parent, run)

/--
Starts {name}`elabChildrenByPriority` on {name}`children` with {name}`act` in a task of its own,
with a new bundle whose old snapshot is {name}`old?`. Returns the snapshot of the children once it is
resolved, and the task.
-/
def startBlockChildren (children : Array Syntax) (act : Syntax → Verso.Doc.Elab.DocElabM Term)
    (old? : Option BlockChildrenSnapshot := none) :
    IO (BlockChildrenSnapshot × Task (Except IO.Error (Except Exception (Array Term)))) := do
  let new ← IO.Promise.new
  let old? := old?.map fun old =>
    { stx := .missing, val := .finished none (DynamicSnapshot.ofTyped old) }
  let run ← IO.asTask (prio := .dedicated) <|
    runDoc { old?, new } (elabChildrenByPriority children fun stx _ => act stx)
  let some dyn ← waitInTime new.result?
    | throw <| .userError "the snapshot of the children wasn't resolved"
  let some parent := dyn.toTyped? BlockChildrenSnapshot
    | throw <| .userError "the snapshot of the children isn't a BlockChildrenSnapshot"
  return (parent, run)

/--
A child of a command with the atom {name}`name` as its syntax, which stands for a top-level block.
It runs {name}`before`, stops if it is cancelled, and then elaborates the block's children
{name}`children` with {name}`act` by the priorities {name}`priority`.
-/
def blockChild (name : String) (children : Array Syntax) (act : Syntax → Verso.Doc.Elab.DocElabM Term)
    (before : IO Unit := pure ())
    (priority : Syntax → Verso.Doc.Elab.CallbackM Nat := fun _ => pure 0) : CommandChild where
  stx := mkAtom name
  desc := name
  act _ bundle? := do
    before
    liftCoreM Core.checkInterrupted
    discard <| liftTermElabM do
      (elabChildrenByPriority children (fun stx _ => act stx) (priority := priority)).run
        { (default : Verso.Doc.Elab.DocElabContext) with snap? := bundle?, candidate? := some `test }
        {} default

/-- Resolves {name}`started` and then waits for {name}`resume`. -/
def pauseAt (started resume : IO.Promise Unit) : IO Unit := do
  started.resolve ()
  discard <| waitInTime resume.result?

/-- Atoms with the names {name}`names`. -/
def atoms (names : List String) : Array Syntax := names.toArray.map mkAtom

/--
The old children that a version receives for its block are cancelled when the version is interrupted
before the block's children. The next version, which cancels it, doesn't run children.
-/
@[test]
def interruptedBeforeChildrenCancelsOld : Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[blockChild "b0" (atoms ["a", "b"]) (counting runs)]
  let some oldChildren :=
    (old.children[0]?.bind (·.inner)).bind (·.get.toTyped? BlockChildrenSnapshot)
    | failHere "the block has no snapshot of its children"
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  try
    let (v1, run1) ← startWith (old? := some old)
      #[blockChild "b1" (atoms ["a", "b1"]) (counting runs) (pauseAt started resume)]
    discard <| waitInTime started.result?
    let (_, run2) ← startWith (old? := some v1)
      #[{ stx := mkAtom "b2", desc := "b2", act _ _ := reached.resolve () }]
    discard <| waitInTime reached.result?
    resume.resolve ()
    discard <| waitInTime run1
    discard <| waitInTime run2
    assertBEq #[true, true] (← blockChildrenCancelled oldChildren)
  finally
    resume.resolve ()

/--
After an edit in a child of a top-level block whose children are elaborated by priority, a version
that is interrupted before it reaches the block's children leaves them to the next version. The next
version reuses the children before the edited one in the order of elaboration, not in source order.

The interrupted version pauses before the block's children until the next version has started its
own block, which waits for the interrupted version.
-/
@[test]
def interruptedBeforeChildrenByPriority : Test := do
  -- The child `z` comes last in source order and is elaborated first: `z`, `a`, `b`.
  let priority (stx : Syntax) : Verso.Doc.Elab.CallbackM Nat :=
    return if stx.getAtomVal == "z" then 1 else 0
  let children (edited suffix : String) :=
    atoms (["a", "b", "z"].map fun c => if c == edited then c ++ suffix else c)
  for (edited, elaborated) in [("a", 2), ("b", 1)] do
    result s!"an edit in {edited}" do
      let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
      let (old, _) ←
        runWith #[blockChild "b0" (children edited "") (counting first) (priority := priority)]
      let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
      try
        let (v1, run1) ← startWith (old? := some old) #[blockChild "b1" (children edited "1")
          (counting second) (pauseAt started resume) (priority := priority)]
        discard <| waitInTime started.result?
        let (_, run2) ← startWith (old? := some v1) #[blockChild "b2" (children edited "2")
          (counting third) (priority := priority) do
            reached.resolve ()
            discard <| waitInTime run1]
        discard <| waitInTime reached.result?
        resume.resolve ()
        discard <| waitInTime run1
        discard <| waitInTime run2
        assertTrue ((← second.get) == 0) "the second version wasn't interrupted before its children"
        assertBEq elaborated (← third.get)
      finally
        resume.resolve ()

/--
An item of a list, given as a node with its marker and its children. It counts the runs of its
children in {name}`runs`, after it runs {name}`before`, stops if it is cancelled, and compares its
marker with the old item's.
-/
def item (runs : IO.Ref Nat) (before : Syntax → IO Unit := fun _ => pure ()) (stx : Syntax) :
    Verso.Doc.Elab.DocElabM Term := do
  before stx
  Core.checkInterrupted
  withNarrowedReuse (some ·[0]) stx do
    discard <| elabChildrenByPriority stx[1].getArgs fun child _ => counting runs (stx := child)
  return quote stx[0].getAtomVal

/-- The syntax of an item with the marker {name}`marker` and the children {name}`children`. -/
def itemStx (marker : String) (children : List String) : Syntax :=
  mkNode `item #[mkAtom marker, mkNullNode (atoms children)]

/--
A version whose top-level block is cancelled while it restores the block's unchanged children
restores them all the same, and the next version reuses them and elaborates only the changed child.
The block is cancelled while it waits for an unchanged child of the version before it, which is
paused.
-/
@[test]
def interruptedWhileRestoring : Test := do
  let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
  let (resume, reached) := (← IO.Promise.new, ← IO.Promise.new)
  let paused (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if stx.getAtomVal == "b" then discard <| waitInTime resume.result?
    counting first (stx := stx)
  try
    let (v0, run0) ← startWith #[blockChild "b0" (atoms ["a", "b", "c"]) paused]
    let (v1, run1) ← startWith (old? := some v0)
      #[blockChild "b1" (atoms ["a", "b", "c1"]) (counting second)]
    -- The second version's block runs its children once it has resolved their snapshot.
    let some inner := v1.children[0]?.bind (·.inner) | failHere "no snapshot of the children"
    discard <| waitInTime inner.task
    let (_, run2) ← startWith (old? := some v1)
      #[blockChild "b2" (atoms ["a", "b", "c2"]) (counting third) (reached.resolve ())]
    discard <| waitInTime reached.result?
    resume.resolve ()
    for run in [run0, run1, run2] do discard <| waitInTime run
    assertBEq 1 (← third.get)
  finally
    resume.resolve ()

/--
A version that is cancelled while it waits to reuse an unchanged top-level block from the version
before it reuses the block once that version has finished it. The next version then reuses the
block's children and elaborates only its changed child. The version before the cancelled one is
paused before the block's children.
-/
@[test]
def interruptedWhileWaitingToReuse : Test := do
  let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  let (old, _) ← runWith #[blockChild "a0" (atoms ["a", "b", "c"]) (counting first)]
  try
    let (v0, run0) ← startWith (old? := some old)
      #[blockChild "b0" (atoms ["a", "b", "c"]) (counting first) (pauseAt started resume)]
    discard <| waitInTime started.result?
    let (v1, run1) ← startWith (old? := some v0)
      #[blockChild "b0" (atoms ["a", "b", "c"]) (counting second)]
    let (_, run2) ← startWith (old? := some v1)
      #[blockChild "b2" (atoms ["a", "b", "c2"]) (counting third) do
        reached.resolve ()
        discard <| waitInTime run1]
    discard <| waitInTime reached.result?
    resume.resolve ()
    for run in [run0, run1, run2] do discard <| waitInTime run
    assertTrue ((← second.get) == 0) "the second version ran children"
    assertBEq 1 (← third.get)
  finally
    resume.resolve ()

/--
A version that is cancelled while it elaborates the changed child of a top-level block stops that
child, and the next version reuses the children before it.
-/
@[test]
def interruptedInChangedChild : Test := do
  let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
  let finished ← IO.mkRef false
  let (old, _) ← runWith #[blockChild "b0" (atoms ["a", "b", "c"]) (counting first)]
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  let pausing (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if stx.getAtomVal == "c1" then
      pauseAt started resume
      Core.checkInterrupted
      finished.set true
    counting second (stx := stx)
  let reaching (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if stx.getAtomVal == "c2" then reached.resolve ()
    counting third (stx := stx)
  try
    let (v1, run1) ← startWith (old? := some old)
      #[blockChild "b1" (atoms ["a", "b", "c1"]) pausing]
    discard <| waitInTime started.result?
    let (_, run2) ← startWith (old? := some v1)
      #[blockChild "b2" (atoms ["a", "b", "c2"]) reaching]
    discard <| waitInTime reached.result?
    resume.resolve ()
    discard <| waitInTime run1
    discard <| waitInTime run2
    assertTrue (!(← finished.get)) "the changed child of the second version wasn't stopped"
    assertBEq 1 (← third.get)
  finally
    resume.resolve ()

/--
An item that runs {name}`work` after it compares its marker with the old item's and before it
elaborates its children, whose runs it counts in {name}`runs`. The work stands for the term of a
description list item.
-/
def itemWithWork (runs : IO.Ref Nat) (work : Syntax → IO Unit) (stx : Syntax) :
    Verso.Doc.Elab.DocElabM Term := do
  withNarrowedReuse (some ·[0]) stx do
    work stx
    Core.checkInterrupted
    discard <| elabChildrenByPriority stx[1].getArgs fun stx _ => counting runs (stx := stx)
  return quote stx[0].getAtomVal

/--
A version whose item is paused before its children doesn't keep the next version from starting the
work that its own item does before its children.
-/
@[test]
def nextVersionStartsWhileOlderPaused : Test := do
  let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
  let (old, run0) ← startBlockChildren #[itemStx "m" ["x"], itemStx "m" ["y", "z"]]
    (itemWithWork first fun _ => pure ())
  discard <| waitInTime run0
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  let pausing (stx : Syntax) : IO Unit := do
    if stx[1].getArgs.any (·.getAtomVal == "z1") then pauseAt started resume
  let reaching (stx : Syntax) : IO Unit := do
    if stx[1].getArgs.any (·.getAtomVal == "z2") then reached.resolve ()
  try
    let (v1, run1) ← startBlockChildren (old? := some old)
      #[itemStx "m" ["x"], itemStx "m" ["y", "z1"]] (itemWithWork second pausing)
    discard <| waitInTime started.result?
    let (_, run2) ← startBlockChildren (old? := some v1)
      #[itemStx "m" ["x"], itemStx "m" ["y", "z2"]] (itemWithWork third reaching)
    assertTrue (← finishesInTime reached.result?)
      "the next version waited for the paused version before its item's work"
    resume.resolve ()
    discard <| waitInTime run1
    discard <| waitInTime run2
  finally
    resume.resolve ()

/--
Starts {name}`runChildren` on {name}`children` in a task of its own, with a new bundle whose old
snapshot has the task {name}`old?`, and with the cancellation token {name}`cancelTk?`. Returns the
bundle's promise and the task.

The task has the priority {name}`prio`. A task with the default priority runs on a thread of the
thread pool, as Lean's command elaboration does.
-/
def startCommand (children : Array CommandChild) (old? : Option (SnapshotTask DynamicSnapshot))
    (cancelTk? : Option IO.CancelToken := none) (prio := Task.Priority.dedicated) :
    IO (IO.Promise DynamicSnapshot × Task (Except IO.Error (Except Exception Command.State))) := do
  let new ← IO.Promise.new
  let old? := old?.map ({ stx := .missing, val := · })
  let run ← IO.asTask (prio := prio) <|
    runCommand { old?, new } (runChildren { old?, new } "parent" children) cancelTk?
  return (new, run)

/--
A task that is queued on the thread pool still runs while more versions of a document than the pool
has threads each wait for the version before them. The first version waits for a snapshot from a
task that is queued after every version has started, so the versions finish only when that task
gets a thread.
-/
@[test]
def waitingVersionsLeaveThreads : Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[blockChild "b0" (atoms ["a"]) (counting runs)]
  let pending ← IO.Promise.new (α := DynamicSnapshot)
  let tokens ← IO.mkRef #[]
  let waiting := 2 * (System.Platform.Internal.getHardwareConcurrency ()).toNat + 2
  try
    let (v1, run1) ← startCommand #[blockChild "b1" (atoms ["a"]) (counting runs)]
      (some { stx? := none, task := pending.resultD default, cancelTk? := none }) (prio := .default)
    let mut prev := v1
    let mut later := #[]
    for i in [0:waiting] do
      let tk ← IO.CancelToken.new
      tokens.modify (·.push tk)
      let (v, run) ← startCommand #[blockChild s!"b{i + 2}" (atoms ["a"]) (counting runs)]
        (some { stx? := none, task := prev.resultD default, cancelTk? := none })
        (cancelTk? := some tk) (prio := .default)
      prev := v
      later := later.push run
    discard <| BaseIO.asTask (pending.resolve (.ofTyped old))
    discard <| waitInTime run1 "the version whose old snapshot a task of the thread pool gives"
    for run in later do discard <| waitInTime run "a version that waits for the one before it"
  finally
    for tk in ← tokens.get do tk.set
    pending.resolve (.ofTyped old)

/--
A child of a block after a changed child doesn't receive the old child's tree of its own children,
since the state before it differs. Its own children are elaborated again. The changed child receives
the old tree and reuses its own child.
-/
@[test]
def noTreeAfterChangedChild : Test := do
  let runs ← IO.mkRef 0
  let withChildren (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    discard <| elabChildrenByPriority #[mkAtom "inner"] fun stx _ => counting runs (stx := stx)
    return quote stx.getAtomVal
  let (old, _) ← runBlockChildrenWith #["a", "b"] withChildren
  runs.set 0
  discard <| runBlockChildrenWith #["x", "b"] withChildren (old? := some old)
  assertBEq 1 (← runs.get)

/--
When a child of a block throws an exception, the children after it don't run, and the snapshots
that the old children at their positions have of their own children are cancelled.
-/
@[test]
def unrunChildrenTreesCancelled : Test := do
  let runs ← IO.mkRef 0
  let withChildren (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
    if stx.getAtomVal == "x" then throw (.error .missing "x failed")
    discard <| elabChildrenByPriority #[mkAtom "inner"] fun stx _ => counting runs (stx := stx)
    return quote stx.getAtomVal
  let (old, _) ← runBlockChildrenWith #["a", "b", "c"] withChildren
  let oldInner (i : Nat) := (old.children[i]?.bind (·.inner)).bind fun t =>
    t.get.toTyped? BlockChildrenSnapshot
  let (some b, some c) := (oldInner 1, oldInner 2)
    | failHere "the old children have no snapshots of their own children"
  discard <| runBlockChildrenWith #["x", "b", "c"] withChildren (old? := some old)
  assertBEq (#[true], #[true]) (← blockChildrenCancelled b, ← blockChildrenCancelled c)

/--
The snapshot of the own children of the old version of an item is cancelled once the next version
of the item, which has a different marker, has reached its own children.
-/
@[test]
def mismatchedTreeCancelled : Test := do
  let runs ← IO.mkRef 0
  let (old, run0) ← startBlockChildren #[itemStx "m" ["x"], itemStx "m" ["y", "z"]] (item runs)
  discard <| waitInTime run0
  let some oldItem :=
    (old.children[1]?.bind (·.inner)).bind (·.get.toTyped? BlockChildrenSnapshot)
    | failHere "the old item has no snapshot of its children"
  let (_, run1) ← startBlockChildren (old? := some old)
    #[itemStx "m" ["x"], itemStx "k" ["y", "z"]] (item runs)
  discard <| waitInTime run1
  assertBEq #[true, true] (← blockChildrenCancelled oldItem)

/--
The old children that a child of a command receives are cancelled when the child doesn't run
children.
-/
@[test]
def commandChildUnusedChildrenCancelled : Test := do
  let runs ← IO.mkRef 0
  let (old, _) ← runWith #[blockChild "b0" (atoms ["a", "b"]) (counting runs)]
  let some oldChildren :=
    (old.children[0]?.bind (·.inner)).bind (·.get.toTyped? BlockChildrenSnapshot)
    | failHere "the block has no snapshot of its children"
  discard <| runWith #[{ stx := mkAtom "b1", desc := "b1", act _ _ := pure () }] (old? := some old)
  assertBEq #[true, true] (← blockChildrenCancelled oldChildren)

/--
A top-level block whose children run with {lit}`withNarrowedReuse` reuses them when error recovery
gives the block as one piece, and again when the next version parses without an error. In each
version, only the edited child runs.
-/
@[test]
def narrowedChildrenAcrossRecovery : Test := do
  let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
  let narrowed (children : List String) (runs : IO.Ref Nat) : CommandChild :=
    let stx := itemStx "m" children
    { stx, desc := "item", act _ bundle? := discard <| liftTermElabM do
        (item runs (stx := stx)).run
          { (default : Verso.Doc.Elab.DocElabContext) with
            snap? := bundle?, candidate? := some `test }
          {} default }
  let pieces (name : String) (piece : CommandChild) : CommandChild :=
    { stx := mkAtom name, desc := name, act _ bundle? := do
        if let some b := bundle? then runChildren b "pieces" #[piece] (wrapOld := true) }
  let (old, _) ← runWith #[narrowed ["a", "b", "c"] first]
  let (v1, _) ← runWith #[pieces "b1" (narrowed ["a", "b", "c1"] second)] (old? := some old)
  discard <| runWith #[narrowed ["a", "b", "c2"] third] (old? := some v1)
  assertBEq (1, 1) (← second.get, ← third.get)

/-! # Versions That Interrupt Each Other -/

/-- A place where a version of a child sequence pauses until the next version has cancelled it. -/
inductive Checkpoint where
  /-- In the changed child, before it elaborates its own children. -/
  | beforeOwnChildren
  /--
  In the changed child, when it decides whether its changed leaf gets a bundle for its own children,
  after it starts on its own children and before it reports their snapshots.
  -/
  | decidingChangedLeafBundle
  /-- In the changed leaf among the changed child's own children. -/
  | inChangedLeaf
  /-- In the leaf after the changed leaf. -/
  | inLeafAfterChangedLeaf
deriving BEq, Repr

/--
The action of a leaf, given its atom. It calls {name}`pause` in the leaf {name}`leaf` and in the leaf
{lit}`c` after it, stops if it is cancelled, and then counts its run in {name}`runs`.
-/
def leafPausingAt (runs : IO.Ref Nat) (pause : Checkpoint → IO Unit) (leaf : String)
    (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
  if stx.getAtomVal == leaf then pause .inChangedLeaf
  if stx.getAtomVal == "c" then pause .inLeafAfterChangedLeaf
  Core.checkInterrupted
  counting runs (stx := stx)

/--
An item of a list, as {name}`item` elaborates it, whose leaves run {name}`leafPausingAt`. The item
that contains {name}`leaf` calls {name}`pause` before it compares its marker, and again when it
decides whether {name}`leaf` gets a bundle for its own children.
-/
def itemPausingAt (runs : IO.Ref Nat) (pause : Checkpoint → IO Unit) (leaf : String)
    (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
  if stx[1].getArgs.any (·.getAtomVal == leaf) then pause .beforeOwnChildren
  Core.checkInterrupted
  withNarrowedReuse (some ·[0]) stx do
    discard <| elabChildrenByPriority stx[1].getArgs (fun stx _ => leafPausingAt runs pause leaf stx)
      (nonIncremental := fun c => do
        if c.getAtomVal == leaf then pause .decidingChangedLeafBundle
        return false)
  return quote stx[0].getAtomVal

/--
A kind of child sequence: a function that starts a version with an old snapshot, the name of its
changed leaf and the action of its checkpoints, and returns the version's snapshot and task.
-/
abbrev StartVersion (σ : Type) :=
  Option σ → String → (Checkpoint → IO Unit) → IO (σ × Task (Except IO.Error (Except Exception Unit)))

/-- A top-level block with the leaves {lit}`a`, the changed leaf and {lit}`c`. -/
def topLevelBlockVersion (runs : IO.Ref Nat) : StartVersion CommandChildrenSnapshot :=
  fun old? leaf pause => do
    let (v, run) ← startWith (old? := old?)
      #[blockChild s!"b{leaf}" (atoms ["a", leaf, "c"]) (leafPausingAt runs pause leaf)
        (pause .beforeOwnChildren)]
    return (v, run.map (·.map (·.map fun _ => ())))

/-- A list of the item {lit}`x` and an item with the leaves {lit}`a`, the changed leaf and {lit}`c`. -/
def listItemVersion (runs : IO.Ref Nat) : StartVersion BlockChildrenSnapshot :=
  fun old? leaf pause => do
    let (v, run) ← startBlockChildren (old? := old?)
      #[itemStx "m" ["x"], itemStx "m" ["a", leaf, "c"]] (itemPausingAt runs pause leaf)
    return (v, run.map (·.map (·.map fun _ => ())))

/--
A top-level block with the leaves {lit}`c`, the changed leaf and {lit}`a` in source order, which are
elaborated by priority in the order {lit}`a`, the changed leaf, {lit}`c`.
-/
def prioritizedBlockVersion (runs : IO.Ref Nat) : StartVersion CommandChildrenSnapshot :=
  fun old? leaf pause => do
    let priority (stx : Syntax) : Verso.Doc.Elab.CallbackM Nat :=
      return if stx.getAtomVal == "a" then 2 else if stx.getAtomVal == "c" then 0 else 1
    let (v, run) ← startWith (old? := old?)
      #[blockChild s!"b{leaf}" (atoms ["c", leaf, "a"]) (leafPausingAt runs pause leaf)
        (pause .beforeOwnChildren) (priority := priority)]
    return (v, run.map (·.map (·.map fun _ => ())))

/-- A top-level block whose children are the list of {name}`listItemVersion`. -/
def nestedListItemVersion (runs : IO.Ref Nat) : StartVersion CommandChildrenSnapshot :=
  fun old? leaf pause => do
    let (v, run) ← startWith (old? := old?)
      #[blockChild s!"b{leaf}" #[itemStx "m" ["x"], itemStx "m" ["a", leaf, "c"]]
        (itemPausingAt runs pause leaf)]
    return (v, run.map (·.map (·.map fun _ => ())))

/--
Runs a version with the changed leaf {lit}`z`, and then {name}`versions` versions with the changed
leaves {lit}`z0`, {lit}`z1` and so on, each with the snapshot of the version before it. Returns the
snapshots of all versions once each version has returned, and sets {name}`runs` to zero after the
first.

Each version but the last pauses at {name}`checkpoint` until the next version reaches that
checkpoint. The next version has cancelled it by then.
-/
def runVersionsThatEachInterruptTheOneBefore (start : StartVersion σ) (runs : IO.Ref Nat)
    (checkpoint : Checkpoint) (versions : Nat) : IO (Array σ) := do
  let (first, run) ← start none "z" fun _ => pure ()
  discard <| waitInTime run "the first version"
  runs.set 0
  let resumes ← IO.mkRef #[]
  try
    let mut snapshots := #[first]
    let mut tasks := #[]
    for i in [0:versions] do
      let (reached, resume) := (← IO.Promise.new, ← IO.Promise.new)
      resumes.modify (·.push resume)
      let last := i + 1 == versions
      let (v, run) ← start snapshots.back? s!"z{i}" fun c => do
        unless c == checkpoint do return
        reached.resolve ()
        unless last do discard <| waitInTime resume.result?
      discard <| waitInTime reached.result? s!"the checkpoint of version {i}"
      if i > 0 then
        if let some r := (← resumes.get)[i - 1]? then r.resolve ()
      snapshots := snapshots.push v
      tasks := tasks.push run
    for run in tasks, i in [0:tasks.size] do discard <| waitInTime run s!"version {i}"
    return snapshots
  finally
    for r in ← resumes.get do r.resolve ()

/--
Versions that are each interrupted before the changed child elaborates its own children leave the
old children to the next version. The last version elaborates only the changed leaf and the leaf
after it, in a top-level block, in one whose children are elaborated by priority, in a list and in
a list in a top-level block.
-/
@[test]
def interruptedVersionsLeaveOldChildrenToTheNext : Test := do
  let runs ← IO.mkRef 0
  for versions in [1, 2, 10] do
    result s!"top-level block, {versions} versions" do
      discard <| runVersionsThatEachInterruptTheOneBefore (topLevelBlockVersion runs) runs
        .beforeOwnChildren versions
      assertBEq 2 (← runs.get)
    result s!"children by priority, {versions} versions" do
      discard <| runVersionsThatEachInterruptTheOneBefore (prioritizedBlockVersion runs) runs
        .beforeOwnChildren versions
      assertBEq 2 (← runs.get)
    result s!"list, {versions} versions" do
      discard <| runVersionsThatEachInterruptTheOneBefore (listItemVersion runs) runs
        .beforeOwnChildren versions
      assertBEq 2 (← runs.get)
    result s!"list in a top-level block, {versions} versions" do
      discard <| runVersionsThatEachInterruptTheOneBefore (nestedListItemVersion runs) runs
        .beforeOwnChildren versions
      assertBEq 2 (← runs.get)

/--
An item whose version before it was interrupted before the item's own children reuses the old
children only when its marker is that of the item that elaborated them. The cases give the markers
of the interrupted version and of the next, after the marker {lit}`m`.
-/
@[test]
def interruptedVersionLeavesChildrenForTheirMarkerOnly : Test := do
  let runs ← IO.mkRef 0
  for (interrupted, next, leafRuns) in [("m", "m", 2), ("k", "m", 2), ("k", "k", 3)] do
    result s!"markers m, {interrupted}, {next}" do
      let (old, run0) ← startBlockChildren #[itemStx "m" ["x"], itemStx "m" ["a", "z", "c"]]
        (itemPausingAt runs (fun _ => pure ()) "z")
      discard <| waitInTime run0
      runs.set 0
      let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
      try
        let (v1, run1) ← startBlockChildren (old? := some old)
          #[itemStx "m" ["x"], itemStx interrupted ["a", "z0", "c"]]
          (itemPausingAt runs (fun c => if c == .beforeOwnChildren then pauseAt started resume
            else pure ()) "z0")
        discard <| waitInTime started.result?
        let (_, run2) ← startBlockChildren (old? := some v1)
          #[itemStx "m" ["x"], itemStx next ["a", "z1", "c"]]
          (itemPausingAt runs (fun c => if c == .beforeOwnChildren then reached.resolve ()
            else pure ()) "z1")
        discard <| waitInTime reached.result?
        resume.resolve ()
        for run in [run1, run2] do discard <| waitInTime run
        assertBEq leafRuns (← runs.get)
      finally
        resume.resolve ()

/--
A version whose changed item is cancelled returns while the oldest version is paused in a leaf that
every version has, wherever in the item the cancellation lands. The next version receives the old
leaves and elaborates only its changed leaf and the leaf after it.
-/
@[test]
def cancelledItemReturnsWhileOldLeafPaused : Test := do
  for checkpoint in [Checkpoint.beforeOwnChildren, .decidingChangedLeafBundle] do
    result s!"{repr checkpoint}" do
      let (first, second, third) := (← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0)
      let (paused, release) := (← IO.Promise.new, ← IO.Promise.new)
      let (started, resume) := (← IO.Promise.new, ← IO.Promise.new)
      try
        let (v0, run0) ← startBlockChildren #[itemStx "m" ["x"], itemStx "m" ["a", "z", "c"]]
          (itemPausingAt first (fun c => if c == .inChangedLeaf then pauseAt paused release
            else pure ()) "a")
        discard <| waitInTime paused.result?
        let (v1, run1) ← startBlockChildren (old? := some v0)
          #[itemStx "m" ["x"], itemStx "m" ["a", "z1", "c"]]
          (itemPausingAt second (fun c => if c == checkpoint then pauseAt started resume
            else pure ()) "z1")
        discard <| waitInTime started.result?
        let (_, run2) ← startBlockChildren (old? := some v1)
          #[itemStx "m" ["x"], itemStx "m" ["a", "z2", "c"]]
          (itemPausingAt third (fun _ => pure ()) "z2")
        let some inner := v1.children[1]?.bind (·.inner) | failHere "the item has no own children"
        let passedOn ← waitInTime inner.task "the cancelled item's own children"
        assertTrue (passedOn.toTyped? UnelaboratedChildren).isSome
          "the cancelled item's own children weren't passed on to the next version"
        resume.resolve ()
        assertTrue (← finishesInTime run1) "the cancelled version waited for the paused version"
        release.resolve ()
        for run in [run0, run1, run2] do discard <| waitInTime run
        assertBEq 2 (← third.get)
      finally
        resume.resolve ()
        release.resolve ()

/--
Waits for every snapshot task in the snapshot tree of {name}`s`. Throws an error when they haven't
finished within a minute.
-/
def everySnapshotTaskFinishesWithinAMinute [ToSnapshotTree σ] (s : σ) : IO Unit := do
  discard <| waitInTime (← (toSnapshotTree s).waitAll) "the snapshot tasks of a version"

/--
Every version of a child sequence finishes every snapshot task when the next version cancels it at
any checkpoint. This holds for a top-level block, one whose children are elaborated by priority, a
list and a list in a top-level block.
-/
@[test]
def interruptedVersionsFinishEverySnapshotTask : Test := do
  let runs ← IO.mkRef 0
  for checkpoint in [Checkpoint.beforeOwnChildren, .inChangedLeaf, .inLeafAfterChangedLeaf] do
    result s!"top-level block, {repr checkpoint}" do
      let vs ← runVersionsThatEachInterruptTheOneBefore (topLevelBlockVersion runs) runs checkpoint 3
      for v in vs do everySnapshotTaskFinishesWithinAMinute v
    result s!"children by priority, {repr checkpoint}" do
      let vs ← runVersionsThatEachInterruptTheOneBefore (prioritizedBlockVersion runs) runs
        checkpoint 3
      for v in vs do everySnapshotTaskFinishesWithinAMinute v
    result s!"list, {repr checkpoint}" do
      let vs ← runVersionsThatEachInterruptTheOneBefore (listItemVersion runs) runs checkpoint 3
      for v in vs do everySnapshotTaskFinishesWithinAMinute v
    result s!"list in a top-level block, {repr checkpoint}" do
      let vs ← runVersionsThatEachInterruptTheOneBefore (nestedListItemVersion runs) runs
        checkpoint 3
      for v in vs do everySnapshotTaskFinishesWithinAMinute v

/--
A block of 64 children whose cancellation token is set before {name}`elabChildrenByPriority` starts
or by the priority callback of a child throws an interrupt before any child runs. The priority
callback doesn't run on any child after the token is set.
-/
@[test]
def cancelledBeforeOrDuringPrioritiesRunsNoChild : Test := do
  let names := (List.range 64).map (s!"c{·}")
  -- The number of priority callbacks that run before the token is set.
  for callbacksBeforeCancel in [0, 1, 40] do
    let tk ← IO.CancelToken.new
    if callbacksBeforeCancel == 0 then tk.set
    let runs ← IO.mkRef 0
    let callbacks ← IO.mkRef 0
    let countCallbacksAndSetToken (_ : Syntax) : Verso.Doc.Elab.CallbackM Nat :=
      ⟨do callbacks.modify (· + 1)
          if (← callbacks.get) == callbacksBeforeCancel then tk.set
          return 0⟩
    let result ← runDoc { old? := none, new := ← IO.Promise.new } (cancelTk? := some tk) <|
      elabChildrenByPriority (atoms names) (fun stx _ => counting runs (stx := stx))
        (priority := countCallbacksAndSetToken)
    assertTrue (match result with | .error ex => ex.isInterrupt | .ok _ => false) "an interrupt"
    assertBEq (callbacksBeforeCancel, 0) (← callbacks.get, ← runs.get)

/--
The environment and the message log after {name}`elabChildrenByPriority` don't contain what the
priority callback added to them.
-/
@[test]
def prioritiesLeaveEnvironmentAndMessagesUnchanged : Test := do
  let runs ← IO.mkRef 0
  let addAxiomAndLogMessage (stx : Syntax) : Verso.Doc.Elab.CallbackM Nat := ⟨do
    let name := `addedByPriority ++ stx.getAtomVal.toName
    addDecl (.axiomDecl { name, levelParams := [], type := mkSort .zero, isUnsafe := false })
    logInfo "logged by the priority callback"
    return 0⟩
  let result ← runDoc { old? := none, new := ← IO.Promise.new } do
    discard <| elabChildrenByPriority (atoms ["a", "b"]) (fun stx _ => counting runs (stx := stx))
      (priority := addAxiomAndLogMessage)
    let messages ← (← Core.getMessageLog).toList.mapM (·.toString)
    return ((← getEnv).contains `addedByPriority.a, messages.any (·.contains "priority callback"))
  let .ok (defined, logged) := result | failHere "the children threw an exception"
  assertBEq (false, false) (defined, logged)
  assertBEq 2 (← runs.get)

/-- An empty state of a directive with extraction. -/
structure EmptyExtractionState where
deriving TypeName

/--
A directive with extraction whose cancellation token is set while the selector runs throws an
interrupt before any piece or step runs.
-/
@[test]
def cancelledDuringSelectionRunsNoPieceOrStep : Test := do
  let tk ← IO.CancelToken.new
  let runs ← IO.mkRef 0
  let setTokenAndSelect (_ : ContentView) : Verso.Doc.Elab.CallbackM (Option Nat) :=
    ⟨do tk.set; return some 0⟩
  let para : Lean.Doc.VersoBlock := ⟨.node .none ``Lean.Doc.Parser.Block.para #[mkNullNode #[]]⟩
  let countRun : Verso.Doc.Elab.DocElabM Term := do
    runs.modify (· + 1)
    ``(Verso.Doc.Block.empty)
  let children : ChildrenThen :=
    extractThen #[para] setTokenAndSelect ({} : EmptyExtractionState) (fun _ _ => countRun)
      (fun _ blocks => return elabChildrenThen blocks fun xs => ``(Verso.Doc.Block.concat $xs))
      (steps := #[{ run := countRun }])
  let .extraction e := children | failHere "no extraction"
  let result ← runDoc { old? := none, new := ← IO.Promise.new } (cancelTk? := some tk) <|
    runExtraction e para fun _ => countRun
  assertTrue (match result with | .error ex => ex.isInterrupt | .ok _ => false) "an interrupt"
  assertBEq 0 (← runs.get)

/--
When a code block's {lit}`start` throws an exception or an interrupt, the code block's old snapshot
is cancelled.
-/
@[test]
def codeBlockStartThrowsCancelsOld : Test := do
  let starts : List (String × Verso.Doc.Elab.DocElabM SnapshotLeaf) :=
    [("an exception", throwError "start failed"), ("an interrupt", throwInterruptException)]
  for (name, start) in starts do
    let tk ← IO.CancelToken.new
    let leaf : DynamicSnapshot := .ofTyped ({ diagnostics := .empty } : SnapshotLeaf)
    let old : CodeBlockSnapshot := {
      diagnostics := .empty, stx := .missing, candidate? := some `test
      data := { stx? := none, cancelTk? := some tk, task := .pure leaf } }
    let snap : SnapshotBundle DynamicSnapshot := {
      old? := some { stx := .missing, val := .finished none (.ofTyped old) }
      new := ← IO.Promise.new }
    let result ← runDoc snap do
      withCodeBlockSnapshot fun (_ : Option SnapshotLeaf) => start
    assertTrue (result matches .error _) s!"start didn't throw {name}"
    assertTrue (← tk.isSet) s!"the old snapshot wasn't cancelled after {name}"

/-- The data of a code block in the tests, which is the name of the leaf that started it. -/
structure CodeBlockDataWithLeafName extends Snapshot where
  leaf : String
deriving TypeName

instance : ToSnapshotTree CodeBlockDataWithLeafName where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, #[]⟩

/--
A top-level block with the leaves {lit}`a`, the changed leaf and {lit}`c`, in which the changed leaf
is a code block. The code block pauses before its snapshot and in its {lit}`start`, which adds the
name of the leaf of the old data that it receives to {name}`received`. The pause in {lit}`start`
ends once the version is cancelled, as the work of a code block's {lit}`start` does.
-/
def codeBlockVersion (received : IO.Ref (Array (Option String))) :
    StartVersion CommandChildrenSnapshot :=
  fun old? leaf pause => do
    let act (stx : Syntax) : Verso.Doc.Elab.DocElabM Term := do
      if stx.getAtomVal == leaf then
        pause .beforeOwnChildren
        Core.checkInterrupted
        discard <| withCodeBlockSnapshot fun (old? : Option CodeBlockDataWithLeafName) => do
          received.modify (·.push (old?.map (·.leaf)))
          discard <| Verso.Doc.Elab.waitUnlessCancelled
            (← IO.asTask (prio := .dedicated) (pause .inChangedLeaf))
          return { diagnostics := .empty, leaf }
      return quote stx.getAtomVal
    let (v, run) ← startWith (old? := old?) #[blockChild s!"b{leaf}" (atoms ["a", leaf, "c"]) act]
    return (v, run.map (·.map (·.map fun _ => ())))

/--
Versions of a code block that are each interrupted before the code block's snapshot leave the old
data to the next version, whose {lit}`start` receives the data of the first version. Every snapshot
task of every version finishes, also when the versions are interrupted in {lit}`start`.
-/
@[test]
def interruptedCodeBlockVersionsLeaveOldDataToTheNext : Test := do
  let runs ← IO.mkRef 0
  for versions in [1, 2, 10] do
    result s!"{versions} versions" do
      let received ← IO.mkRef #[]
      discard <| runVersionsThatEachInterruptTheOneBefore (codeBlockVersion received) runs
        .beforeOwnChildren versions
      assertBEq #[none, some "z"] (← received.get)
  result "interrupted in start" do
    let received ← IO.mkRef #[]
    let vs ← runVersionsThatEachInterruptTheOneBefore (codeBlockVersion received) runs
      .inChangedLeaf 3
    for v in vs do everySnapshotTaskFinishesWithinAMinute v


/--
A kind of version whose item has a marker and the leaves {lit}`y` and a changed leaf: a function that
starts a version with an old snapshot, the item's marker, its changed leaf and the work that the item
does between its marker and its own children. It returns the version's snapshot and a task with the
version's value as text.
-/
abbrev StartMarkedVersion (σ : Type) :=
  Option σ → String → String → (Syntax → IO Unit) →
    IO (σ × Task (Except IO.Error (Except Exception String)))

/--
A list of the item {lit}`x` and an item elaborated by {name}`itemWithWork`, with the given marker and
leaves.
-/
def markedListVersion (runs : IO.Ref Nat) : StartMarkedVersion BlockChildrenSnapshot :=
  fun old? marker leaf work => do
    let (v, run) ← startBlockChildren (old? := old?)
      #[itemStx "m" ["x"], itemStx marker ["y", leaf]] (itemWithWork runs work)
    return (v, run.map (·.map (·.map fun ts => toString (ts.map (·.raw)))))

/--
A top-level block that is an item elaborated by {name}`itemWithWork`, with the given marker and
leaves. It logs the item's term.
-/
def markedTopLevelVersion (runs : IO.Ref Nat) : StartMarkedVersion CommandChildrenSnapshot :=
  fun old? marker leaf work => do
    let stx := itemStx marker ["y", leaf]
    let (v, run) ← startWith (old? := old?)
      #[{ stx, desc := "item", act _ bundle? := discard <| liftTermElabM do
          let t ← (itemWithWork runs work stx).run
            { (default : Verso.Doc.Elab.DocElabContext) with
              snap? := bundle?, candidate? := some `test }
            {} default
          logInfo m!"item {t.1}" }]
    return (v, run.map (·.map (·.map fun _ => "")))

/-- The texts of the messages in the snapshot tree {name}`t`, whose tasks have all finished. -/
def treeMessages (t : SnapshotTree) : IO (Array String) :=
  t.getAll.flatMap (·.diagnostics.msgLog.toArray) |>.mapM (·.data.toString)

/--
Versions finish while an older version is paused between its item's marker and the item's own
children, and ignores its cancellation. The last version has the value and messages of a fresh
elaboration of its text. This holds for an item in a list and for an item that is a top-level block,
whether the versions alternate the item's marker or keep it.
-/
@[test]
def versionsFinishWhileOlderPausedBeforeOwnChildren : Test := do
  let runs ← IO.mkRef 0
  let check {σ} [ToSnapshotTree σ] (start : StartMarkedVersion σ) (marker : Nat → String) :
      TestM Unit := do
    let (old, run0) ← start none "m" "z" fun _ => pure ()
    discard <| waitInTime run0
    let (started, resume) := (← IO.Promise.new, ← IO.Promise.new)
    let pausing (stx : Syntax) : IO Unit := do
      if stx[1].getArgs.any (·.getAtomVal == "z0") then pauseAt started resume
    try
      let (paused, pausedRun) ← start (some old) (marker 0) "z0" pausing
      discard <| waitInTime started.result?
      let mut last := paused
      let mut tasks := #[]
      for i in [1:8] do
        let (v, run) ← start (some last) (marker i) s!"z{i}" fun _ => pure ()
        last := v
        tasks := tasks.push run
      for run in tasks, i in [1:8] do
        assertTrue (← finishesInTime run) s!"version {i} didn't finish while version 0 is paused"
      let (fresh, freshRun) ← start none (marker 7) "z7" fun _ => pure ()
      everySnapshotTaskFinishesWithinAMinute last
      everySnapshotTaskFinishesWithinAMinute fresh
      let value (r : Except IO.Error (Except Exception String)) := match r with
        | .ok (.ok v) => v
        | _ => "an exception"
      let some lastRun := tasks.back? | failHere "no versions ran"
      assertBEq (value (← waitInTime freshRun)) (value lastRun.get)
      assertBEq (← treeMessages (toSnapshotTree fresh)) (← treeMessages (toSnapshotTree last))
      resume.resolve ()
      discard <| waitInTime pausedRun
    finally
      resume.resolve ()
  let alternating (i : Nat) := if i % 2 == 0 then "k" else "m"
  result "list, alternating markers" (check (markedListVersion runs) alternating)
  result "list, kept marker" (check (markedListVersion runs) fun _ => "k")
  result "top-level block, alternating markers" (check (markedTopLevelVersion runs) alternating)
  result "top-level block, kept marker" (check (markedTopLevelVersion runs) fun _ => "k")
