/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Elab.Command

set_option doc.verso true

/-!
Incremental elaboration of a command whose work is a sequence of children, such as a top-level block
and then the child that finishes the document. That child closes the document's parts, checks its
links and footnotes, and defines the document's constant. The command resolves its snapshot
bundle with a snapshot that lists a snapshot task for each child, so that the language server
reports each child as soon as it is done. The task that the parent snapshot lists for a child is
the result of a promise for the child's snapshot. In a later elaboration of the command, the
children before the first changed child are reused, as {lit}`runChildren` describes.
-/

namespace Verso.Doc.Elab.Incremental

open Lean Elab Command Language

/--
The snapshot of one child of a command, with the command state and info trees from which a later
elaboration of the command reuses the child.

When the snapshot is turned into a snapshot tree, the info trees of the snapshot tasks that the child
logged get the trailing whitespace {name}`CommandChildSnapshot.trailing`.
-/
public structure CommandChildSnapshot extends Snapshot where
  /-- The child's syntax without trailing whitespace. -/
  stx : Syntax
  /--
  The trailing whitespace of the child's syntax in the version of the document that it was
  elaborated in.
  -/
  trailing : Substring.Raw := "".toRawSubstring
  /--
  The line and column of the child's start in the version of the document that it was elaborated in,
  or {name}`none` when its syntax has no position.
  -/
  startPos? : Option Position := none
  /--
  The child's info tree with the trailing whitespace {name}`CommandChildSnapshot.trailing`, and with
  its holes filled by the info trees of the child's asynchronous elaboration tasks, when
  {name}`CommandChildSnapshot.reportsInfo` is true.

  The trees in the filled holes don't have the trailing whitespace. The task finishes when the
  child's asynchronous elaboration tasks do.
  -/
  info : SnapshotTask SnapshotLeaf
  /--
  Whether {name}`CommandChildSnapshot.info` has the child's info tree. When it is false, the child's
  info tree reaches the language server only as part of the command's info tree.
  -/
  reportsInfo : Bool := true
  /--
  The child's info tree without trailing whitespace. {name}`CommandChildSnapshot.lazyAssignment` has
  the info trees that fill the holes of this tree.
  -/
  tree : InfoTree
  /--
  The info trees of the child's asynchronous elaboration tasks, keyed by the holes that they fill.
  -/
  lazyAssignment : PersistentHashMap MVarId (Task InfoTree)
  /--
  The command state after the child, without its messages, info trees, traces and snapshot tasks. It
  is {name}`none` when the child was interrupted.
  -/
  state? : Option Command.State
  /-- The snapshot tasks that the child logged. -/
  moreSnaps : Array (SnapshotTask SnapshotTree)

public instance : Inhabited CommandChildSnapshot where
  default := {
    toSnapshot := default, stx := .missing, info := .finished none default, tree := default,
    lazyAssignment := {}, state? := none, moreSnaps := #[] }

public instance : ToSnapshotTree CommandChildSnapshot where
  toSnapshotTreeM s := do
    let info ← s.info.transform
    withReader (·.compose { addTrailing := s.trailing }) do
      return ⟨← s.toSnapshot.transform, #[info] ++ (← s.moreSnaps.mapM (·.transform))⟩

/-- The snapshot of a command whose children are elaborated by {lit}`runChildren`. -/
public structure CommandChildrenSnapshot extends Snapshot where
  /-- The snapshots of the children, in order. -/
  children : Array (SnapshotTask CommandChildSnapshot)
deriving TypeName

public instance : ToSnapshotTree CommandChildrenSnapshot where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, ← s.children.mapM (·.transform)⟩

/--
The value of the custom info node that groups a child's info trees, in the child's snapshot and in
the command's info tree.
-/
structure ChildInfoGroup where
deriving TypeName

/-- A child of a command whose children are elaborated by {lit}`runChildren`. -/
public structure CommandChild where
  /-- The child's syntax, with its trailing whitespace. -/
  stx : Syntax
  /--
  Whether the child may be reused. When it is false, the child and every child after it are
  elaborated on every elaboration of the command.
  -/
  reusable : Bool := true
  /-- The description of the child's snapshot in {option}`trace.Elab.snapshotTree`. -/
  desc : String
  /-- Elaborates the child, given its syntax without trailing whitespace. -/
  act : Syntax → CommandElabM Unit
  /--
  Whether the child's snapshot reports the child's info tree as soon as the child finishes. When it
  is false, the child's info tree reaches the language server only as part of the command's.
  -/
  reportsInfo : Bool := true

def takeMessages : CommandElabM MessageLog :=
  modifyGet fun s => (s.messages, { s with messages := {} })

def takeSnapshotTasks : CommandElabM (Array (SnapshotTask SnapshotTree)) :=
  modifyGet fun s => (s.snapshotTasks, { s with snapshotTasks := #[] })

/--
Runs {name}`act` and returns its exception, if any, including an interrupt, which {lit}`try` and
{lit}`catch` in {name}`CommandElabM` rethrow.
-/
def catchAll (act : CommandElabM Unit) : CommandElabM (Option Exception) := fun ctx state => do
  match ← (act ctx state).toBaseIO with
  | .ok () => pure none
  | .error ex => pure (some ex)

/--
Runs the child {name}`c` on {name}`key`, its syntax without trailing whitespace, and returns the
interrupt that stopped it, if any. Other exceptions are logged. What the child prints to standard
output, and to standard error with {option}`stderrAsMessages`, becomes one message at the start of
{name}`key`, and its traces become messages too.
-/
def runChildAct (c : CommandChild) (key : Syntax) (cancelTk : IO.CancelToken) :
    CommandElabM (Option Exception) := do
  -- A Lean command nested in the child can't use the command's bundle.
  withReader (fun ctx => { ctx with
      snap? := none, ref := key, cancelTk? := some cancelTk
      suppressElabErrors := ctx.suppressElabErrors && key.hasMissing }) do
    let (output, result?) ←
      IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get (← getOptions)) do
        catchAll (c.act key)
    let interrupt? ← match result? with
      | none => pure none
      | some ex =>
        if ex.isInterrupt then pure (some ex)
        else
          logException ex
          pure none
    unless output.isEmpty do
      let ctx ← read
      modify fun s => { s with messages := s.messages.add {
        fileName := ctx.fileName, severity := .information, data := output
        pos := ctx.fileMap.toPosition (key.getPos?.getD ctx.cmdPos) } }
    addTraceAsMessages
    return interrupt?

/--
Groups the info trees of a child's elaboration under a custom info node, inside a context node that
has the command context after the child.

The holes that the command's {name}`InfoState.assignment` assigns are filled in. The holes of the
child's asynchronous elaboration tasks stay holes.
-/
def childInfoTree (trees : PersistentArray InfoTree) : CommandElabM InfoTree := do
  let s ← get
  let scope := s.scopes.head!
  let ctx := PartialContextInfo.commandCtx {
    env := s.env, cmdEnv? := some s.env, fileMap := (← read).fileMap, mctx := {},
    currNamespace := scope.currNamespace, openDecls := scope.openDecls, options := scope.opts,
    ngen := s.ngen }
  let assignment := s.infoState.assignment
  let trees := if assignment.isEmpty then trees else trees.map (·.substitute assignment)
  return .context ctx <|
    .node (.ofCustomInfo { stx := .missing, value := Dynamic.mk ChildInfoGroup.mk }) trees

/--
The task of {name}`CommandChildSnapshot.info` for the child {name}`key` with the info tree
{name}`tree`, the trailing whitespace {name}`trailing` and the holes {name}`lazyAssignment`. Its
leaf has the tree only when {name}`reportsInfo` is true.
-/
def childInfoTask (key : Syntax) (tree : InfoTree) (trailing : Substring.Raw)
    (lazyAssignment : PersistentHashMap MVarId (Task InfoTree)) (reportsInfo : Bool) :
    SnapshotTask SnapshotLeaf :=
  let task : Task SnapshotLeaf := if !reportsInfo then .pure { diagnostics := .empty } else
    let reported := tree.addTrailing trailing
    -- Most children don't have asynchronous elaboration tasks, so their tree is used as it is.
    let info := if lazyAssignment.isEmpty then .pure reported
      else Task.mapList (tasks := lazyAssignment.toList.map (·.2)) fun _ =>
        reported.substitute (lazyAssignment.map (·.get))
    info.map (sync := true) fun t => { diagnostics := .empty, infoTree? := some t }
  { stx? := key, reportingRange := .skip, task, cancelTk? := none }

/--
Elaborates the child {name}`c`, or restores it from its old snapshot {name}`reused?`, and resolves
{name}`promise` with the child's snapshot.

The child's messages and logged snapshot tasks are moved to its snapshot. The command's info trees
get the child's info tree with its current trailing whitespace, and the command's
{name}`InfoState.lazyAssignment` gets the info trees of the child's asynchronous elaboration tasks.
The child's snapshot reports that tree too when {name}`CommandChild.reportsInfo` is true.
-/
def runChild (c : CommandChild) (promise : IO.Promise CommandChildSnapshot)
    (cancelTk : IO.CancelToken) (reused? : Option CommandChildSnapshot) : CommandElabM Unit := do
  let reportsInfo := c.reportsInfo
  let key := c.stx.unsetTrailing
  let trailing := c.stx.getTrailing?.getD "".toRawSubstring
  let messages ← takeMessages
  let tasks ← takeSnapshotTasks
  let trees ← getResetInfoTrees
  let (tree, interrupt?) ← match reused? with
    | some old =>
      -- The saved state replaces the current one, except for the fields that the command
      -- accumulates across its children: messages, info trees, traces, snapshot tasks, the linters'
      -- state and the code quality entry tasks.
      if let some saved := old.state? then
        modify fun s => { saved with
          messages := s.messages, infoState := s.infoState, traceState := s.traceState,
          snapshotTasks := s.snapshotTasks, prevLinterStates := s.prevLinterStates,
          codeQualityEntryTasks := s.codeQualityEntryTasks }
      -- The info trees of the child's asynchronous elaboration tasks don't get the child's trailing
      -- whitespace.
      modifyInfoState fun s => { s with
        lazyAssignment := old.lazyAssignment.foldl (init := s.lazyAssignment) fun acc k v =>
          acc.insert k v }
      promise.resolve <| if old.reportsInfo == reportsInfo then old else
        { old with
          reportsInfo
          info := childInfoTask key old.tree old.trailing old.lazyAssignment reportsInfo }
      pure (old.tree.addTrailing trailing, none)
    | none =>
      -- The child runs with an empty map of asynchronous info trees, so that the map after it has
      -- exactly the child's entries. The command's entries are restored with the child's added.
      let commandLazy := (← getInfoState).lazyAssignment
      modifyInfoState fun s => { s with lazyAssignment := {} }
      let (interrupt?, lazyAssignment) ←
        try
          let interrupt? ← runChildAct c key cancelTk
          pure (interrupt?, (← getInfoState).lazyAssignment)
        finally
          modifyInfoState fun s => { s with
            lazyAssignment := s.lazyAssignment.foldl (init := commandLazy) fun acc k v =>
              acc.insert k v }
      let interrupted := interrupt?.isSome || (← cancelTk.isSet)
      let childMessages ← takeMessages
      let childTasks ← takeSnapshotTasks
      let childTrees ← getResetInfoTrees
      let tree ← childInfoTree childTrees
      let s ← get
      let state? := if interrupted then none else some { s with traceState := {}, infoState := {} }
      promise.resolve {
        desc := c.desc
        diagnostics := ← Snapshot.Diagnostics.ofMessageLog childMessages
        stx := key, trailing, startPos? := key.getPos?.map (← getFileMap).toPosition, tree
        lazyAssignment, state?, reportsInfo, moreSnaps := childTasks
        info := childInfoTask key tree trailing lazyAssignment reportsInfo
      }
      pure (tree.addTrailing trailing, interrupt?)
  modify fun s => { s with messages, snapshotTasks := tasks }
  modifyInfoState fun s => { s with trees := trees.push tree }
  -- The child's snapshot is resolved, so an interrupt can be rethrown.
  if let some ex := interrupt? then throw ex

/--
Waits for the snapshot task {name}`old` of an old child that may be reused, unless
{name}`cancelTk`, the new child's cancellation token, is set first. In that case, no command will
use the old child, so it is cancelled, and the result is {name}`none`.
-/
def waitForOldChild (old : SnapshotTask CommandChildSnapshot) (cancelTk : IO.CancelToken) :
    BaseIO (Option CommandChildSnapshot) := do
  let cancelled ← IO.Promise.new (α := Unit)
  cancelTk.onSet (cancelled.resolve ())
  discard <| IO.waitAny
    [old.task.map (sync := true) fun _ => (), cancelled.result?.map (sync := true) fun _ => ()]
  if ← IO.hasFinished old.task then return some old.get
  old.cancelRec
  return none

/--
Runs {name}`children` in order and reports each through a snapshot of its own, in a
{name}`CommandChildrenSnapshot` with which {name}`snap` is resolved at once.

A child is reused from the old command's child at its position when every child before it was
reused, {name}`CommandChild.reusable` is true, the old child wasn't interrupted, and both have the
same syntax without trailing whitespace, source positions included, and start on the same line and
column. An exception in a child is
logged among its messages and the next child runs, while an interrupt stops the sequence and is
rethrown once every child's snapshot task is finished.
-/
public def runChildren (snap : SnapshotBundle DynamicSnapshot) (desc : String)
    (children : Array CommandChild) : CommandElabM Unit := do
  let opts ← getOptions
  let oldParent? := snap.old?.bind (·.val.get.toTyped? CommandChildrenSnapshot)
  if let some old := snap.old? then
    if oldParent?.isNone then
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old command has no child snapshots at {old.stx}"
      old.val.cancelRec
  let promises ← children.mapM fun _ => IO.Promise.new (α := CommandChildSnapshot)
  -- Each child has a cancellation token of its own, so that cancelling an old child that isn't
  -- reused leaves the tasks of a reused child before it running. The language server cancels the
  -- command through its snapshot tree, which reaches every child's token once the parent snapshot
  -- is resolved. An old child that a new child waits for is cancelled by the wait when the new
  -- child's token is set.
  let cancelTks ← children.mapM fun _ => IO.CancelToken.new
  try
    snap.new.resolve <| .ofTyped ({
      desc, diagnostics := .empty
      children := (children.zip promises).zipWith (fun (c, promise) cancelTk =>
        { stx? := some c.stx.unsetTrailing, task := promise.resultD default,
          cancelTk? := cancelTk })
        cancelTks
    } : CommandChildrenSnapshot)
    let fileMap ← getFileMap
    let mut reusing := true
    for c in children, promise in promises, cancelTk in cancelTks, i in 0...children.size do
      let old? := oldParent?.bind (·.children[i]?)
      let mut reused? := none
      if let some old := old? then
        if reusing && c.reusable then
          if old.stx?.any (·.eqWithInfoAndTraceReuse opts c.stx.unsetTrailing) then
            -- A cancellation during the wait stops the sequence as an interrupt does.
            let some oldSnap ← waitForOldChild old cancelTk
              | throwInterruptException
            -- An edit of the same length can add or remove a line before the child, and the old
            -- child's messages would then be on the old lines.
            let startPos? := c.stx.getPos?.map fileMap.toPosition
            if oldSnap.state?.isNone then
              if opts.getBool `trace.Elab.reuse then
                IO.eprintln s!"reuse stopped: the old child was interrupted at {oldSnap.stx}"
            else if oldSnap.startPos? != startPos? then
              if opts.getBool `trace.Elab.reuse then
                IO.eprintln s!"reuse stopped: the child moved from line \
                  {oldSnap.startPos?.map (·.line)} to line {startPos?.map (·.line)} at {oldSnap.stx}"
            else
              reused? := some oldSnap
        -- An old child that isn't reused is cancelled, so that the work for its text stops.
        if reused?.isNone then old.cancelRec
      reusing := reusing && reused?.isSome
      runChild c promise cancelTk reused?
    -- Old children without a new child at their position are cancelled. The child that finishes the
    -- document is such a child when the old command was `addLastBlockCmd`, the Lean command of the
    -- last top-level block, and the new one is `addBlockCmd`, that of another top-level block.
    if let some old := oldParent? then
      for oldChild in old.children[children.size:] do oldChild.cancelRec
  finally
    -- Resolving a promise again has no effect, so this only resolves the promises of children that
    -- didn't run.
    for promise in promises do promise.resolve default
