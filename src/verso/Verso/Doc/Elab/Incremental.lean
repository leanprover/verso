/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Elab.Command
public import Verso.Doc.Elab.Monad

set_option doc.verso true

/-!
Incremental elaboration of a sequence of children, each of which the language server reports
through a snapshot of its own. The children of a command are, for example, a top-level block and the
document's finish, which closes the document's parts and defines its constant. The children of a
block are, for example, the items of a list. A child is reused, with the state after it restored
from its old snapshot, only when its syntax and the line and column of its start are unchanged since
the previous elaboration and every child before it was reused. The first child that isn't reused
receives the old snapshot tree of its own children, so that reuse continues among them. That holds
also when the old child's elaboration was interrupted before it reached those children.
-/

namespace Verso.Doc.Elab.Incremental

open Lean Elab Command Language

/--
The command state after a child, and the number of heartbeats used by the child's elaboration.

The state's messages, info trees, traces and snapshot tasks are empty.
-/
public structure SavedCommandState extends Command.State where
  /-- The number of heartbeats used by the child's elaboration. -/
  passedHeartbeats : Nat

/--
The snapshot of one child of a command, which {lit}`runChildren` reuses only for a new child with
the same syntax without trailing whitespace.

When the snapshot becomes a snapshot tree, {name}`CommandChildSnapshot.trailing` is added to the
info trees of the snapshot tasks that the child logged.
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
  The child's info tree with the trailing whitespace {name}`CommandChildSnapshot.trailing` added,
  and then with its holes filled in.

  The trees in the filled holes are the info trees of the child's asynchronous elaboration tasks,
  and they don't have the trailing whitespace. The task finishes when those tasks do.
  -/
  info : SnapshotTask SnapshotLeaf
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
  The command state after the child. It is {name}`none` when the child was interrupted or cancelled,
  and then the child isn't reused.
  -/
  state? : Option SavedCommandState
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

/-!
# Trees That a Version Passes On

A child's promise for the snapshot tree of its own children is resolved once, by the child or by the
child's next version. The child resolves it with its own tree when it starts its children
({lit}`claim`). The next version resolves it with a {lit}`PassedOnTree` marker when it takes the
tree over ({lit}`InnerTree.take`), and then uses the tree that the child received in its place. A
child that finds the marker in its promise throws an interrupt and doesn't elaborate any child. A
child that is interrupted before it uses its tree, or cancelled while it takes over its own received
tree, resolves its promise with the marker itself.
-/

/-- The snapshot tree of a child's own children, as the next version of the child receives it. -/
public structure InnerTree where
  /-- The child's syntax without trailing whitespace. -/
  stx : Syntax
  /-- The snapshot task of the tree. -/
  task : SnapshotTask DynamicSnapshot
  /--
  The promise of the tree and the tree that its child received, through which a reader takes the
  tree over before the child uses it. It is {name}`none` when a reader only waits for the tree.
  -/
  passOn? : Option (IO.Promise DynamicSnapshot × Task (Option InnerTree)) := none

/--
The snapshot tasks of one child in its parent's snapshot: the task of the child's snapshot and, if
there is one, the snapshot tree of its own children.
-/
public structure ChildTasks (α : Type) where
  /-- The child's syntax without trailing whitespace, which is also that of its snapshot tasks. -/
  stx : Syntax
  /--
  The line and column of the child's start in the version of the document in which it was
  elaborated, or {name}`none` when its syntax has no position.
  -/
  startPos? : Option Position := none
  /-- The snapshot task of the child's snapshot. -/
  task : SnapshotTask α
  /--
  The snapshot tree of the child's own children, or {name}`none` when the child runs without a
  bundle for them.
  -/
  inner : Option InnerTree := none
deriving Inhabited

/--
The snapshot trees of the tasks of {name}`children`, in order. A child's snapshot tree of its own
children comes before its snapshot.
-/
public def ChildTasks.trees [ToSnapshotTree α] (children : Array (ChildTasks α)) :
    ToSnapshotTreeM (Array (SnapshotTask SnapshotTree)) :=
  children.foldlM (init := #[]) fun trees c => do
    let inner ← c.inner.mapM (·.task.transform)
    return trees ++ inner.toArray |>.push (← c.task.transform)

/-- The snapshot of a command whose children are elaborated by {lit}`runChildren`. -/
public structure CommandChildrenSnapshot extends Snapshot where
  /-- The snapshot tasks of the children, in order. -/
  children : Array (ChildTasks CommandChildSnapshot)
deriving TypeName

public instance : ToSnapshotTree CommandChildrenSnapshot where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, ← ChildTasks.trees s.children⟩

/--
The value of the custom info node that groups a child's info trees, in the child's snapshot and in
the command's info tree.
-/
structure ChildInfoGroup where
deriving TypeName

/--
The length of the longest prefix of {name}`new` in which {name}`agree` is true for each new child
and the old child at its position.
-/
public def agreeingPrefix (agree : α → β → Bool) (old : Array α) (new : Array β) : Nat :=
  go 0
where
  go (i : Nat) : Nat :=
    if h : i < old.size ∧ i < new.size then
      if agree old[i] new[i] then go (i + 1) else i
    else i
  termination_by old.size - i

/-- A child of a command, elaborated by {lit}`runChildren`. -/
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
  /--
  Elaborates the child, given its syntax without trailing whitespace and the snapshot bundle for the
  child's own children.

  The bundle is {name}`none` when {name}`CommandChild.nonIncremental` is true or when the children
  run without snapshots, as on the command line. When the child is the first that isn't reused, the
  bundle's old snapshot stands for the old child's snapshot tree of its own children, which
  {lit}`followPassedOn` takes over.
  -/
  act : Syntax → Option (SnapshotBundle DynamicSnapshot) → CommandElabM Unit
  /--
  Whether the child runs without a snapshot bundle for its own children and without a snapshot task
  for them.
  -/
  nonIncremental : CommandElabM Bool := pure false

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
def runChildAct (c : CommandChild) (key : Syntax) (cancelTk : IO.CancelToken)
    (bundle? : Option (SnapshotBundle DynamicSnapshot)) : CommandElabM (Option Exception) := do
  -- A Lean command nested in the child can't use the command's bundle.
  withReader (fun ctx => { ctx with
      snap? := none, ref := key, cancelTk? := some cancelTk
      suppressElabErrors := ctx.suppressElabErrors && key.hasMissing }) do
    let (output, result?) ←
      IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get (← getOptions)) do
        catchAll (c.act key bundle?)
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
The promises for the snapshot tasks of one child, created before the children run, and the tasks'
cancellation token.

Each child has a cancellation token of its own, so that cancelling an old child that isn't reused
leaves the tasks of a reused child before it running. The language server cancels the parent through
its snapshot tree, which reaches every child's token once the parent snapshot is resolved.
-/
structure ChildPromises (α : Type) where
  /-- The child's syntax without trailing whitespace. -/
  stx : Syntax
  /-- The line and column of the child's start, or {name}`none` when its syntax has no position. -/
  startPos? : Option Position
  /-- The promise for the child's snapshot. -/
  snapshot : IO.Promise α
  /-- The promise for the snapshot tree of the child's own children, if the child has one. -/
  inner? : Option (IO.Promise DynamicSnapshot)
  /--
  The promise for the old snapshot tree that the child receives for its own children, which is
  resolved when the child's turn comes.
  -/
  received : IO.Promise (Option InnerTree)
  /-- The cancellation token of the child's snapshot tasks. -/
  cancelTk : IO.CancelToken

/--
New promises for a child whose syntax without trailing whitespace is {name}`stx`, in the document
whose file map is {name}`fileMap`. They include a promise for the snapshot tree of the child's own
children unless {name}`nonIncremental` is true.
-/
def ChildPromises.new [Nonempty α] (stx : Syntax) (fileMap : FileMap) (nonIncremental : Bool) :
    BaseIO (ChildPromises α) := do
  return {
    stx, startPos? := stx.getPos?.map fileMap.toPosition, snapshot := ← IO.Promise.new
    cancelTk := ← IO.CancelToken.new, received := ← IO.Promise.new
    inner? := ← if nonIncremental then pure none else some <$> IO.Promise.new }

/-- The old snapshot tree that the child of {name}`p` received for its own children. -/
def ChildPromises.receivedTree (p : ChildPromises α) : BaseIO (Option InnerTree) :=
  IO.wait (p.received.resultD none)

/--
Whether the old child {name}`old` has the syntax of the new child {name}`new`, positions included,
and starts on the same line and column. With {option}`trace.Elab.reuse`, a difference is printed.
-/
def ChildTasks.agrees (opts : Options) (old : ChildTasks α) (new : ChildPromises β) : Bool :=
  old.stx.eqWithInfoAndTraceReuse opts new.stx &&
    if old.startPos? == new.startPos? then true
    else if opts.getBool `trace.Elab.reuse then
      dbg_trace s!"reuse stopped: the child moved from line {old.startPos?.map (·.line)} to line \
        {new.startPos?.map (·.line)} at {new.stx}"; false
    else false

/-- The snapshot tasks of the promises' child, which its parent snapshot lists. -/
def ChildPromises.tasks [Inhabited α] (p : ChildPromises α) : ChildTasks α where
  stx := p.stx
  startPos? := p.startPos?
  task := { stx? := some p.stx, task := p.snapshot.resultD default, cancelTk? := p.cancelTk }
  inner := p.inner?.map fun inner => {
    stx := p.stx
    task := { stx? := some p.stx, reportingRange := .skip, task := inner.resultD default
              cancelTk? := p.cancelTk }
    passOn? := some (inner, p.received.resultD none) }

/--
The snapshot tree of a child's own children when the child passes on the tree that it received to
the next version. The next version uses that tree in place of the child's own tree.
-/
structure PassedOnTree extends Snapshot where
  /-- The tree that the child received. -/
  received : Option InnerTree
deriving TypeName

-- The snapshot tree of a `PassedOnTree` contains the received tree. Cancelling the passed-on tree
-- then also cancels the received tree when no version uses the received tree.
instance : ToSnapshotTree PassedOnTree where
  toSnapshotTreeM s :=
    return ⟨← s.toSnapshot.transform, ← s.received.toArray.mapM (·.task.transform)⟩

/-- The snapshot tree of a child that passes on the tree {name}`received` that it received. -/
def passedOn (received : Option InnerTree) : DynamicSnapshot :=
  .ofTyped ({ diagnostics := .empty, received } : PassedOnTree)

/-- Whether {name}`promise` is resolved with a tree that passes on another tree. -/
def passesOn (promise : IO.Promise DynamicSnapshot) : BaseIO Bool := do
  if !(← promise.isResolved) then return false
  return (promise.result?.get.bind (·.toTyped? PassedOnTree)).isSome

/--
Resolves {name}`promise`, the promise of a child's tree of its own children, with the child's tree
{name}`tree`. Returns {lean}`false` when the next version has resolved {name}`promise` with a
{name}`PassedOnTree` marker first, and then {name}`promise` keeps the marker.
-/
def claim (promise : IO.Promise DynamicSnapshot) (tree : DynamicSnapshot) : BaseIO Bool := do
  promise.resolve tree
  return !(← passesOn promise)

/--
Waits for {name}`task` and returns its value, or returns {name}`none` once {name}`cancelTk?` is set.
-/
def waitUnlessCancelled (task : Task α) (cancelTk? : Option IO.CancelToken) :
    BaseIO (Option α) := do
  let some cancelTk := cancelTk? | return some (← IO.wait task)
  let cancelled ← IO.Promise.new (α := Unit)
  cancelTk.onSet (cancelled.resolve ())
  discard <| IO.waitAny
    [task.map (sync := true) fun _ => (), cancelled.result?.map (sync := true) fun _ => ()]
  if ← IO.hasFinished task then return some task.get
  return none

/--
Takes over the tree {name}`t` and returns the tree to use in its place, which is finished, or
{lean}`some none` when there isn't one. The result is {name}`none` when {name}`cancelTk?` is set
before the tree is found.

When the child of {name}`t` hasn't used the tree that it received, this function resolves the
child's promise with a {name}`PassedOnTree` marker. When the promise has the marker, the tree to use
is the tree that the child received, taken over in the same way. The function doesn't cancel any
tree.
-/
partial def InnerTree.take (t : InnerTree) (cancelTk? : Option IO.CancelToken) :
    BaseIO (Option (Option InnerTree)) := do
  match t.passOn? with
  | some (promise, receivedTask) =>
    let some received ← waitUnlessCancelled receivedTask cancelTk? | return none
    promise.resolve (passedOn received)
    unless ← passesOn promise do return some (some { t with passOn? := none })
    let some r := received | return some none
    r.take cancelTk?
  | none =>
    let some tree ← waitUnlessCancelled t.task.task cancelTk? | return none
    -- A command's snapshot is a marker when the command was cancelled while it took over its old
    -- snapshot, and then the tree to use is that old snapshot.
    let some passed := tree.toTyped? PassedOnTree | return some (some t)
    let some r := passed.received | return some none
    r.take cancelTk?

/--
The old snapshot of a child's bundle: the tree that the child received, which a reader takes over
with {lit}`followPassedOn`.
-/
structure ReceivedTree where
  /-- The tree that the child received. -/
  tree : InnerTree
  /--
  Whether the tree can be used, given the syntax of the child that elaborated it. It is set by
  {lit}`withNarrowedReuse`.
  -/
  keep : Syntax → Bool := fun _ => true
deriving TypeName

instance : ToSnapshotTree ReceivedTree where
  toSnapshotTreeM _ := return ⟨{ diagnostics := .empty }, #[]⟩

/-- The old snapshot of a bundle whose reader receives {name}`r`. -/
def ReceivedTree.old (r : ReceivedTree) : SyntaxGuarded (SnapshotTask DynamicSnapshot) :=
  { stx := r.tree.stx, val := .finished none (.ofTyped r) }

/-- The tree that the bundle's old snapshot {name}`old` stands for. -/
def receivedTree (old : SyntaxGuarded (SnapshotTask DynamicSnapshot)) : BaseIO ReceivedTree := do
  if ← IO.hasFinished old.val.task then
    if let some r := old.val.get.toTyped? ReceivedTree then return r
  return { tree := { stx := old.stx, task := old.val } }

/--
The old snapshot of a bundle as {lit}`followPassedOn` takes it over. The owner of the bundle runs
{name}`TakenOld.cancelUnused` once it has resolved the bundle's promise with its own tree.
-/
public structure TakenOld where
  /-- The tree to use, with the syntax of the child that elaborated it. -/
  old? : Option (SyntaxGuarded (SnapshotTask DynamicSnapshot))
  /-- Cancels the old trees that aren't used. -/
  cancelUnused : BaseIO Unit := pure ()

/--
Takes over the old snapshot of the bundle {name}`snap`, or returns {name}`none` when
{name}`cancelTk?` is set first. On the way, it resolves the promises of older versions that haven't
used their trees, as {name}`InnerTree.take` does.

Readers of a bundle's old snapshot call this function first. When it returns {name}`none`, the
reader throws an interrupt, and the bundle's promise passes the old snapshot on: {lit}`leave`
resolves it so, and the promise of a child's bundle is resolved so when the interrupt ends the
child. With {name}`unwrap`, an old snapshot that is a {name}`CommandChildrenSnapshot` with one child
is replaced by that child's tree of its own children.
-/
public def followPassedOn (snap : SnapshotBundle DynamicSnapshot)
    (cancelTk? : Option IO.CancelToken) (unwrap := false) : BaseIO (Option TakenOld) := do
  let some old := snap.old? | return some { old? := none }
  let received ← receivedTree old
  let some t? ← received.tree.take cancelTk? | return none
  let some t := t? | return some { old? := none }
  unless received.keep t.stx do return some { old? := none, cancelUnused := t.task.cancelRec }
  -- A top-level block that error recovery gave as a null node with one piece of recovered syntax
  -- ran that piece as the only child of a `CommandChildrenSnapshot`.
  if unwrap then
    if let some parent := t.task.get.toTyped? CommandChildrenSnapshot then
      if let #[child] := parent.children then
        if let some inner := child.inner then
          let some i? ← inner.take cancelTk? | return none
          return some {
            old? := i?.map fun i => { stx := i.stx, val := i.task }
            cancelUnused := child.task.cancelRec }
  return some { old? := some { stx := t.stx, val := t.task } }

/--
Resolves the promise of the bundle {name}`snap` with a {name}`PassedOnTree` marker, so that the next
version takes over the bundle's old snapshot. A reader of the bundle calls this function when it is
cancelled before it has taken the old snapshot over.
-/
public def leave (snap : SnapshotBundle DynamicSnapshot) : BaseIO Unit := do
  snap.new.resolve (passedOn (← snap.old?.mapM fun old => return (← receivedTree old).tree))

/--
Resolves the promise of a child's tree of its own children when the child's elaboration didn't
resolve it.

When the child was interrupted, the promise passes on the tree that the child received to the next
version of the child. The next version can reuse the children in it. Otherwise the promise gets an
empty tree and the received tree is cancelled, since the child didn't use it. The received tree
isn't cancelled when the next version has taken it over first.
-/
def finishBundle (promises : ChildPromises α) (interrupted : Bool) : BaseIO Unit := do
  let some inner := promises.inner? | return
  if ← inner.isResolved then return
  let received ← promises.receivedTree
  if interrupted then inner.resolve (passedOn received)
  else if ← claim inner default then
    if let some t := received then t.task.cancelRec

/--
Whether a child that ended with the exception {name}`ex?`, if any, was interrupted. It was when the
exception is an interrupt or when the child's cancellation token {name}`cancelTk` is set.
-/
def wasInterrupted (ex? : Option Exception) (cancelTk : IO.CancelToken) : BaseIO Bool := do
  return ex?.any (·.isInterrupt) || (← cancelTk.isSet)

/--
The bundle for the own children of the child of {name}`p`, once the child's turn has come. Its old
snapshot stands for the tree that the child received.
-/
def ChildPromises.bundle? (p : ChildPromises α) :
    BaseIO (Option (SnapshotBundle DynamicSnapshot)) := do
  let some new := p.inner? | return none
  return some { old? := (← p.receivedTree).map ({ tree := · : ReceivedTree }.old), new }

/--
Resolves the promise of a reused child's tree of its own children with the old tree that the child
received, or with an empty tree when it didn't receive one.
-/
def resolveReused (promises : ChildPromises α) : BaseIO Unit := do
  let some inner := promises.inner? | return
  match ← promises.receivedTree with
  | some t => inner.resolve (← IO.wait t.task.task)
  | none => inner.resolve default

/--
Elaborates the child {name}`c` or restores it from its old snapshot, resolves the child's promises,
and then rethrows an interrupt in the child.

The child's messages and logged snapshot tasks are moved to its snapshot, and the command's info
trees get the child's info tree with the current trailing whitespace and with its holes open. An
elaborated child receives a bundle for its own children, and for a reused child, the promise of
their tree is resolved with the old tree.
-/
def runChild (c : CommandChild) (promises : ChildPromises CommandChildSnapshot)
    (reused? : Option (CommandChildSnapshot × SavedCommandState)) : CommandElabM Unit := do
  let key := promises.stx
  let trailing := c.stx.getTrailing?.getD "".toRawSubstring
  let messages ← takeMessages
  let tasks ← takeSnapshotTasks
  let trees ← getResetInfoTrees
  let (tree, interrupt?) ← match reused? with
    | some (old, saved) =>
      -- The saved state replaces the current one, except for the fields that the command
      -- accumulates across its children: messages, info trees, traces, snapshot tasks, the linters'
      -- state and the code quality entry tasks.
      modify fun s => { saved.toState with
        messages := s.messages, infoState := s.infoState, traceState := s.traceState,
        snapshotTasks := s.snapshotTasks, prevLinterStates := s.prevLinterStates,
        codeQualityEntryTasks := s.codeQualityEntryTasks }
      -- As `Core.withRestoreOrSaveFull` does, the child's heartbeats are added.
      IO.addHeartbeats saved.passedHeartbeats
      modifyInfoState fun s => { s with
        lazyAssignment := old.lazyAssignment.foldl (init := s.lazyAssignment) fun acc k v =>
          acc.insert k v }
      resolveReused promises
      promises.snapshot.resolve old
      pure (old.tree.addTrailing trailing, none)
    | none =>
      let lazyBefore := (← getInfoState).lazyAssignment
      let startHeartbeats ← IO.getNumHeartbeats
      let interrupt? ← runChildAct c key promises.cancelTk (← promises.bundle?)
      let passedHeartbeats := (← IO.getNumHeartbeats) - startHeartbeats
      let interrupted ← wasInterrupted interrupt? promises.cancelTk
      finishBundle promises interrupted
      let childMessages ← takeMessages
      let childTasks ← takeSnapshotTasks
      let childTrees ← getResetInfoTrees
      -- The info trees of the child's asynchronous elaboration tasks stay in the command's
      -- `lazyAssignment`, and the snapshot saves them. They don't get the trailing whitespace.
      let lazyAssignment := (← getInfoState).lazyAssignment.foldl (init := {}) fun acc k v =>
        if lazyBefore.contains k then acc else acc.insert k v
      let tree ← childInfoTree childTrees
      -- The command's info trees and the snapshot's `info` both get the tree with the trailing
      -- whitespace.
      let withTrailing := tree.addTrailing trailing
      -- Most children don't have asynchronous elaboration tasks, so their tree is used as it is.
      let info := if lazyAssignment.isEmpty then .pure withTrailing
        else Task.mapList (tasks := lazyAssignment.toList.map (·.2)) fun _ =>
          withTrailing.substitute (lazyAssignment.map (·.get))
      let s ← get
      let state? := if interrupted then none
        else some { toState := { s with traceState := {}, infoState := {} }, passedHeartbeats }
      promises.snapshot.resolve {
        desc := c.desc
        diagnostics := ← Snapshot.Diagnostics.ofMessageLog childMessages
        stx := key, trailing, tree, lazyAssignment, state?
        moreSnaps := childTasks
        info := { stx? := key, reportingRange := .skip, task := info.map (sync := true) fun t =>
          { diagnostics := .empty, infoTree? := some t }, cancelTk? := none }
      }
      pure (withTrailing, interrupt?)
  modify fun s => { s with messages, snapshotTasks := tasks }
  modifyInfoState fun s => { s with trees := trees.push tree }
  -- The child's snapshot is resolved, so an interrupt can be rethrown.
  if let some ex := interrupt? then throw ex

/--
Waits for the snapshot of an old child that may be reused, while watching the cancellation token of
the new child. When the token is set first, the old child isn't used, so it is cancelled, and the
result is {name}`none`.
-/
def waitForOldChild [ToSnapshotTree α] (old : SnapshotTask α) (cancelTk : IO.CancelToken) :
    BaseIO (Option α) := do
  if let some s ← waitUnlessCancelled old.task cancelTk then return some s
  old.cancelRec
  return none

/--
Resolves the promises of a child that didn't run, and cancels the old child {name}`old?` at its
position.

The child passes on the tree that it received, if it received one before it was stopped. Otherwise
it doesn't receive a tree, and the old child's tree of its own children is cancelled.
-/
def passOnUnrun [Inhabited α] [ToSnapshotTree α] (promises : ChildPromises α)
    (old? : Option (ChildTasks α)) : BaseIO Unit := do
  promises.received.resolve none
  if (← promises.receivedTree).isNone then
    if let some t := old?.bind (·.inner) then t.task.cancelRec
  if let some o := old? then o.task.cancelRec
  finishBundle promises (interrupted := true)
  promises.snapshot.resolve default

/--
Runs {name}`children` in order with {name}`run` and returns the results, and on every exit path
resolves the promises of the children that didn't run.

A child is reused only when it is among the first {name}`agreeing` children, every child before it
was reused, and {name}`reuse` returns a value for its old child in {name}`old`. The first child that
isn't reused receives the old child's snapshot tree of its own children, and every other old
snapshot that isn't reused is cancelled.
-/
def runWithOldChildren [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] [MonadError m]
    [MonadOptions m] [Inhabited α] [ToSnapshotTree α]
    (children : Array (γ × ChildPromises α)) (old : Array (ChildTasks α)) (agreeing : Nat)
    (reuse : γ → α → m (Option ρ)) (run : γ → ChildPromises α → Option ρ → m β) :
    m (Array β) := do
  let started ← (IO.mkRef 0 : BaseIO _)
  try
    let mut reusing := true
    let mut results := #[]
    for (c, promises) in children, i in 0...children.size do
      let oldInner? := old[i]?.bind (·.inner)
      let received := if reusing && promises.inner?.isSome then oldInner? else none
      (promises.received.resolve received : BaseIO Unit)
      if received.isNone then
        if let some t := oldInner? then t.task.cancelRec
      let mut reused? := none
      if let some old := old[i]? then
        if reusing && i < agreeing then
          let some oldSnap ← waitForOldChild old.task promises.cancelTk | throwInterruptException
          reused? ← reuse c oldSnap
        if reused?.isNone then old.task.cancelRec
      reusing := reusing && reused?.isSome
      (started.set (i + 1) : BaseIO Unit)
      results := results.push (← run c promises reused?)
    return results
  finally
    let started ← (started.get : BaseIO _)
    for (_, promises) in children.extract started, i in started...children.size do
      (passOnUnrun promises old[i]? : BaseIO Unit)
    for oldChild in old.extract children.size do
      oldChild.task.cancelRec
      if let some t := oldChild.inner then t.task.cancelRec

/--
Makes the old snapshot of the bundle {name}`snap` the snapshot tree of the own children of the only
child of a new {name}`CommandChildrenSnapshot`, unless the old snapshot is a
{name}`CommandChildrenSnapshot` already. The old snapshot is finished.

It applies to a top-level block that error recovery gives as a null node with one piece of recovered
syntax, and that parsed without an error in the previous version. The only child doesn't have a
saved state, so the piece itself is elaborated again.
-/
def wrapAsOnlyChild (snap : SnapshotBundle DynamicSnapshot) : SnapshotBundle DynamicSnapshot :=
  Id.run do
  let some old := snap.old? | return snap
  if (old.val.get.toTyped? CommandChildrenSnapshot).isSome then return snap
  let parent : CommandChildrenSnapshot := {
    diagnostics := .empty
    children := #[{ stx := old.stx, task := .finished (some old.stx) default
                    inner := some { stx := old.stx, task := old.val } }] }
  return { snap with old? := some { old with val := .finished none (.ofTyped parent) } }

/--
Runs the children of a command in order and reports each through a snapshot of its own.

A child is reused when it is reusable, every child before it was reused, and the old child at its
position has the same syntax without trailing whitespace, starts on the same line and column, and
wasn't interrupted or cancelled. An exception in a child is logged among its messages and the next
child runs, while an interrupt stops the sequence and is rethrown after every child's snapshot task
is finished.

When {name}`snap` is the bundle of a child whose next version took over the tree that the child
received, the function throws an interrupt. It also throws one when it is cancelled before it has
taken over the old snapshot, which it then leaves to the next version. With {name}`wrapOld`, an old
snapshot that isn't a {name}`CommandChildrenSnapshot` is the tree of the own children of an old
child at the first position.
-/
public def runChildren (snap : SnapshotBundle DynamicSnapshot) (desc : String)
    (children : Array CommandChild) (wrapOld := false) : CommandElabM Unit := do
  let opts ← getOptions
  let fileMap ← getFileMap
  let children ← children.mapM fun c =>
    return (c, ← ChildPromises.new c.stx.unsetTrailing fileMap (← c.nonIncremental))
  let some taken ← followPassedOn snap (← read).cancelTk?
    | leave snap
      throwInterruptException
  unless ← claim snap.new (.ofTyped
      ({ desc, diagnostics := .empty, children := children.map (·.2.tasks) } :
        CommandChildrenSnapshot)) do
    throwInterruptException
  taken.cancelUnused
  let snap := { snap with old? := taken.old? }
  let snap := if wrapOld then wrapAsOnlyChild snap else snap
  let oldParent? := snap.old?.bind (·.val.get.toTyped? CommandChildrenSnapshot)
  if let some old := snap.old? then
    if oldParent?.isNone then
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old command has no child snapshots at {old.stx}"
      old.val.cancelRec
  let old := oldParent?.map (·.children) |>.getD #[]
  let agree (old : ChildTasks CommandChildSnapshot)
      (c : CommandChild × ChildPromises CommandChildSnapshot) :=
    c.1.reusable && old.agrees opts c.2
  let reuse (_ : CommandChild) (old : CommandChildSnapshot) := do
    let some saved := old.state?
      | if opts.getBool `trace.Elab.reuse then
          IO.eprintln s!"reuse stopped: the old child was interrupted at {old.stx}"
        return none
    return some (old, saved)
  -- An old child without a new child at its position is cancelled. When a block is added after the
  -- last top-level block, the command of the block before it changes from `addLastBlockCmd` to
  -- `addBlockCmd`, and the old command's last child, the document's finish, is such a child.
  discard <| runWithOldChildren children old (agreeingPrefix agree old children) reuse runChild

/-! # The Children of a Block -/

/--
Whether the elaboration errors of a child of a block are suppressed, and whether the child ends at a
parse error. A child is reused only when both are as they were for the old child.
-/
public structure ChildErrorSettings where
  /-- Whether the child's elaboration errors are suppressed. -/
  suppressElabErrors : Bool
  /-- The child's {name}`DocElabContext.inParseErrorRecovery`. -/
  inParseErrorRecovery : Bool
deriving DecidableEq

/--
What reusing a child of a block restores: the state after the child and its term. It also records
whether the child's elaboration errors were suppressed and whether the child ended at a parse error.
-/
public structure BlockChildResult where
  /-- The state after the child, without its messages, info trees, traces and snapshot tasks. -/
  state : DocElabM.SavedState
  term : Term
  /-- Whether the child's errors were suppressed and whether it ended at a parse error. -/
  errorSettings : ChildErrorSettings

/-- The snapshot of one child run by {lit}`elabChildrenByPriority`. -/
public structure BlockChildSnapshot extends Snapshot where
  /-- The child's syntax without trailing whitespace. -/
  stx : Syntax
  /--
  The trailing whitespace of the child's syntax in the version of the document in which it was
  elaborated.
  -/
  trailing : Substring.Raw := "".toRawSubstring
  /--
  The child's info trees with the trailing whitespace {name}`BlockChildSnapshot.trailing` and with
  their holes filled in. They are inside a context node with the command context after the child.
  -/
  info : SnapshotTask SnapshotLeaf
  /--
  The child's info trees without trailing whitespace. {name}`BlockChildSnapshot.lazyAssignment` has
  the info trees that fill their holes.
  -/
  trees : PersistentArray InfoTree
  /--
  The info trees of the child's asynchronous elaboration tasks, keyed by the holes filled by them.
  -/
  lazyAssignment : PersistentHashMap MVarId (Task InfoTree)
  /--
  What reusing the child restores, or {name}`none` when the child threw an exception or was
  cancelled.
  -/
  result? : Option BlockChildResult
  /-- The snapshot tasks logged by the child. -/
  moreSnaps : Array (SnapshotTask SnapshotTree)

public instance : Inhabited BlockChildSnapshot where
  default := {
    toSnapshot := default, stx := .missing, info := .finished none default, trees := {},
    lazyAssignment := {}, result? := none, moreSnaps := #[] }

public instance : ToSnapshotTree BlockChildSnapshot where
  toSnapshotTreeM s := do
    let info ← s.info.transform
    withReader (·.compose { addTrailing := s.trailing }) do
      return ⟨← s.toSnapshot.transform, #[info] ++ (← s.moreSnaps.mapM (·.transform))⟩

/-- The snapshot of the children run by one call of {lit}`elabChildrenByPriority`. -/
public structure BlockChildrenSnapshot extends Snapshot where
  /-- The snapshot tasks of the children, in the order of elaboration. -/
  children : Array (ChildTasks BlockChildSnapshot)
  /-- The declaration name of the candidate that ran the children, if there was one. -/
  candidate? : Option Name
deriving TypeName

public instance : ToSnapshotTree BlockChildrenSnapshot where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, ← ChildTasks.trees s.children⟩

/--
Runs {name}`act` and returns its result or its exception, including an interrupt and a runtime
exception, which are rethrown by {lit}`try` and {lit}`catch` in {name}`CoreM`.
-/
def catchAllCore (act : CoreM α) : CoreM (Except Exception α) := fun ctx s => do
  match ← (act ctx s).toBaseIO with
  | .ok a => pure (.ok a)
  | .error ex => pure (.error ex)

/-- Runs {name}`act` and returns its result or any exception thrown by it. -/
def observingAll (act : DocElabM α) : DocElabM (Except Exception α) :=
  controlAt CoreM fun runInBase => do
    match ← catchAllCore (runInBase (Except.ok <$> act)) with
    | .ok r => pure r
    | .error ex => runInBase (pure (.error ex))

/--
Moves the unreported messages after the first {name}`n` to the reported messages, and returns them.

The moved messages stay visible to checks such as {name}`MessageLog.hasErrors`, and the language
server reports them only through the snapshot that receives the returned log.
-/
def reportMessagesAfter (n : Nat) : DocElabM MessageLog := do
  let log ← Core.getMessageLog
  let unreported := log.unreported.toArray
  let child := unreported.extract n
  Core.setMessageLog { log with
    reported := child.foldl (init := log.reported) (·.push ·)
    unreported := (unreported.extract 0 n).foldl (init := {}) (·.push ·) }
  return { unreported := child.foldl (init := {}) (·.push ·) }

/--
Groups a child's info trees under a custom info node, inside a context node with the command context
after the child.
-/
def blockChildInfoTree (trees : PersistentArray InfoTree) : DocElabM InfoTree := do
  let ctx ← liftM (m := TermElabM) CommandContextInfo.save
  return .context (.commandCtx ctx) <|
    .node (.ofCustomInfo { stx := .missing, value := Dynamic.mk ChildInfoGroup.mk }) trees

/--
Decides whether the child {name}`stx` of a block ends at a parse error and whether its elaboration
errors are suppressed.

The child ends at a parse error when it is the block's last child, as {name}`last` says, and the
context's {name}`DocElabContext.inParseErrorRecovery` is true. Its elaboration errors are suppressed
when the context's are and the child contains {name}`Syntax.missing` or ends at a parse error.
-/
public def childErrorSettings (stx : Syntax) (last : Bool) : DocElabM ChildErrorSettings := do
  let inParseErrorRecovery := (← readThe DocElabContext).inParseErrorRecovery && last
  return {
    suppressElabErrors :=
      (← readThe Core.Context).suppressElabErrors && (stx.hasMissing || inParseErrorRecovery)
    inParseErrorRecovery }

/--
Runs {name}`act` with the suppression of elaboration errors and
{name}`DocElabContext.inParseErrorRecovery` set as {name}`settings` says.
-/
public def withChildErrorSettings (settings : ChildErrorSettings) (act : DocElabM α) :
    DocElabM α :=
  withTheReader DocElabContext
    ({ · with inParseErrorRecovery := settings.inParseErrorRecovery }) <|
    withTheReader Core.Context ({ · with suppressElabErrors := settings.suppressElabErrors }) act

/--
The context's snapshot bundle, or {name}`none` when there is none or its children have run already.
Throws an interrupt when the next version has taken over the tree that the bundle's owner received.
-/
public def unusedBundle? : DocElabM (Option (SnapshotBundle DynamicSnapshot)) := do
  let some snap := (← readThe DocElabContext).snap? | return none
  unless ← snap.new.isResolved do return some snap
  -- A resolved promise keeps its value, so this reads the value that resolved it.
  if ← passesOn snap.new then throwInterruptException
  return none

/-- A child of a block, as run by {lit}`elabChildrenByPriority`. -/
structure BlockChild where
  /-- The child's syntax, with its trailing whitespace. -/
  stx : Syntax
  /-- Whether the child's elaboration errors are suppressed and whether it ends at a parse error. -/
  errorSettings : ChildErrorSettings
  /-- The child's index among the block's children in source order. -/
  index : Nat
  /-- The child's place in the order of elaboration, counted from 0. -/
  place : Nat := 0

/--
The children {name}`children` by descending {name}`priority` and in source order among equal
priorities, each with its place in that order. {name}`priority` runs on the children in source
order.
-/
def inPriorityOrder (children : Array BlockChild) (priority : Syntax → DocElabM Nat) :
    DocElabM (Array BlockChild) := do
  let prioritized ← children.mapM fun c => return (← priority c.stx, c)
  let sorted := prioritized.qsort fun (p, c) (p', c') => p > p' || (p == p' && c.index < c'.index)
  return sorted.mapIdx fun place (_, c) => { c with place }

/-- The terms {name}`terms`, each with its child's index in source order, in source order. -/
def inSourceOrder (terms : Array (Nat × Term)) : Array Term :=
  terms.qsort (·.1 < ·.1) |>.map (·.2)

/--
Restores a reused child of a block from its old snapshot {name}`old`, and resolves the child's
promises with it. Returns the child's info trees with the current trailing whitespace
{name}`trailing`.

The child's messages become reported messages of the message log, and the promise of the child's
tree of its own children is resolved with the old tree.
-/
def restoreBlockChild (promises : ChildPromises BlockChildSnapshot) (old : BlockChildSnapshot)
    (result : BlockChildResult) (trailing : Substring.Raw) :
    DocElabM (PersistentArray InfoTree) := do
  result.state.restore
  modifyThe Core.State fun s => { s with messages := { s.messages with
    reported := old.diagnostics.msgLog.unreported.foldl (init := s.messages.reported) (·.push ·) } }
  modifyInfoState fun s => { s with
    lazyAssignment := old.lazyAssignment.foldl (init := s.lazyAssignment) fun acc k v =>
      acc.insert k v }
  resolveReused promises
  promises.snapshot.resolve old
  return old.trees.map (·.addTrailing trailing)

/--
Elaborates {name}`child` with {name}`act`, and returns the term or the exception and the number of
heartbeats used.

The child runs with a bundle for its own children and with the cancellation token of
{name}`promises`, and its traces become messages.
-/
def elabBlockChild (act : Syntax → DocElabM Term) (child : BlockChild)
    (promises : ChildPromises BlockChildSnapshot) : DocElabM (Except Exception Term × Nat) := do
  let startHeartbeats ← IO.getNumHeartbeats
  let bundle? ← promises.bundle?
  let result ←
    withTheReader DocElabContext ({ · with snap? := bundle? }) <|
    withChildErrorSettings child.errorSettings <|
    withTheReader Core.Context
      ({ · with ref := promises.stx, cancelTk? := some promises.cancelTk }) do
      let result ← observingAll (act promises.stx)
      addTraceAsMessages
      return result
  return (result, (← IO.getNumHeartbeats) - startHeartbeats)

/--
The snapshot of an elaborated child of a block, and the child's info trees with the current
trailing whitespace {name}`trailing`.

The child's messages are the unreported messages after the first {name}`unreportedBefore`, and they
become reported messages of the message log. The snapshot saves the state after the child when
{name}`result` is a term and the child wasn't cancelled.
-/
def blockChildSnapshot (child : BlockChild) (promises : ChildPromises BlockChildSnapshot)
    (trailing : Substring.Raw) (result : Except Exception Term) (passedHeartbeats : Nat)
    (unreportedBefore : Nat) (lazyBefore : PersistentHashMap MVarId (Task InfoTree)) :
    DocElabM (BlockChildSnapshot × PersistentArray InfoTree) := do
  let childMessages ← reportMessagesAfter unreportedBefore
  let childTasks ← Core.getAndEmptySnapshotTasks
  let s ← getInfoState
  let childTrees :=
    if s.assignment.isEmpty then s.trees else s.trees.map (·.substitute s.assignment)
  let lazyAssignment := s.lazyAssignment.foldl (init := {}) fun acc k v =>
    if lazyBefore.contains k then acc else acc.insert k v
  let withTrailing := childTrees.map (·.addTrailing trailing)
  let tree ← blockChildInfoTree withTrailing
  -- Most children don't have asynchronous elaboration tasks, so their tree is used as it is.
  let info := if lazyAssignment.isEmpty then .pure tree
    else Task.mapList (tasks := lazyAssignment.toList.map (·.2)) fun _ =>
      tree.substitute (lazyAssignment.map (·.get))
  let result? ← match result with
    | .ok term =>
      if ← promises.cancelTk.isSet then pure none
      else
        pure (some {
          state := ← DocElabM.saveState passedHeartbeats, term
          errorSettings := child.errorSettings })
    | .error _ => pure none
  let snapshot := {
    desc := "child"
    diagnostics := ← Snapshot.Diagnostics.ofMessageLog childMessages
    stx := promises.stx, trailing, trees := childTrees, lazyAssignment, result?
    moreSnaps := childTasks
    info := {
      stx? := promises.stx, reportingRange := .skip, cancelTk? := none
      task := info.map (sync := true) fun t => { diagnostics := .empty, infoTree? := some t } }
  }
  return (snapshot, withTrailing)

/--
Elaborates a child of a block or restores it from its old snapshot, resolves the child's promises,
and then returns the child's term or rethrows its exception.

The child's messages and logged snapshot tasks are moved to its snapshot, and its messages stay in
the message log as reported messages.
-/
def runBlockChild (act : Syntax → DocElabM Term) (child : BlockChild)
    (promises : ChildPromises BlockChildSnapshot)
    (reused? : Option (BlockChildSnapshot × BlockChildResult)) : DocElabM Term := do
  let trailing := child.stx.getTrailing?.getD "".toRawSubstring
  let tasks ← Core.getAndEmptySnapshotTasks
  let trees ← getResetInfoTrees
  let traces := (← getTraceState).traces
  modifyTraceState fun s => { s with traces := {} }
  -- `childTrees` are the child's info trees with the current trailing whitespace.
  let restoreAround (childTrees : PersistentArray InfoTree) : DocElabM Unit := do
    modifyThe Core.State fun s => { s with snapshotTasks := tasks }
    modifyTraceState fun s => { s with traces := traces ++ s.traces }
    modifyInfoState fun s => { s with trees := trees ++ childTrees }
  if let some (old, result) := reused? then
    restoreAround (← restoreBlockChild promises old result trailing)
    return result.term
  let unreportedBefore := (← Core.getMessageLog).unreported.size
  let lazyBefore := (← getInfoState).lazyAssignment
  let (result, passedHeartbeats) ← elabBlockChild act child promises
  let ex? := match result with | .error ex => some ex | .ok _ => none
  finishBundle promises (← wasInterrupted ex? promises.cancelTk)
  let (snapshot, childTrees) ← blockChildSnapshot child promises trailing result passedHeartbeats
    unreportedBefore lazyBefore
  promises.snapshot.resolve snapshot
  restoreAround childTrees
  match result with
  | .ok term => return term
  | .error ex => throw ex

/--
Elaborates the children of a block with {name}`act` by descending {name}`priority` and in source
order among equal priorities, and returns their terms in source order. A child's exception is
rethrown.

{name}`priority` runs on every child in source order before the first child is elaborated.
{name}`act` receives a child's syntax and its place in the order of elaboration, counted from 0.

With an unused snapshot bundle in the context, each child is reported through a snapshot of its own,
with a bundle for the child's own children unless {name}`nonIncremental` is true. The children are
reused along the order of elaboration, when they were run by the same candidate
({name}`DocElabContext.candidate?`). A child is reused when every child before it in that order was
reused, its syntax is that of the old child at its place, and it starts on the old child's line and
column. The caller must make sure that the children's elaboration depends on nothing that the
caller computed before them, apart from syntax compared with {lit}`withNarrowedReuse`.

When the next version of the block took over the tree that the block received in its bundle, the
function throws an interrupt. It also throws one when it is cancelled before it has taken over that
tree, and then the block passes the tree on to the next version.
-/
public def elabChildrenByPriority (children : Array Syntax) (act : Syntax → Nat → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → DocElabM Nat := fun _ => pure 0) : DocElabM (Array Term) := do
  let snap? ← unusedBundle?
  let children ← children.mapIdxM fun i stx => do
    return {
      stx, errorSettings := ← childErrorSettings stx (i + 1 == children.size), index := i
      : BlockChild }
  withTheReader DocElabContext ({ · with snap? := none }) do
  let children ← inPriorityOrder children priority
  let some snap := snap?
    | inSourceOrder <$> children.mapM fun c =>
        return (c.index, ← withChildErrorSettings c.errorSettings (act c.stx c.place))
  let opts ← getOptions
  let candidate? := (← readThe DocElabContext).candidate?
  let fileMap ← getFileMap
  let children ← children.mapM fun c =>
    return (c, ← ChildPromises.new c.stx.unsetTrailing fileMap (← nonIncremental c.stx))
  -- The bundle is a child's, and the child passes the old snapshot on when the interrupt ends it.
  let some taken ← followPassedOn snap (← readThe Core.Context).cancelTk? (unwrap := true)
    | throwInterruptException
  unless ← claim snap.new (.ofTyped ({
      desc := "children", diagnostics := .empty, children := children.map (·.2.tasks), candidate?
    } : BlockChildrenSnapshot)) do
    throwInterruptException
  taken.cancelUnused
  let snap := { snap with old? := taken.old? }
  -- Children that ran outside of any candidate aren't reused.
  let oldParent? := snap.old?.bind (·.val.get.toTyped? BlockChildrenSnapshot) |>.filter fun old =>
    candidate?.isSome && old.candidate? == candidate?
  if let some old := snap.old? then
    if oldParent?.isNone then
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old block has no child snapshots of the same \
          candidate at {old.stx}"
      old.val.cancelRec
  let old := oldParent?.map (·.children) |>.getD #[]
  let agree (old : ChildTasks BlockChildSnapshot)
      (c : BlockChild × ChildPromises BlockChildSnapshot) :=
    old.agrees opts c.2
  -- With `trace.Elab.reuse`, the comparison prints where the syntax differs, and the output becomes
  -- a message at the first child that disagrees.
  let (output, agreeing) ← match oldParent? with
    | none => pure ("", 0)
    | some _ => IO.FS.withIsolatedStreams do return agreeingPrefix agree old children
  unless output.isEmpty do
    if let some (c, _) := children[agreeing]? then logInfoAt c.stx output
  -- A child among the first `agreeing` is reused when the children before it were reused, its old
  -- child returned a term, and its error settings equal the old child's.
  let reuse (c : BlockChild) (old : BlockChildSnapshot) := do
    let some result := old.result?
      | if opts.getBool `trace.Elab.reuse then
          IO.eprintln s!"reuse stopped: the old child threw an exception or was cancelled at \
            {old.stx}"
        return none
    if result.errorSettings != c.errorSettings then
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old child differs in suppressed errors or in ending at \
          a parse error at {old.stx}"
      return none
    return some (old, result)
  inSourceOrder <$> runWithOldChildren children old agreeing reuse fun c promises reused? =>
    return (c.index, ← runBlockChild (act · c.place) c promises reused?)

/--
Runs {name}`act` with the context's bundle, whose old snapshot is used only when {name}`outer`
selects the same syntax from {name}`stx` and from the old block or item.

The old block or item is the one that elaborated the old snapshot. An old snapshot that isn't used
is cancelled.

{name}`stx` is the syntax of a block or item that runs children, and {name}`outer` selects the part
of {name}`stx` outside of those children that the block or item may elaborate before them.
-/
public def withNarrowedReuse (outer : Syntax → Syntax) (stx : Syntax) (act : DocElabM α) :
    DocElabM α := do
  let some snap := (← readThe DocElabContext).snap? | act
  let some old := snap.old? | act
  let opts ← getOptions
  -- The block or item that elaborated the old snapshot is known only once `followPassedOn` takes
  -- the snapshot over, so the comparison is made then.
  let r ← receivedTree old
  let keep (oldStx : Syntax) :=
    r.keep oldStx && (outer stx).eqWithInfoAndTraceReuse opts (outer oldStx)
  let r := { r with keep }
  withTheReader DocElabContext ({ · with snap? := some { snap with old? := some r.old } }) act
