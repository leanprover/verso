/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Elab.Command
public import Verso.Doc.Elab.Monad
import all Verso.Doc.Elab.CallbackM
import Verso.Doc.PartialDirectiveView

set_option doc.verso true

/-!
Incremental elaboration of a sequence of children, each of which the language server reports
through a snapshot of its own. The children of a command are, for example, a top-level block and the
child that closes the document's parts and defines its constant. The children of a
block are, for example, the items of a list. A child is reused, with the state after it restored
from its old snapshot, only when its syntax and the places of its start and its end are unchanged
since the previous elaboration and every child before it was reused. A place is a line with a
column in characters and in UTF-16 code units. The first child that isn't reused receives the old
snapshot tree of its own children, so that reuse continues among them.

A version waits for the old snapshots that it may reuse until they are finished or one of its
children is cancelled, and cancels the old snapshots that it rules out as soon as it rules them out.
A version that stops waiting passes the old children on to the next version. A child that is
interrupted before it elaborates its own children leaves the old snapshot tree that it received to
the next version.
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
  and then with its holes filled in, when {name}`CommandChildSnapshot.reportsInfo` is true. It lacks
  the trees that snapshots under the child report.

  The trees in the filled holes are the info trees of the child's asynchronous elaboration tasks,
  and they don't have the trailing whitespace. The task finishes when those tasks do.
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

/--
The place where a child starts: its line, its column in characters, and its column in UTF-16 code
units, which is the column of the language server's positions.
-/
public structure ChildPlace where
  /-- The line, counted from 1. -/
  line : Nat
  /-- The column in characters, counted from 0. -/
  column : Nat
  /-- The column in UTF-16 code units, counted from 0. -/
  utf16Column : Nat
deriving BEq, Inhabited

/-- The place of the byte position {name}`pos` in the document whose file map is {name}`fileMap`. -/
def ChildPlace.of (fileMap : FileMap) (pos : String.Pos.Raw) : ChildPlace :=
  let { line, column } := fileMap.toPosition pos
  { line, column, utf16Column := (fileMap.utf8PosToLspPos pos).character }

instance : ToString ChildPlace where
  toString p := s!"line {p.line}, column {p.column} (UTF-16 column {p.utf16Column})"

/--
The snapshot tasks of one child in its parent's snapshot: the task of the child's snapshot and, if
there is one, the snapshot tree of its own children.
-/
public structure ChildTasks (α : Type) where
  /-- The child's syntax without trailing whitespace, which is also that of its snapshot tasks. -/
  stx : Syntax
  /--
  The place of the child's start in the version of the document in which it was elaborated, or
  {name}`none` when its syntax has no position.
  -/
  startPos? : Option ChildPlace := none
  /--
  The place of the child's end in the version of the document in which it was elaborated, or
  {name}`none` when its syntax has no position.
  -/
  stopPos? : Option ChildPlace := none
  /-- The snapshot task of the child's snapshot. -/
  task : SnapshotTask α
  /--
  The snapshot task of the tree of the child's own children, or {name}`none` when the child runs
  without a bundle for them.
  -/
  inner : Option (SnapshotTask DynamicSnapshot) := none
  /--
  The ranges that the editor marks as in progress until the child finishes, which are the
  delimiters of a directive or code block that has children of its own.
  -/
  ownProgress : Array Syntax.Range := #[]
deriving Inhabited

/--
The snapshot trees of the tasks of {name}`children`, in order. A child's snapshot tree of its own
children comes before its snapshot.
-/
public def ChildTasks.trees [ToSnapshotTree α] (children : Array (ChildTasks α)) :
    ToSnapshotTreeM (Array (SnapshotTask SnapshotTree)) :=
  children.foldlM (init := #[]) fun trees c => do
    let inner ← c.inner.mapM (·.transform)
    let task ← c.task.transform
    let own := c.ownProgress.map fun r =>
      task.map (sync := true) (stx? := none) (reportingRange := .some r) fun _ =>
        .mk { diagnostics := .empty } #[]
    return trees ++ inner.toArray ++ own |>.push task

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
The value of the custom info node that groups info trees that a snapshot of their own reports, such
as the info trees of a child of a block or of the Lean commands in a code block.
-/
structure SnapshotInfoGroup where
deriving TypeName

/-- The trees {name}`trees` in a group that the snapshots of the enclosing children leave out. -/
def snapshotInfoGroup (trees : PersistentArray InfoTree) : InfoTree :=
  .node (.ofCustomInfo { stx := .missing, value := Dynamic.mk SnapshotInfoGroup.mk }) trees

/--
Adds the info trees {name}`trees` to the command's info tree, which the language server's handlers
that read a command's final state search.

The snapshots of the current child and of the children that contain it don't report the trees. The
caller reports them through a snapshot under the current child.
-/
public def pushSnapshotInfoTrees [Monad m] [MonadInfoTree m] (trees : Array InfoTree) : m Unit :=
  pushInfoTree <| snapshotInfoGroup trees.toPArray'

/-- The trees {name}`ts` without the groups of {name}`snapshotInfoGroup`. -/
partial def withoutSnapshotInfo (ts : PersistentArray InfoTree) : PersistentArray InfoTree :=
  ts.foldl (init := {}) fun acc t => (go t).elim acc acc.push
where
  /-- The tree without the groups, or {name}`none` when the tree is a group. -/
  go : InfoTree → Option InfoTree
    | .context i t => (go t).map (.context i)
    | .node i children =>
      match i with
      | .ofCustomInfo { value, .. } =>
        if (value.get? SnapshotInfoGroup).isSome then none
        else some (.node i (withoutSnapshotInfo children))
      | _ => some (.node i (withoutSnapshotInfo children))
    | .hole id => some (.hole id)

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
  bundle's old snapshot is the old child's snapshot tree of its own children, with the old child's
  syntax.
  -/
  act : Syntax → Option (SnapshotBundle DynamicSnapshot) → CommandElabM Unit
  /--
  Whether the child runs without a snapshot bundle for its own children and without a snapshot task
  for them.
  -/
  nonIncremental : CommandElabM Bool := pure false
  /--
  The range that the editor marks as in progress for the child, or {name}`none` for the range of the
  child's syntax.

  The editor marks a child until its own children start, and then marks its unfinished children. A
  child without children of its own is marked until it finishes.
  -/
  progressRange? : Option Syntax.Range := none
  /--
  Whether the child's snapshot reports the child's info tree as soon as the child finishes. When it
  is false, the child's info tree reaches the language server only as part of the info tree of the
  command, or of the child that runs this child.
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
  /-- The place of the child's start, or {name}`none` when its syntax has no position. -/
  startPos? : Option ChildPlace
  /-- The place of the child's end, or {name}`none` when its syntax has no position. -/
  stopPos? : Option ChildPlace
  /-- The promise for the child's snapshot. -/
  snapshot : IO.Promise α
  /-- The promise for the snapshot tree of the child's own children, if the child has one. -/
  inner? : Option (IO.Promise DynamicSnapshot)
  /-- The cancellation token of the child's snapshot tasks. -/
  cancelTk : IO.CancelToken
  /-- The range that the language server shows as in progress for the child, if there is one. -/
  progressRange? : Option Syntax.Range

/--
New promises for a child whose syntax without trailing whitespace is {name}`stx`, in the document
whose file map is {name}`fileMap`. They include a promise for the snapshot tree of the child's own
children unless {name}`nonIncremental` is true.

The language server shows {name}`progressRange?` as the child's range in progress, or the range of
{name}`stx` when {name}`progressRange?` is {name}`none`.
-/
def ChildPromises.new [Nonempty α] (stx : Syntax) (fileMap : FileMap) (nonIncremental : Bool)
    (progressRange? : Option Syntax.Range := none) : BaseIO (ChildPromises α) := do
  let inner? ← if nonIncremental then pure none else some <$> IO.Promise.new
  return {
    stx, startPos? := stx.getPos?.map (ChildPlace.of fileMap)
    stopPos? := stx.getTailPos?.map (ChildPlace.of fileMap), snapshot := ← IO.Promise.new
    progressRange? := progressRange? <|> stx.getRange? (canonicalOnly := true)
    cancelTk := ← IO.CancelToken.new, inner? }

/--
Whether {name}`old` and {name}`new`, the old and the new place where {name}`stx` starts or ends as
{name}`edge` says, are the same. With {option}`trace.Elab.reuse`, a difference is printed.
-/
def atSamePlace (opts : Options) (edge : String) (old : Option ChildPlace) (stx : Syntax)
    (new : Option ChildPlace) : Bool :=
  if old == new then true
  else if opts.getBool `trace.Elab.reuse then
    let describe (p? : Option ChildPlace) := p?.elim "no position" toString
    dbg_trace s!"reuse stopped: the child's {edge} moved from {describe old} to {describe new} at \
      {stx}"; false
  else false

/--
Whether the old child {name}`old` has the syntax of the new child {name}`new`, positions included,
and starts and ends at the same places. With {option}`trace.Elab.reuse`, a difference is printed.
-/
def ChildTasks.agrees (opts : Options) (old : ChildTasks α) (new : ChildPromises β) : Bool :=
  old.stx.eqWithInfoAndTraceReuse opts new.stx &&
    atSamePlace opts "start" old.startPos? new.stx new.startPos? &&
    atSamePlace opts "end" old.stopPos? new.stx new.stopPos?

/--
The ranges of the delimiters of the block {name}`stx`: a directive's opening and closing delimiters,
or a code block's fences. They are empty for another block.
-/
def delimiterRanges (stx : Syntax) : Array Syntax.Range :=
  if stx.isOfKind ``Lean.Doc.Parser.Block.codeblock then
    stx.getArgs.filter (·.isOfKind ``Lean.Doc.Parser.codeBlockFence)
      |>.filterMap (·.getRange? (canonicalOnly := true))
  else PartialDirectiveView.delimiterRanges stx

/-- The snapshot tasks by which the parent's snapshot lists the child of {name}`p`. -/
def ChildPromises.tasks [Inhabited α] (p : ChildPromises α) : ChildTasks α where
  stx := p.stx
  startPos? := p.startPos?
  stopPos? := p.stopPos?
  task := {
    stx? := some p.stx, task := p.snapshot.resultD default, cancelTk? := p.cancelTk
    -- A child with a tree of its own children leaves its range to that tree, as tactic blocks do.
    reportingRange := match p.inner? with
      | some _ => .skip
      | none => .ofOptionInheriting p.progressRange? }
  inner := p.inner?.map fun inner => {
    stx? := some p.stx, reportingRange := .ofOptionInheriting p.progressRange?
    task := inner.resultD default, cancelTk? := p.cancelTk }
  ownProgress := if p.inner?.isSome then delimiterRanges p.stx else #[]

/-- An old snapshot tree, with the syntax of the child that elaborated it. -/
abbrev OldTree := SyntaxGuarded (SnapshotTask DynamicSnapshot)

/--
The snapshot tree of the own children of the only child of {name}`old`, once {name}`old` is
finished, when {name}`old` is a {name}`CommandChildrenSnapshot` with one child that has such a tree.
That child's own snapshot is cancelled.

A top-level block that error recovery gave as a null node with one piece of recovered syntax ran
that piece as the only child of a {name}`CommandChildrenSnapshot`.
-/
def onlyChildTree? (old : OldTree) : BaseIO (Option OldTree) := do
  let some parent := (← IO.wait old.val.task).toTyped? CommandChildrenSnapshot | return none
  let #[child] := parent.children | return none
  let some inner := child.inner | return none
  child.task.cancelRec
  return some { stx := child.stx, val := inner }

/--
The snapshot of a child's own children that the child left unelaborated because it was interrupted.
It is the old tree that the child received, with the syntax of the child that elaborated that tree.
-/
public structure UnelaboratedChildren extends Snapshot where
  /-- The syntax of the child that elaborated {name}`UnelaboratedChildren.tree`. -/
  stx : Syntax
  /-- The old tree of the child's own children. -/
  tree : SnapshotTask DynamicSnapshot
deriving TypeName

public instance : ToSnapshotTree UnelaboratedChildren where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, #[← s.tree.transform]⟩

/--
The old tree {name}`old`, once it is finished, or the tree that it stands for when it is an
{name}`UnelaboratedChildren`. The result's syntax is that of the child that elaborated the tree.
-/
def elaboratedTree (old : OldTree) : BaseIO OldTree := do
  match (← IO.wait old.val.task).toTyped? UnelaboratedChildren with
  | some u => return { stx := u.stx, val := u.tree }
  | none => return old

/--
The old tree of a child sequence's own children that a bundle's old snapshot {name}`old` stands for,
once it is finished. It is {name}`elaboratedTree`, or the tree of {name}`onlyChildTree?` in it.
-/
def oldChildrenTree (old : OldTree) : BaseIO OldTree := do
  let old ← elaboratedTree old
  return (← onlyChildTree? old).getD old

/--
Resolves the promise {name}`inner` of a child's tree of its own children with an
{name}`UnelaboratedChildren` of the old tree {name}`t` once that tree is finished, so that the next
version can reuse the old tree's children. The function returns without waiting for the old tree.
-/
def passOnTree (inner : IO.Promise DynamicSnapshot) (t : OldTree) : BaseIO Unit :=
  discard <| BaseIO.mapTask (sync := true) (t := t.val.task) fun _ => do
    let t ← elaboratedTree t
    inner.resolve (.ofTyped ({ diagnostics := .empty, stx := t.stx, tree := t.val } :
      UnelaboratedChildren))

/--
Resolves the promise of a child's tree of its own children when the child's elaboration didn't
resolve it.

An {name}`interrupted` child passes on the old tree {name}`received?` with {name}`passOnTree`.
Otherwise the promise gets an empty tree, and the old tree is cancelled, since the child didn't use
it.
-/
def finishBundle (promises : ChildPromises α) (received? : Option OldTree) (interrupted : Bool) :
    BaseIO Unit := do
  let some inner := promises.inner? | return
  if ← inner.isResolved then return
  match received?, interrupted with
  | some t, true => passOnTree inner t
  | _, _ =>
    inner.resolve default
    if let some t := received? then t.val.cancelRec

/--
Arranges that the bundle of the child of {name}`promises` is finished with {name}`finishBundle` as an
interrupted child's once the child's cancellation token is set, and returns the action that finishes
it when the child ends.

The bundle is finished only once, by whichever of the two comes first. A child that is cancelled
before it resolves its own bundle thus passes on {name}`received?` without waiting for its
elaboration to end, also when the elaboration doesn't observe the cancellation.
-/
def finishBundleOnCancel (promises : ChildPromises α) (received? : Option OldTree) :
    BaseIO (Bool → BaseIO Unit) := do
  if promises.inner?.isNone then return fun _ => pure ()
  let pending ← IO.mkRef (some received?)
  promises.cancelTk.onSet do
    if let some r ← pending.swap none then finishBundle promises r true
  return fun interrupted => do
    if let some r ← pending.swap none then finishBundle promises r interrupted

/--
The old snapshot of the bundle {name}`snap`, whose promise is resolved, or {name}`none` when the
promise is the old tree passed on to the next version, as {name}`finishBundleOnCancel` describes.
-/
def oldUnlessPassedOn (snap : SnapshotBundle DynamicSnapshot) : BaseIO (Option OldTree) := do
  let passedOn := (← IO.wait snap.new.result?).any fun v =>
    (v.toTyped? UnelaboratedChildren).isSome
  return if passedOn then none else snap.old?

/--
Whether a child that ended with the exception {name}`ex?`, if any, was interrupted. It was when the
exception is an interrupt or when the child's cancellation token {name}`cancelTk` is set.
-/
def wasInterrupted (ex? : Option Exception) (cancelTk : IO.CancelToken) : BaseIO Bool := do
  return ex?.any (·.isInterrupt) || (← cancelTk.isSet)

/--
The bundle for the own children of the child of {name}`p`, whose old snapshot is
{name}`received?`.
-/
def ChildPromises.bundle? (p : ChildPromises α) (received? : Option OldTree) :
    Option (SnapshotBundle DynamicSnapshot) :=
  p.inner?.map ({ old? := received?, new := · })

/--
Resolves the promise of a reused child's tree of its own children with the old tree
{name}`received?`, once that tree is finished, or with an empty tree when there isn't one.
-/
def resolveReused (promises : ChildPromises α) (received? : Option OldTree) : BaseIO Unit := do
  let some inner := promises.inner? | return
  match received? with
  | some t => inner.resolve (← IO.wait (← elaboratedTree t).val.task)
  | none => inner.resolve default

/--
The task of {name}`CommandChildSnapshot.info` for the child {name}`key` with the info tree
{name}`tree`, the trailing whitespace {name}`trailing` and the holes {name}`lazyAssignment`. Its
leaf has the tree only when {name}`reportsInfo` is true.
-/
def childInfoTask (key : Syntax) (tree : InfoTree) (trailing : Substring.Raw)
    (lazyAssignment : PersistentHashMap MVarId (Task InfoTree)) (reportsInfo : Bool) :
    SnapshotTask SnapshotLeaf :=
  let task : Task SnapshotLeaf := if !reportsInfo then .pure { diagnostics := .empty } else
    let reported := ((withoutSnapshotInfo.go tree).getD tree).addTrailing trailing
    -- Most children don't have asynchronous elaboration tasks, so their tree is used as it is.
    let info := if lazyAssignment.isEmpty then .pure reported
      else Task.mapList (tasks := lazyAssignment.toList.map (·.2)) fun _ =>
        reported.substitute (lazyAssignment.map (·.get))
    info.map (sync := true) fun t => { diagnostics := .empty, infoTree? := some t }
  { stx? := key, reportingRange := .skip, task, cancelTk? := none }

/--
Elaborates the child {name}`c` or restores it from its old snapshot, resolves the child's promises,
and then rethrows an interrupt in the child.

The child's messages and logged snapshot tasks are moved to its snapshot, and the command's info
trees get the child's info tree with the current trailing whitespace and with its holes open. The
child's snapshot reports that tree too when {name}`CommandChild.reportsInfo` is true, and then the
snapshots of enclosing children leave it out. An elaborated child receives a bundle for its own
children whose old snapshot is {name}`received?`. The bundle is finished as
{name}`finishBundleOnCancel` describes. For a reused child, the promise of their tree is resolved
with {name}`received?`.
-/
def runChild (c : CommandChild) (promises : ChildPromises CommandChildSnapshot)
    (reused? : Option (CommandChildSnapshot × SavedCommandState)) (received? : Option OldTree) :
    CommandElabM Unit := do
  let reportsInfo := c.reportsInfo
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
      resolveReused promises received?
      promises.snapshot.resolve <| if old.reportsInfo == reportsInfo then old else
        { old with
          reportsInfo
          info := childInfoTask key old.tree old.trailing old.lazyAssignment reportsInfo }
      pure (old.tree.addTrailing trailing, none)
    | none =>
      -- The child runs with an empty map of asynchronous info trees, so that the map after it has
      -- exactly the child's entries. The command's entries are restored with the child's added.
      -- The child's entries don't get the trailing whitespace.
      let commandLazy := (← getInfoState).lazyAssignment
      modifyInfoState fun s => { s with lazyAssignment := {} }
      let startHeartbeats ← IO.getNumHeartbeats
      let finish ← finishBundleOnCancel promises received?
      let (interrupt?, lazyAssignment) ←
        try
          let interrupt? ← runChildAct c key promises.cancelTk (promises.bundle? received?)
          pure (interrupt?, (← getInfoState).lazyAssignment)
        finally
          modifyInfoState fun s => { s with
            lazyAssignment := s.lazyAssignment.foldl (init := commandLazy) fun acc k v =>
              acc.insert k v }
      let passedHeartbeats := (← IO.getNumHeartbeats) - startHeartbeats
      let interrupted ← wasInterrupted interrupt? promises.cancelTk
      finish interrupted
      let childMessages ← takeMessages
      let childTasks ← takeSnapshotTasks
      let childTrees ← getResetInfoTrees
      let tree ← childInfoTree childTrees
      let s ← get
      let state? := if interrupted then none
        else some { toState := { s with traceState := {}, infoState := {} }, passedHeartbeats }
      promises.snapshot.resolve {
        desc := c.desc
        diagnostics := ← Snapshot.Diagnostics.ofMessageLog childMessages
        stx := key, trailing, tree, lazyAssignment, state?, reportsInfo
        moreSnaps := childTasks
        info := childInfoTask key tree trailing lazyAssignment reportsInfo
      }
      pure (tree.addTrailing trailing, interrupt?)
  modify fun s => { s with messages, snapshotTasks := tasks }
  let tree := if reportsInfo then snapshotInfoGroup #[tree].toPArray' else tree
  modifyInfoState fun s => { s with trees := trees.push tree }
  -- The child's snapshot is resolved, so an interrupt can be rethrown.
  if let some ex := interrupt? then throw ex

/--
Resolves the promises of a child that didn't run with empty snapshots, and cancels the old child
{name}`old?` at its position with its tree of its own children.
-/
def resolveUnrun [Inhabited α] [ToSnapshotTree α] (promises : ChildPromises α)
    (old? : Option (ChildTasks α)) : BaseIO Unit := do
  if let some o := old? then
    o.task.cancelRec
    if let some t := o.inner then t.cancelRec
  if let some inner := promises.inner? then inner.resolve default
  promises.snapshot.resolve default

/-- Cancels the old children {name}`old` from the position {name}`start` on, with their own trees. -/
def cancelOldFrom [ToSnapshotTree α] (old : Array (ChildTasks α)) (start : Nat) : BaseIO Unit := do
  for o in old.extract start do
    o.task.cancelRec
    if let some t := o.inner then t.cancelRec

/--
The old child {name}`o`'s snapshot tree of its own children, with its syntax, when the child of
{name}`promises` has such a tree and starts at the old child's place.
-/
def oldTreeAtSamePlace? (opts : Options) (promises : ChildPromises α) (o : ChildTasks α) :
    Option OldTree :=
  if promises.inner?.isNone then none else o.inner.bind fun t =>
    if o.startPos?.isNone ||
        atSamePlace opts "start" o.startPos? promises.stx promises.startPos? then
      some { stx := o.stx, val := t }
    else none

/--
Passes on the old children to the next version, from position {name}`start` up to position
{name}`agreeing`, and returns the position of the first child whose promises are still unresolved.

Each child before position {name}`agreeing` gets its old child's snapshot once that is finished, and
setting the child's cancellation token cancels the old child. The child's tree of its own children
gets the old child's tree, as {name}`passOnTree` describes. The child at position {name}`agreeing`
gets only the tree, when it starts at the old child's place, and an empty snapshot.
-/
def passOnOld [Inhabited α] [ToSnapshotTree α] (opts : Options)
    (children : Array (γ × ChildPromises α)) (old : Array (ChildTasks α)) (start agreeing : Nat) :
    BaseIO Nat := do
  for i in start...agreeing do
    let (some (_, promises), some o) := (children[i]?, old[i]?) | continue
    discard <| BaseIO.mapTask (sync := true) (t := o.task.task) promises.snapshot.resolve
    promises.cancelTk.onSet o.task.cancelRec
    match promises.inner?, oldTreeAtSamePlace? opts promises o with
    | some inner, some t => passOnTree inner t
    | some inner, none => inner.resolve default
    | none, _ => if let some t := o.inner then t.cancelRec
  let (some (_, promises), some o) := (children[agreeing]?, old[agreeing]?) | return agreeing
  let (some inner, some t) := (promises.inner?, oldTreeAtSamePlace? opts promises o)
    | return agreeing
  passOnTree inner t
  promises.snapshot.resolve default
  return agreeing + 1

/--
Runs {name}`children` in order with {name}`run` and returns the results, and on every exit path
resolves the promises of the children that didn't run.

A child is reused only when it is among the first {name}`agreeing` children, every child before it
was reused, and {name}`reuse` returns a value for its old child in {name}`old`. The first child that
isn't reused receives the old child's snapshot tree of its own children when it starts at the old
child's place. Every other old snapshot that isn't reused is cancelled.

The old snapshot of a child among the first {name}`agreeing` children is awaited until it is
finished or the cancellation token of one of the children is set. A reused child then has its old
snapshot, which the next version can reuse in turn. When a token is set first, the old children are
passed on to the next version with {name}`passOnOld`, and the function throws the interrupt
exception.

No child after the first child that isn't reused gets old data, so the old children after that
child are cancelled as soon as that child is known, before that child runs. The child at position
{name}`agreeing` is never reused, so its old child and the old children after it are cancelled
before the first child runs. That old child's tree of its own children is cancelled only when the
child doesn't receive it.
-/
def runWithOldChildren [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] [MonadOptions m]
    [MonadError m] [Inhabited α] [ToSnapshotTree α]
    (children : Array (γ × ChildPromises α)) (old : Array (ChildTasks α)) (agreeing : Nat)
    (reuse : γ → α → m (Option ρ))
    (run : γ → ChildPromises α → Option ρ → Option OldTree → m β) : m (Array β) := do
  let opts ← getOptions
  let started ← (IO.mkRef 0 : BaseIO _)
  -- Resolved once the cancellation token of one of the children is set.
  let cancelled : IO.Promise Unit ← (IO.Promise.new : BaseIO _)
  if agreeing > 0 then
    for (_, promises) in children do
      (promises.cancelTk.onSet (cancelled.resolve ()) : BaseIO Unit)
  try
    (cancelOldFrom old (min (agreeing + 1) children.size) : BaseIO Unit)
    if agreeing < children.size then
      if let some o := old[agreeing]? then (o.task.cancelRec : BaseIO Unit)
    let mut reusing := true
    let mut results := #[]
    for (c, promises) in children, i in 0...children.size do
      let received := if reusing then old[i]?.bind (oldTreeAtSamePlace? opts promises) else none
      if received.isNone then
        if let some t := old[i]?.bind (·.inner) then (t.cancelRec : BaseIO Unit)
      let mut reused? := none
      if let some o := old[i]? then
        if reusing && i < agreeing then
          let some snap ← (waitUnlessResolved cancelled o.task.task : BaseIO _)
            | (started.set (← passOnOld opts children old i agreeing) : BaseIO Unit)
              throwInterruptException
          reused? ← reuse c snap
        if reused?.isNone then o.task.cancelRec
      if reusing && reused?.isNone then (cancelOldFrom old (i + 1) : BaseIO Unit)
      reusing := reusing && reused?.isSome
      (started.set (i + 1) : BaseIO Unit)
      results := results.push (← run c promises reused? received)
    return results
  finally
    let started ← (started.get : BaseIO _)
    for (_, promises) in children.extract started, i in started...children.size do
      (resolveUnrun promises old[i]? : BaseIO Unit)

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
    children := #[{ stx := old.stx, task := .finished (some old.stx) default, inner := old.val }] }
  return { snap with old? := some { old with val := .finished none (.ofTyped parent) } }

/--
Runs the children of a command in order and reports each through a snapshot of its own.

A child is reused when it is reusable, every child before it was reused, and the old child at its
position has the same syntax without trailing whitespace, starts and ends at the same places, and
wasn't interrupted or cancelled. An exception in a child is logged among its messages and the next
child runs, while an interrupt stops the sequence and is rethrown after every child's snapshot task
is finished.

The function resolves the promise of {name}`snap` before it waits for the old snapshot, so that the
next version never waits for this wait. It waits for the old snapshot of each child that it may
reuse until the snapshot is finished or a child is cancelled, and then passes the old children on
to the next version. It cancels the old children after the first child that isn't reused. The first
child that isn't reused receives the old tree of its own children. When that child is cancelled
before it resolves its own bundle, the next version receives that old tree in turn, without waiting
for the child to end. The child's own children then run without the old tree.

With {name}`wrapOld`, an old snapshot that isn't a
{name}`CommandChildrenSnapshot` is the tree of the own children of an old child at the first
position.
-/
public def runChildren (snap : SnapshotBundle DynamicSnapshot) (desc : String)
    (children : Array CommandChild) (wrapOld := false) : CommandElabM Unit := do
  let opts ← getOptions
  let fileMap ← getFileMap
  let children ← children.mapM fun c =>
    return (c, ← ChildPromises.new c.stx.unsetTrailing fileMap (← c.nonIncremental)
      c.progressRange?)
  snap.new.resolve (.ofTyped
    ({ desc, diagnostics := .empty, children := children.map (·.2.tasks) } :
      CommandChildrenSnapshot))
  let snap := { snap with old? := ← (← oldUnlessPassedOn snap).mapM (liftM <| elaboratedTree ·) }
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
  -- `addBlockCmd`, and the old command's last child, which finishes the document, is such a child.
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
  /-- The state after the child, without its info trees, traces and snapshot tasks. -/
  state : DocElabM.SavedState
  term : Term
  /-- Whether the child's errors were suppressed and whether it ended at a parse error. -/
  errorSettings : ChildErrorSettings
  /--
  The state of the directive's extraction after the child, when the child is a piece of extracted
  syntax or a step.
  -/
  local? : Option Dynamic := none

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
  They lack the trees that snapshots under the child report.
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
  /-- The context's {name}`DocElabContext.withoutModifyingEnv` with which the children ran. -/
  withoutModifyingEnv : Bool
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
Adds the messages {name}`child` of a child of a block that has a snapshot to the message log as
reported messages, after the log's reported messages.

The language server reports them only through the child's snapshot. They stay visible to checks
such as {name}`MessageLog.hasErrors`. The message kinds of {name}`child` are added to the log's.
-/
def addChildMessages (child : MessageLog) : DocElabM Unit := do
  let log ← Core.getMessageLog
  Core.setMessageLog { log with
    reported := child.reportedPlusUnreported.foldl (init := log.reported) (·.push ·)
    loggedKinds := log.loggedKinds ∪ child.loggedKinds }

/--
Runs {name}`act` with a message log that has no messages, and then appends what it logged to the
log from before, also when it throws an exception.

The log that {name}`act` starts with has the message kinds of the log from before.
-/
def withOwnMessageLog (act : DocElabM α) : DocElabM α := do
  let before ← Core.getMessageLog
  Core.setMessageLog { loggedKinds := before.loggedKinds }
  let result ← observingAll act
  Core.setMessageLog (before ++ (← Core.getMessageLog))
  match result with
  | .ok a => return a
  | .error ex => throw ex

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
The context's snapshot bundle, or {name}`none` when there is none or its promise is resolved. The
promise is resolved once the bundle's children have run, or once the child that owns the bundle is
cancelled.
-/
public def unusedBundle? : DocElabM (Option (SnapshotBundle DynamicSnapshot)) := do
  let some snap := (← readThe DocElabContext).snap? | return none
  if ← snap.new.isResolved then return none
  return some snap

/-- A child of a block, as run by {lit}`elabChildrenByPriority`. -/
structure BlockChild where
  /-- The child's syntax, with its trailing whitespace. -/
  stx : Syntax
  /-- Whether the child's elaboration errors are suppressed and whether it ends at a parse error. -/
  errorSettings : ChildErrorSettings
  /-- The child's index among the block's children in source order. -/
  index : Nat
  /--
  The range that the editor marks as in progress for the child, or {name}`none` for the range of the
  child's syntax.
  -/
  progressRange? : Option Syntax.Range := none

/-- A state that the children of a block change, which a child's snapshot saves. -/
structure LocalState where
  /-- The current state. -/
  save : DocElabM Dynamic
  /-- Sets the state to a saved one, or returns {lean}`false` when it has another type. -/
  restore : Dynamic → DocElabM Bool

/--
The children {name}`children` by descending {name}`priority` and in source order among equal
priorities. {name}`priority` runs on the children in source order, and the environment and the
message log are set back afterwards. Once the elaboration is cancelled, {name}`priority` doesn't
run on the next child, and an interrupt is thrown.
-/
def inPriorityOrder (children : Array BlockChild) (priority : Syntax → CallbackM Nat) :
    DocElabM (Array BlockChild) := do
  let prioritized ← CallbackM.runRestoringState <|
    children.mapM fun c => do
      CallbackM.checkInterrupted
      return (← priority c.stx, c)
  let sorted := prioritized.qsort fun (p, c) (p', c') => p > p' || (p == p' && c.index < c'.index)
  return sorted.map (·.2)

/-- The terms {name}`terms`, each with its child's index in source order, in source order. -/
def inSourceOrder (terms : Array (Nat × Term)) : Array Term :=
  terms.qsort (·.1 < ·.1) |>.map (·.2)

/--
Restores a reused child of a block from its old snapshot {name}`old`, and resolves the child's
promises with it. Returns the child's info trees with the current trailing whitespace
{name}`trailing`.

The state after the old child is restored, except for the message log. The message log gets the old
child's messages as reported messages, as {name}`addChildMessages` describes. The promise of the
child's tree of its own children is resolved with the old tree {name}`received?`.
-/
def restoreBlockChild (promises : ChildPromises BlockChildSnapshot) (old : BlockChildSnapshot)
    (result : BlockChildResult) (trailing : Substring.Raw) (received? : Option OldTree) :
    DocElabM (PersistentArray InfoTree) := do
  let log ← Core.getMessageLog
  result.state.restore
  Core.setMessageLog log
  addChildMessages old.diagnostics.msgLog
  modifyInfoState fun s => { s with
    lazyAssignment := old.lazyAssignment.foldl (init := s.lazyAssignment) fun acc k v =>
      acc.insert k v }
  resolveReused promises received?
  promises.snapshot.resolve old
  return old.trees.map (·.addTrailing trailing)

/--
Runs {name}`act`, and logs what it prints to standard output, and to standard error with
{option}`stderrAsMessages`, as one message at the start of {name}`ref`.
-/
def withOutputAsMessage (ref : Syntax) (act : DocElabM α) : DocElabM α := do
  let (output, result) ←
    IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get (← getOptions)) do
      observingAll act
  unless output.isEmpty do
    let ctx ← readThe Core.Context
    modifyThe Core.State fun s => { s with messages := s.messages.add {
      fileName := ctx.fileName, severity := .information, data := output
      pos := ctx.fileMap.toPosition (ref.getPos?.getD 0) } }
  match result with
  | .ok a => return a
  | .error ex => throw ex

/--
Elaborates {name}`child` with {name}`act`, and returns the term or the exception and the number of
heartbeats used.

The child runs with a bundle for its own children, whose old snapshot is {name}`received?`, and with
the cancellation token of {name}`promises`. Its traces and what it prints become messages, as
{name}`withOutputAsMessage` describes.
-/
def elabBlockChild (act : Syntax → DocElabM Term) (child : BlockChild)
    (promises : ChildPromises BlockChildSnapshot) (received? : Option OldTree) :
    DocElabM (Except Exception Term × Nat) := do
  let startHeartbeats ← IO.getNumHeartbeats
  let result ←
    withTheReader DocElabContext ({ · with snap? := promises.bundle? received? }) <|
    withChildErrorSettings child.errorSettings <|
    withTheReader Core.Context
      ({ · with ref := promises.stx, cancelTk? := some promises.cancelTk }) do
      let result ← observingAll (withOutputAsMessage promises.stx (act promises.stx))
      addTraceAsMessages
      return result
  return (result, (← IO.getNumHeartbeats) - startHeartbeats)

/--
The snapshot of an elaborated child of a block, and the child's info trees with the current
trailing whitespace {name}`trailing`.

The child's messages are the message log after the child, which started with no messages and with
the message kinds of {name}`before`. The snapshot keeps them with the kinds that the child logged.
The message log becomes {name}`before` with the child's messages added, as
{name}`addChildMessages` describes. The info trees of the child's asynchronous elaboration tasks are
the entries of the info state's {name}`InfoState.lazyAssignment`, which the child started with
empty. The snapshot saves the state after the child, with the local state {name}`local?` if there
is one, when {name}`result` is a term and the child wasn't cancelled.
-/
def blockChildSnapshot (child : BlockChild) (promises : ChildPromises BlockChildSnapshot)
    (trailing : Substring.Raw) (result : Except Exception Term) (passedHeartbeats : Nat)
    (before : MessageLog) (local? : Option LocalState) :
    DocElabM (BlockChildSnapshot × PersistentArray InfoTree) := do
  let log ← Core.getMessageLog
  let childMessages := { log with loggedKinds := log.loggedKinds \ before.loggedKinds }
  Core.setMessageLog before
  addChildMessages childMessages
  let childTasks ← Core.getAndEmptySnapshotTasks
  let s ← getInfoState
  let childTrees :=
    if s.assignment.isEmpty then s.trees else s.trees.map (·.substitute s.assignment)
  let lazyAssignment := s.lazyAssignment
  let withTrailing := childTrees.map (·.addTrailing trailing)
  let tree ← blockChildInfoTree (withoutSnapshotInfo withTrailing)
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
          errorSettings := child.errorSettings, local? := ← local?.mapM (·.save) })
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

The child starts with a message log that has no messages and has the block's message kinds. Its
messages and logged snapshot tasks are moved to its snapshot, and its messages are added to the
block's message log as reported messages. The child's info trees go to the block's info trees in a
group that the snapshots of the enclosing children leave out, since the child's snapshot reports
them.
-/
def runBlockChild (act : Syntax → DocElabM Term) (child : BlockChild)
    (promises : ChildPromises BlockChildSnapshot) (local? : Option LocalState)
    (reused? : Option (BlockChildSnapshot × BlockChildResult)) (received? : Option OldTree) :
    DocElabM Term := do
  let trailing := child.stx.getTrailing?.getD "".toRawSubstring
  let tasks ← Core.getAndEmptySnapshotTasks
  let trees ← getResetInfoTrees
  let traces := (← getTraceState).traces
  modifyTraceState fun s => { s with traces := {} }
  -- `childTrees` are the child's info trees with the current trailing whitespace.
  let restoreAround (childTrees : PersistentArray InfoTree) : DocElabM Unit := do
    modifyThe Core.State fun s => { s with snapshotTasks := tasks }
    modifyTraceState fun s => { s with traces := traces ++ s.traces }
    modifyInfoState fun s => { s with
      trees := if childTrees.isEmpty then trees else trees.push (snapshotInfoGroup childTrees) }
  if let some (old, result) := reused? then
    restoreAround (← restoreBlockChild promises old result trailing received?)
    return result.term
  let log ← Core.getMessageLog
  Core.setMessageLog { loggedKinds := log.loggedKinds }
  -- The child runs with an empty map of asynchronous info trees, so that the map after it has
  -- exactly the child's entries. The block's entries are restored with the child's added.
  let blockLazy := (← getInfoState).lazyAssignment
  modifyInfoState fun s => { s with lazyAssignment := {} }
  let finish ← finishBundleOnCancel promises received?
  let (result, snapshot, childTrees) ←
    try
      let (result, passedHeartbeats) ← elabBlockChild act child promises received?
      let ex? := match result with | .error ex => some ex | .ok _ => none
      finish (← wasInterrupted ex? promises.cancelTk)
      let (snapshot, childTrees) ← blockChildSnapshot child promises trailing result
        passedHeartbeats log local?
      pure (result, snapshot, childTrees)
    finally
      modifyInfoState fun s => { s with
        lazyAssignment := s.lazyAssignment.foldl (init := blockLazy) fun acc k v =>
          acc.insert k v }
  promises.snapshot.resolve snapshot
  restoreAround childTrees
  match result with
  | .ok term => return term
  | .error ex => throw ex

/-- A child of a block with its elaboration, as {lit}`runChildrenInOrder` runs it. -/
structure OrderedChild where
  child : BlockChild
  /-- Whether the child runs without a snapshot bundle for its own children. -/
  nonIncremental : Bool
  /--
  Elaborates the child, given its syntax and the terms of the children that were elaborated before
  it.
  -/
  act : Syntax → Array Term → DocElabM Term

/--
Elaborates the children {name}`children` of a block in their order, and returns their terms in that
order. With an unused snapshot bundle in the context, the children are reused as
{lit}`elabChildrenByPriority` describes.

A reused child doesn't run its action, and the state after its earlier run is restored, with the
local state {name}`local?` if there is one. A child's {name}`PartElabM.State.blockHasMissing` says
whether its syntax contains {name}`Syntax.missing`.
-/
def runChildrenInOrder (children : Array OrderedChild) (local? : Option LocalState := none) :
    DocElabM (Array Term) := do
  let children := children.map fun c => { c with
    act := fun stx before =>
      withTheReader PartElabM.State ({ · with blockHasMissing := stx.hasMissing })
        (c.act stx before) }
  let snap? ← unusedBundle?
  withTheReader DocElabContext ({ · with snap? := none }) do
  let sequence ← nextChildSequence
  let cancelTk? := (← readThe Core.Context).cancelTk?
  let some snap := snap?
    | let mut terms := #[]
      for { child := c, act, .. } in children do
        -- As with a bundle, child expanders are passed their syntax without trailing whitespace.
        let stx := c.stx.unsetTrailing
        terms := terms.push (← withChildDelayedHighlightNames sequence terms.size <|
          withOwnMessageLog <|
            withChildErrorSettings c.errorSettings (withOutputAsMessage stx (act stx terms)))
      return terms
  let opts ← getOptions
  let { candidate?, withoutModifyingEnv, .. } ← readThe DocElabContext
  let fileMap ← getFileMap
  let children ← children.mapM fun c => do
    let promises ← ChildPromises.new c.child.stx.unsetTrailing fileMap c.nonIncremental
      c.child.progressRange?
    return ((c.child, c.act), promises)
  snap.new.resolve (.ofTyped ({
      desc := "children", diagnostics := .empty, children := children.map (·.2.tasks), candidate?
      withoutModifyingEnv
    } : BlockChildrenSnapshot))
  -- A cancellation of the block reaches the children's tokens through the resolved snapshot. A
  -- cancellation between the check above and the resolution sets them here.
  if let some tk := cancelTk? then
    if ← tk.isSet then children.forM (·.2.cancelTk.set)
  let old? ← (← oldUnlessPassedOn snap).mapM (liftM <| oldChildrenTree ·)
  -- Children that ran outside of any candidate aren't reused.
  let sameCandidate? := old?.bind (·.val.get.toTyped? BlockChildrenSnapshot) |>.filter fun old =>
    candidate?.isSome && old.candidate? == candidate?
  let oldParent? := sameCandidate?.filter (·.withoutModifyingEnv == withoutModifyingEnv)
  if let some old := old? then
    if oldParent?.isNone then
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln <| if sameCandidate?.isNone then
            s!"reuse stopped: the old block has no child snapshots of the same candidate at \
              {old.stx}"
          else
            s!"reuse stopped: the old children ran with withoutModifyingEnv \
              {!withoutModifyingEnv} at {old.stx}"
      old.val.cancelRec
  let old := oldParent?.map (·.children) |>.getD #[]
  let agree (old : ChildTasks BlockChildSnapshot) (c : _ × ChildPromises BlockChildSnapshot) :=
    old.agrees opts c.2
  -- With `trace.Elab.reuse`, the comparison prints where the syntax differs, and the output becomes
  -- a message at the first child that disagrees.
  let (output, agreeing) ← match oldParent? with
    | none => pure ("", 0)
    | some _ => IO.FS.withIsolatedStreams do return agreeingPrefix agree old children
  unless output.isEmpty do
    if let some ((c, _), _) := children[agreeing]? then logInfoAt c.stx output
  -- A child among the first `agreeing` is reused when the children before it were reused, its old
  -- child returned a term, its error settings equal the old child's, and its local state is
  -- restored.
  let reuse (c : BlockChild × _) (old : BlockChildSnapshot) := do
    let c := c.1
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
    -- The local state is set here, before the child runs, since the child is reused from here on.
    let restored ← match local?, result.local? with
      | some l, some saved => l.restore saved
      | none, none => pure true
      | _, _ => pure false
    unless restored do
      if opts.getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old child has another local state at {old.stx}"
      return none
    return some (old, result)
  let terms ← IO.mkRef #[]
  discard <| runWithOldChildren children old agreeing reuse
    fun (c, act) promises reused? received? => do
      let before ← terms.get
      let term ← withChildDelayedHighlightNames sequence before.size <|
        runBlockChild (act · before) c promises local? reused? received?
      terms.modify (·.push term)
  terms.get

/--
Elaborates the children of a block with {name}`act` by descending {name}`priority` and in source
order among equal priorities, as {lit}`elabChildrenByPriority` describes. Returns the children and
their terms in the order of elaboration.

{name}`act` receives a child's syntax, the terms of the children that were elaborated before it, and
a function that says whether the elaboration errors of the child at a place in the order of
elaboration are suppressed. A reused child doesn't run {name}`act`, and the state after its earlier
run is restored.
-/
def runChildrenByPriority (children : Array Syntax)
    (act : Syntax → Array Term → (Nat → Bool) → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool) (priority : Syntax → CallbackM Nat) :
    DocElabM (Array BlockChild × Array Term) := do
  let children ← children.mapIdxM fun i stx => do
    return {
      stx, errorSettings := ← childErrorSettings stx (i + 1 == children.size), index := i
      : BlockChild }
  let children ← withTheReader DocElabContext ({ · with snap? := none }) do
    let children ← inPriorityOrder children priority
    let suppressed (place : Nat) := children[place]?.any (·.errorSettings.suppressElabErrors)
    children.mapM fun c => return {
      child := c, nonIncremental := ← nonIncremental c.stx, act := (act · · suppressed) }
  if let some tk := (← readThe Core.Context).cancelTk? then
    if ← tk.isSet then throwInterruptException
  return (children.map (·.child), ← runChildrenInOrder children)

/--
Elaborates the children of a block with {name}`act` by descending {name}`priority` and in source
order among equal priorities, and returns their terms in source order. A child's exception is
rethrown.

{name}`priority` runs on every child in source order before the first child is elaborated.
{name}`act` receives a child's syntax and its place in the order of elaboration, counted from 0.
Each child runs on its syntax without trailing whitespace, and what it prints becomes a message at
its start, as {name}`withOutputAsMessage` describes. The child's
{name}`PartElabM.State.blockHasMissing` says whether that syntax contains {name}`Syntax.missing`.
Each child runs with names of delayed highlights of its own, which depend on the child's place
and on the child sequence that this call starts, as {name}`withChildDelayedHighlightNames`
describes.

Each child starts with a message log that has no messages and has the block's message kinds, so it
doesn't see the messages of the block or of the children elaborated earlier. After a child,
elaborated or reused, the block's message log has the child's messages added. They are reported
messages when the child has a snapshot of its own.

With an unused snapshot bundle in the context, each child is reported through a snapshot of its own,
with a bundle for the child's own children unless {name}`nonIncremental` is true. The children are
reused along the order of elaboration, when they were run by the same candidate
({name}`DocElabContext.candidate?`) with the same {name}`DocElabContext.withoutModifyingEnv`. A
child is reused when every child before it in that order was reused, its syntax is that of the old
child at its place in that order, and it starts and ends on the old child's lines and columns. The
caller must make sure that the children's elaboration depends on nothing that the caller computed
before them, apart from syntax compared with {lit}`withNarrowedReuse`.

The bundle's promise is resolved before the function waits for the bundle's old snapshot. The
function waits for the old snapshots of the children that it may reuse until they are finished or
a child is cancelled, and then passes the old children on to the next version. It cancels the old
children after the first child that isn't reused. That child receives the old tree of its own
children. When it is interrupted before it resolves its own bundle, the next version receives that
old tree in turn. The child's own children then run without the old tree.

When the function is cancelled before or during the calls of {name}`priority`, it throws an
interrupt before any child runs, and {name}`priority` doesn't run on the children after the
cancellation. The block then leaves the old tree that it received to the next version.

An expander that rejects its block throws {name}`throwUnsupportedSyntax` before it calls this
function, as {name}`tryCandidates` describes.
-/
public def elabChildrenByPriority (children : Array Syntax) (act : Syntax → Nat → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → CallbackM Nat := fun _ => pure 0) : DocElabM (Array Term) := do
  let (children, terms) ←
    runChildrenByPriority children (fun stx before _ => act stx before.size) nonIncremental priority
  return inSourceOrder (children.zipWith (fun c t => (c.index, t)) terms)

/-! # Chunks of the Children of a Block -/

/--
The number of consecutive children, or of consecutive chunks of one level, that a chunk of the
children of a block contains.
-/
def childChunkSize : Nat := 64

/--
What names, compiles and refers to the chunks of the children of one block.

A chunk of level 0 contains 64 consecutive children in the order of elaboration. A chunk of a higher
level contains 64 consecutive chunks of the level below. Each chunk is a definition of a function
from the document reconstruction data to the array of its children's terms.
-/
structure ChildDefinitions where
  /-- The prefix of the names of the chunks. -/
  «prefix» : Name
  /-- The document reconstruction placeholder, which is the parameter of every chunk. -/
  placeholder : Ident
  /-- The type of the children's terms. -/
  elemType : Term
  /-- The document's genre. -/
  genre : Term

/-- The name of the chunk number {name}`k` of level {name}`level` under {name}`pre`. -/
def childDefinitionName (pre : Name) (level k : Nat) : Name :=
  ((pre ++ `children).num level).num k

/-- The name of the chunk number {name}`k` of level {name}`level`. -/
def ChildDefinitions.defName (d : ChildDefinitions) (level k : Nat) : Name :=
  childDefinitionName d.prefix level k

/-- The prefix of the names of the chunks of the children of the child at {name}`place`. -/
def ChildDefinitions.prefixOfChild (d : ChildDefinitions) (place : Nat) : Name :=
  (d.prefix ++ `child).num place

/-- The term of the array of the chunk number {name}`k` of level {name}`level`. -/
def ChildDefinitions.ref (d : ChildDefinitions) (level k : Nat) : DocElabM Term :=
  ``($(mkCIdent (d.defName level k)) $(d.placeholder))

/-- The term of the concatenation of the arrays {name}`arrays`. -/
def ChildDefinitions.flatten (d : ChildDefinitions) (arrays : Array Term) : DocElabM Term :=
  if h : arrays.size = 1 then return arrays[0]
  else ``(Array.flatten (#[$arrays,*] : Array (Array $(d.elemType))))

/--
Runs {name}`act`, which elaborates children's terms, and adds to each of its unknown-identifier
errors that a child's term can't refer to a local variable that its parent's term binds. An error
that has this note already doesn't get it again.
-/
def withChildTermNote [Monad m] [MonadExcept Exception m] [MonadFinally m]
    [MonadStateOf Core.State m] (act : m α) : m α := do
  let tag := `Verso.Doc.Elab.Incremental.childTermNote
  let note := .tagged tag
    m!"\n\nA child's term can't refer to a local variable that its parent's term binds."
  let withNote (msg : MessageData) :=
    if msg.hasTag (· == tag) || !msg.hasTag (· == unknownIdentifierMessageTag) then msg
    else msg ++ note
  let before := (← getThe Core.State).messages.unreported.size
  try act
  catch
    | .error ref msg => throw (.error ref (withNote msg))
    | ex => throw ex
  finally
    modifyThe Core.State fun s => { s with messages := { s.messages with
      unreported := (List.range' before (s.messages.unreported.size - before)).foldl
        (init := s.messages.unreported) fun msgs i =>
          msgs.modify i fun m =>
            if m.severity == .error then { m with data := withNote m.data } else m } }

/--
{lit}`child_array% [p] using [x₁ x₂] T xs` is the array {lit}`xs` of children's terms of type
{lit}`Array T`. Its only local variables are the document reconstruction placeholder {lit}`p`, which
is optional, and the variables {lit}`x₁ x₂` that a {lit}`let` around it binds.
-/
scoped syntax (name := childArray)
  "child_array% " ("[" ident "] ")? "using " "[" ident* "] " term:max ppSpace term:max : term

open Meta Term in
/--
Elaborates {lit}`child_array% [p] using [x₁ x₂] T xs` in a local context that contains only the
document reconstruction placeholder {lit}`p` and the {lit}`let` declarations of {lit}`x₁ x₂`. Each
{lit}`xᵢ` that isn't a {lit}`let` variable in scope is an error.

The array's expected type is {lit}`Array T`. Postponed problems of {lit}`xs` are solved before it
returns. Its unknown-identifier errors say that a child's term can't refer to a local variable that
its parent's term binds.
-/
public def elabChildArraySyntax : TermElab := fun stx _ => do
  let `(child_array% $[[$placeholder?]]? using [$lets*] $elemType $array) := stx
    | throwUnsupportedSyntax
  let lctx ← match placeholder? with
    | some placeholder =>
      let some param := (← getLCtx).findFromUserName? placeholder.getId
        | throwErrorAt placeholder "The children's terms are elaborated outside of the scope of \
            the document reconstruction placeholder `{placeholder}`"
      pure <| ({} : LocalContext).mkLocalDecl param.fvarId param.userName param.type
        param.binderInfo
    | none => pure {}
  let lctx ← lets.foldlM (init := lctx) fun lctx x => do
    let some (.ldecl _ fvarId userName type value nondep kind) :=
        (← getLCtx).findFromUserName? x.getId
      | throwErrorAt x "The children's terms are elaborated outside of the scope of a `let` that \
          binds `{x}`"
    pure <| lctx.mkLetDecl fvarId userName type value nondep kind
  withChildTermNote <| withLCtx lctx #[] <| withSynthesize do
    elabTermEnsuringType array (← elabType (← `(Array $elemType)))

/--
The term of the array of the children's terms {name}`terms`. The context's document reconstruction
placeholder and {name}`DocElabContext.childLetVariables` are the terms' only local variables, as
{lit}`child_array%` describes.
-/
def childArrayTerm (elemType : Term) (terms : Array Term) : DocElabM Term := do
  let ctx ← readThe DocElabContext
  let lets := ctx.childLetVariables
  match ctx.docReconstructionPlaceholder with
  | some placeholder => `(child_array% [$placeholder] using [$lets*] $elemType #[$terms,*])
  | none => `(child_array% using [$lets*] $elemType #[$terms,*])

/--
Compiles the chunk {name}`name` of {name}`size` children whose value is the array {name}`array`,
with elaboration errors suppressed when {name}`suppressElabErrors` is true. An unknown-identifier
error of the compilation says that a child's term can't refer to a local variable of its parent's
term.

When {name}`array` has errors, they are logged, and the elaboration of the block's other children
continues. The chunk's value then has {name}`size` elements, each the {name}`default` value of the
children's type, so that the other children keep their places.
-/
def ChildDefinitions.compile (d : ChildDefinitions) (name : Name) (size : Nat) (array : Term)
    (suppressElabErrors : Bool) : DocElabM Unit := do
  let type ← ``(DocReconstruction $(d.genre) → Array $(d.elemType))
  let compiled ← withChildTermNote <|
      withTheReader Core.Context ({ · with suppressElabErrors }) do
    try
      compileDefinition type name (← `(fun $(d.placeholder) => $array)) (skipIfErrors := true)
        (bodyThreshold := Chunks.definitionBodyThreshold)
    catch ex =>
      if ex.isInterrupt then throw ex
      logException ex
      pure false
  unless compiled do
    discard <| compileDefinition type name (← `(fun _ => Array.replicate $(quote size) default))

/--
Compiles the chunks that the child with the term {name}`term` completes. The terms
{name}`before` are those of the children before it in the order of elaboration.

A chunk is compiled with elaboration errors suppressed when {name}`suppressed` is true for one of
the places of its children in the order of elaboration.
-/
def ChildDefinitions.compileCompleted (d : ChildDefinitions) (before : Array Term) (term : Term)
    (suppressed : Nat → Bool) : DocElabM Unit := do
  let place := before.size
  unless (place + 1) % childChunkSize == 0 do return
  let k := place / childChunkSize
  let elems := (before.extract (place + 1 - childChunkSize)).push term
  let anySuppressed (size k : Nat) := (List.range' (k * size) size).any suppressed
  d.compile (d.defName 0 k) childChunkSize (← childArrayTerm d.elemType elems)
    (anySuppressed childChunkSize k)
  let mut level := 1
  let mut size := childChunkSize * childChunkSize
  let mut completed := k
  while (completed + 1) % childChunkSize == 0 do
    let k := completed / childChunkSize
    let refs ← (List.range childChunkSize).toArray.mapM fun i =>
      d.ref (level - 1) (k * childChunkSize + i)
    d.compile (d.defName level k) size (← d.flatten refs) (anySuppressed size k)
    completed := k
    level := level + 1
    size := size * childChunkSize

/--
The term of the array of the children's terms {name}`terms`, which are in the order of elaboration.
The term refers to every complete chunk and contains the terms of the children after them.
-/
def ChildDefinitions.arrayTerm (d : ChildDefinitions) (terms : Array Term) : DocElabM Term := do
  let levelZero := terms.size / childChunkSize
  -- The number of complete chunks of each level, from level 0.
  let mut counts := #[]
  let mut count := levelZero
  while count > 0 do
    counts := counts.push count
    count := count / childChunkSize
  -- The chunks of each level that the level above doesn't contain, from the top.
  let mut refs := #[]
  let mut contained := 0
  for (complete, level) in counts.zipIdx.reverse do
    let first := contained * childChunkSize
    refs := refs ++ (← (List.range' first (complete - first)).toArray.mapM (d.ref level))
    contained := complete
  let rest := terms.extract (levelZero * childChunkSize)
  if refs.isEmpty then childArrayTerm d.elemType rest
  else if rest.isEmpty then d.flatten refs
  else d.flatten (refs.push (← childArrayTerm d.elemType rest))

/--
The concatenation of the slices of {name}`xs` that {name}`runs` lists. {name}`runs` consists of
decimal numbers separated by spaces, and each two consecutive numbers are the start and the stop of
a slice.

The terms that Verso generates for the children of blocks use this function, and it isn't part of
the API for authors of extensions.
-/
public def extractRuns (xs : Array α) (runs : String) : Array α :=
  go ((runs.splitOn " ").filterMap String.toNat?) #[]
where
  go : List Nat → Array α → Array α
    | start :: stop :: more, acc => go more (acc ++ xs.extract start stop)
    | _, acc => acc

/--
Reorders the term {name}`array` into the source order of {name}`children`. The array has an element
for each child in the order of elaboration.

The size of the resulting term doesn't depend on the number of children.
-/
def inSourceOrderTerm (children : Array BlockChild) (array : Term) : DocElabM Term := do
  let places := (children.zipIdx.qsort (·.1.index < ·.1.index)).map (·.2)
  if places.zipIdx.all fun (place, i) => place == i then return array
  -- The source order is a sequence of runs of consecutive places.
  let mut runs : Array (Nat × Nat) := #[]
  for place in places do
    runs := match runs.back? with
      | some (start, stop) => if stop == place then runs.pop.push (start, stop + 1)
        else runs.push (place, place + 1)
      | none => runs.push (place, place + 1)
  let text := " ".intercalate <|
    runs.toList.flatMap fun (start, stop) => [toString start, toString stop]
  ``(extractRuns $array $(quote text))

/--
The chunks of the children of a block whose terms have the type {name}`elemType`, or {name}`none`
when the children don't have chunks.

The names are under the context's {name}`DocElabContext.childDefinitionPrefix`, extended when
needed so that they differ from those of the definitions that the environment has already.
-/
def childDefinitions? (elemType : Term) : DocElabM (Option ChildDefinitions) := do
  let ctx ← readThe DocElabContext
  if ctx.childDefinitionPrefix.isAnonymous then return none
  let some placeholder := ctx.docReconstructionPlaceholder
    | throwError "The children of a block have chunks only in a block's definition, which has a \
        document reconstruction placeholder"
  let env ← getEnv
  let mut «prefix» := ctx.childDefinitionPrefix
  let mut n := 0
  while env.contains (childDefinitionName «prefix» 0 0) do
    n := n + 1
    «prefix» := (ctx.childDefinitionPrefix ++ `next).num n
  return some { «prefix», placeholder, elemType, genre := ⟨ctx.genreSyntax⟩ }

/--
Elaborates the children of a block as {name}`elabChildrenByPriority` does, and returns the term of
the array of their terms in source order. {name}`elemType` is the type of the terms, and it has an
{name}`Inhabited` instance.

In a top-level block of a document, every 64 consecutive children in the order of elaboration are
compiled as a chunk, which the array refers to. A chunk is compiled with elaboration errors
suppressed when the errors of one of its children are suppressed. A chunk that fails to compile has
the {name}`default` value of {name}`elemType` for each of its children. An edit keeps a chunk when
it reuses all of the chunk's children. The only local variables of the children's terms are the
document reconstruction placeholder and {name}`DocElabContext.childLetVariables`, so a child's term
can't refer to another local variable that its parent's term binds.
-/
public def elabChildArray (children : Array Syntax) (act : Syntax → Nat → DocElabM Term)
    (elemType : Term) (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → CallbackM Nat := fun _ => pure 0) : DocElabM Term := do
  let some defs ← childDefinitions? elemType
    | childArrayTerm elemType (← elabChildrenByPriority children act nonIncremental priority)
  let (children, terms) ← runChildrenByPriority children (nonIncremental := nonIncremental)
    (priority := priority) fun stx before suppressed => do
      let term ← withTheReader DocElabContext
        ({ · with childDefinitionPrefix := defs.prefixOfChild before.size }) (act stx before.size)
      defs.compileCompleted before term suppressed
      return term
  inSourceOrderTerm children (← defs.arrayTerm terms)

/--
Runs {name}`act` with the context's bundle, whose old snapshot is used only when {name}`outer`
selects the same syntax from {name}`stx` and from the old block or item that elaborated it. An old
snapshot that isn't used is cancelled.

{name}`stx` is the syntax of a block or item that runs children, and {name}`outer` selects the part
of {name}`stx` outside of those children that the block or item may elaborate before them.
{name}`outer` returns {name}`none` for syntax of another shape, and the old snapshot of such a
block or item isn't used.

The comparison is made at once with the syntax of the bundle's old snapshot. Only when that differs
does the function wait for the old snapshot. The old block or item has been cancelled by then. When
it was cancelled before its children, its snapshot is the tree that it received, as
{name}`finishBundleOnCancel` describes, so the wait doesn't depend on the old block or item ending.
An old top-level block that error recovery gave as one
piece of recovered syntax is then compared through that piece.

An old snapshot that an interrupted child left as {name}`UnelaboratedChildren` is compared with the
syntax of the child that elaborated its tree. When the comparison at once agrees, this second
comparison is made once the old snapshot is finished, without delaying {name}`act`.
-/
public def withNarrowedReuse (outer : Syntax → Option Syntax) (stx : Syntax) (act : DocElabM α) :
    DocElabM α := do
  let some snap := (← readThe DocElabContext).snap? | act
  let some old := snap.old? | act
  let opts ← getOptions
  let agrees (oldStx : Syntax) := match outer stx, outer oldStx with
    | some new, some old => new.eqWithInfoAndTraceReuse opts old
    | _, _ => false
  let withOld (old : OldTree) :=
    withTheReader DocElabContext ({ · with snap? := some { snap with old? := some old } }) act
  if agrees old.stx then
    let task ← BaseIO.bindTask (sync := true) old.val.task fun v => do
      let some u := v.toTyped? UnelaboratedChildren | return .pure v
      if agrees u.stx then return u.tree.task
      u.tree.cancelRec
      return .pure default
    return ← withOld { old with val := { old.val with task } }
  let old ← elaboratedTree old
  if agrees old.stx then return ← withOld old
  let old? ← match ← onlyChildTree? old with
    | some piece => pure (if agrees piece.stx then some piece else none)
    | none => pure none
  if old?.isNone then old.val.cancelRec
  withTheReader DocElabContext ({ · with snap? := some { snap with old? } }) act

/-! # Code Blocks -/

/-- The snapshot of a code block that an expander with the attribute {lit}`incremental` elaborated. -/
structure CodeBlockSnapshot extends Snapshot where
  /-- The syntax that the expander elaborated. -/
  stx : Syntax
  /-- The declaration name of the expander, if it ran as a candidate. -/
  candidate? : Option Name
  /--
  The expander's own snapshot, which is an empty leaf when the expander's start threw an exception
  or an interrupt.
  -/
  data : SnapshotTask DynamicSnapshot
deriving TypeName

instance : ToSnapshotTree CodeBlockSnapshot where
  toSnapshotTreeM s := return ⟨← s.toSnapshot.transform, #[← s.data.transform]⟩

/--
Runs {name}`start` with the data of the code block's previous snapshot, when it may be used, and
makes the data returned by {name}`start` the code block's snapshot. Returns that data, and whether
the language server reports it.

The old data may be used when the code block is the first child of its parent that isn't reused, the
same expander elaborated it, and the code block's opening line is unchanged. Otherwise {name}`start`
receives {name}`none`, and the old snapshot is cancelled. When the code block is cancelled before it
resolves its snapshot, {name}`start` receives {name}`none`, and the next version receives the old
snapshot. Without a snapshot bundle, {name}`start` receives {name}`none` and the language server
doesn't report its data. Setting the context's
cancellation token then cancels the snapshot tree of the data until the tree's tasks are finished.

The code block's snapshot is resolved before the function waits for the old snapshot. The next
version reads the data once {name}`start` returns, so {name}`start` returns data whose tasks the
expander's further work finishes. {name}`start` should check for an interrupt during long work,
because the next version waits until it returns. When {name}`start` throws an exception or an
interrupt, the old snapshot is cancelled. An expander calls this function at most once, and only when it has the
attribute {lit}`incremental`.
-/
public def withCodeBlockSnapshot [TypeName α] [ToSnapshotTree α] (start : Option α → DocElabM α) :
    DocElabM (α × Bool) := do
  let some snap ← unusedBundle? | do
    let d ← start none
    if let some tk := (← readThe Core.Context).cancelTk? then
      -- The tree is dropped once its tasks are finished.
      let pending ← IO.mkRef (some (toSnapshotTree d))
      tk.onSet do
        if let some tree ← pending.get then tree.children.forM (·.cancelRec)
      discard <| BaseIO.mapTask (sync := true) (t := ← (toSnapshotTree d).waitAll) fun _ =>
        pending.set none
    return (d, false)
  withTheReader DocElabContext ({ · with snap? := none }) do
  let candidate? := (← readThe DocElabContext).candidate?
  let data ← IO.Promise.new
  let empty : DynamicSnapshot := .ofTyped ({ diagnostics := .empty } : SnapshotLeaf)
  snap.new.resolve (.ofTyped ({
      diagnostics := .empty, stx := ← getRef, candidate?
      data := { stx? := some (← getRef), task := data.resultD empty, cancelTk? := none }
    } : CodeBlockSnapshot))
  let old? ← (← oldUnlessPassedOn snap).mapM (liftM <| oldChildrenTree ·)
  let oldBlock? := old?.bind (·.val.get.toTyped? CodeBlockSnapshot)
    |>.filter (fun old => candidate?.isSome && old.candidate? == candidate?)
  let oldData? ← oldBlock?.bindM fun old => return (← IO.wait old.data.task).toTyped? α
  if let some old := old? then
    if oldData?.isNone then
      if (← getOptions).getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old code block has no snapshot of the same expander at \
          {old.stx}"
      old.val.cancelRec
  let started ← IO.mkRef false
  try
    let d ← start oldData?
    started.set true
    data.resolve (.ofTyped d)
    return (d, true)
  finally
    data.resolve empty
    -- The old snapshot isn't used once `start` has thrown an exception or an interrupt.
    unless ← started.get do
      if let some old := old? then old.val.cancelRec
