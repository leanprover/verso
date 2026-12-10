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
from its old snapshot, only when its syntax and the line and column of its start are unchanged since
the previous elaboration and every child before it was reused. The first child that isn't reused
receives the old snapshot tree of its own children, so that reuse continues among them, also when
the old child's elaboration was interrupted before it reached those children.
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

/-!
# Trees That a Version Passes On

A child's promise for the snapshot tree of its own children is resolved once, by the child or by the
child's next version. The child resolves the promise with its own tree when the child starts its
children ({lit}`claim`). The next version resolves the promise with a {lit}`PassOnMarker` when
the next version takes the tree over ({lit}`ChildrenTree.takeOver`), and then uses the tree that
the child received in its place. A child that finds the marker in its promise throws an interrupt and
doesn't elaborate any child. A child that is interrupted before it uses its tree, or cancelled while
it takes over its own received tree, resolves its promise with the marker itself.
-/

/-- The snapshot tree of a child's own children, as the next version of the child receives it. -/
public structure ChildrenTree where
  /-- The child's syntax without trailing whitespace. -/
  stx : Syntax
  /--
  The line and column of the child's start in the version of the document in which it was
  elaborated, or {name}`none` for the snapshot tree of a command, which doesn't record it.
  -/
  startPos? : Option Position := none
  /-- The snapshot task of the tree. -/
  task : SnapshotTask DynamicSnapshot
  /--
  The promise of the tree and a cell with the tree that its child received, through which a reader
  takes the tree over before the child uses it. It is {name}`none` when a reader only waits for the
  tree.

  The cell holds the received tree, as a {lit}`ChildrenTree` in a {name}`Dynamic`, only until the
  promise is resolved, so that a finished snapshot doesn't keep earlier versions of the tree.
  -/
  takeOver? : Option (IO.Promise DynamicSnapshot × IO.Ref (Task (Option Dynamic))) := none
deriving TypeName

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
  inner : Option ChildrenTree := none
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
    let inner ← c.inner.mapM (·.task.transform)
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
  bundle's old snapshot stands for the old child's snapshot tree of its own children, which
  {lit}`takeOverOld` takes over.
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
  received : IO.Promise (Option ChildrenTree)
  /--
  The cell of {name}`ChildrenTree.takeOver?` in the child's snapshot tree of its own children. It
  holds the tree that the child received until {name}`ChildPromises.inner?` is resolved.
  -/
  receivedCell : IO.Ref (Task (Option Dynamic))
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
  let received ← IO.Promise.new
  let receivedCell ← IO.mkRef <| (received.resultD none).map (sync := true) (·.map Dynamic.mk)
  let inner? ← if nonIncremental then pure none else some <$> IO.Promise.new
  if let some inner := inner? then
    BaseIO.chainTask (sync := true) inner.result? fun _ => receivedCell.set (.pure none)
  return {
    stx, startPos? := stx.getPos?.map fileMap.toPosition, snapshot := ← IO.Promise.new
    progressRange? := progressRange? <|> stx.getRange? (canonicalOnly := true)
    cancelTk := ← IO.CancelToken.new, received, receivedCell, inner? }

/-- The old snapshot tree that the child of {name}`p` received for its own children. -/
def ChildPromises.receivedTree (p : ChildPromises α) : BaseIO (Option ChildrenTree) :=
  IO.wait (p.received.resultD none)

/--
Whether the old start {name}`old` and the new start {name}`new` of {name}`stx` are the same line and
column. With {option}`trace.Elab.reuse`, a difference is printed.
-/
def startsAtSamePlace (opts : Options) (old : Option Position) (stx : Syntax)
    (new : Option Position) : Bool :=
  if old == new then true
  else if opts.getBool `trace.Elab.reuse then
    dbg_trace s!"reuse stopped: the child moved from line {old.map (·.line)}, column \
      {old.map (·.column)} to line {new.map (·.line)}, column {new.map (·.column)} at {stx}"; false
  else false

/--
Whether the old child {name}`old` has the syntax of the new child {name}`new`, positions included,
and starts on the same line and column. With {option}`trace.Elab.reuse`, a difference is printed.
-/
def ChildTasks.agrees (opts : Options) (old : ChildTasks α) (new : ChildPromises β) : Bool :=
  old.stx.eqWithInfoAndTraceReuse opts new.stx && startsAtSamePlace opts old.startPos? new.stx
    new.startPos?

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
  task := {
    stx? := some p.stx, task := p.snapshot.resultD default, cancelTk? := p.cancelTk
    -- A child with a tree of its own children leaves its range to that tree, as tactic blocks do.
    reportingRange := match p.inner? with
      | some _ => .skip
      | none => .ofOptionInheriting p.progressRange? }
  inner := p.inner?.map fun inner => {
    stx := p.stx, startPos? := p.startPos?
    task := {
      stx? := some p.stx, reportingRange := .ofOptionInheriting p.progressRange?
      task := inner.resultD default, cancelTk? := p.cancelTk }
    takeOver? := some (inner, p.receivedCell) }
  ownProgress := if p.inner?.isSome then delimiterRanges p.stx else #[]

/--
The snapshot tree of a child's own children when the child passes on the tree that it received to
the next version. The next version uses that tree in place of the child's own tree.
-/
structure PassOnMarker extends Snapshot where
  /-- The tree that the child received. -/
  received : Option ChildrenTree
deriving TypeName

-- The snapshot tree of a `PassOnMarker` contains the received tree. Cancelling the passed-on tree
-- then also cancels the received tree when no version uses the received tree.
instance : ToSnapshotTree PassOnMarker where
  toSnapshotTreeM s :=
    return ⟨← s.toSnapshot.transform, ← s.received.toArray.mapM (·.task.transform)⟩

/-- The snapshot tree of a child that passes on the tree {name}`received` that it received. -/
def passedOn (received : Option ChildrenTree) : DynamicSnapshot :=
  .ofTyped ({ diagnostics := .empty, received } : PassOnMarker)

/-- Whether {name}`promise` is resolved with a tree that passes on another tree. -/
def passesOn (promise : IO.Promise DynamicSnapshot) : BaseIO Bool := do
  if !(← promise.isResolved) then return false
  return (promise.result?.get.bind (·.toTyped? PassOnMarker)).isSome

/--
Resolves {name}`promise`, the promise of a child's tree of its own children, with the child's tree
{name}`tree`. Returns {lean}`false` when the next version has resolved {name}`promise` with a
{name}`PassOnMarker` first, and then {name}`promise` keeps the marker.
-/
def claim (promise : IO.Promise DynamicSnapshot) (tree : DynamicSnapshot) : BaseIO Bool := do
  promise.resolve tree
  return !(← passesOn promise)

/--
Waits for {name}`task` and returns its value, or returns {name}`none` once {name}`cancelTk?` is set.

Many versions of a document can wait here at once, each on a thread of the thread pool. The wait is
an {name}`IO.wait`, during which the task manager runs other tasks on an additional thread, so the
tasks that the waiting versions depend on still run.

The callback that this function registers with {name}`cancelTk?` doesn't keep the value of
{name}`task`.
-/
def waitUnlessCancelled (task : Task α) (cancelTk? : Option IO.CancelToken) :
    BaseIO (Option α) := do
  let some cancelTk := cancelTk? | return some (← IO.wait task)
  let finished ← IO.Promise.new
  BaseIO.chainTask (sync := true) task fun _ => finished.resolve true
  cancelTk.onSet (finished.resolve false)
  if ← IO.wait (finished.resultD false) then return some (← IO.wait task) else return none

/--
Takes over the tree {name}`t` and returns the tree to use in its place, which is finished, or
{lean}`some none` when there isn't one. The result is {name}`none` when {name}`cancelTk?` is set
before the tree is found.

When the child of {name}`t` hasn't used the tree that it received, this function resolves the
child's promise with a {name}`PassOnMarker`. When the promise has the marker, the tree to use
is the tree that the child received, taken over in the same way. The function doesn't cancel any
tree.
-/
partial def ChildrenTree.takeOver (t : ChildrenTree) (cancelTk? : Option IO.CancelToken) :
    BaseIO (Option (Option ChildrenTree)) := do
  match t.takeOver? with
  | some (promise, receivedCell) =>
    unless ← promise.isResolved do
      -- The cell is emptied only once the promise is resolved, and then resolving it again doesn't
      -- change it.
      let some received ← waitUnlessCancelled (← receivedCell.get) cancelTk? | return none
      promise.resolve (passedOn (received.bind (·.get? ChildrenTree)))
    -- The promise is resolved, and a marker in it holds the tree that the child received.
    let some passed := promise.result?.get.bind (·.toTyped? PassOnMarker)
      | return some (some { t with takeOver? := none })
    let some r := passed.received | return some none
    r.takeOver cancelTk?
  | none =>
    let some tree ← waitUnlessCancelled t.task.task cancelTk? | return none
    -- A command's snapshot is a marker when the command was cancelled while it took over its old
    -- snapshot, and then the tree to use is that old snapshot.
    let some passed := tree.toTyped? PassOnMarker | return some (some t)
    let some r := passed.received | return some none
    r.takeOver cancelTk?

/--
The old snapshot of a child's bundle: the tree that the child received, which a reader takes over
with {lit}`takeOverOld`.
-/
structure ReceivedTree where
  /-- The tree that the child received. -/
  tree : ChildrenTree
  /--
  Whether the tree can be used, given the tree with the syntax and the start of the child that
  elaborated it. It is set by {lit}`withNarrowedReuse`.
  -/
  keep : ChildrenTree → Bool := fun _ => true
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
The old snapshot of a bundle as {lit}`takeOverOld` takes it over. The owner of the bundle runs
{name}`TakenOver.cancelUnused` once it has resolved the bundle's promise with its own tree.
-/
public structure TakenOver where
  /-- The tree to use, with the syntax of the child that elaborated it. -/
  old? : Option (SyntaxGuarded (SnapshotTask DynamicSnapshot))
  /-- Cancels the old trees that aren't used. -/
  cancelUnused : BaseIO Unit := pure ()

/--
Takes over the old snapshot of the bundle {name}`snap`, or returns {name}`none` when
{name}`cancelTk?` is set first. On the way, it resolves the promises of older versions that haven't
used their trees, as {name}`ChildrenTree.takeOver` does.

Readers of a bundle's old snapshot call this function first. When it returns {name}`none`, the
reader throws an interrupt, and the bundle's promise passes the old snapshot on: {lit}`passOnOld`
resolves it so, and the promise of a child's bundle is resolved so when the interrupt ends the
child. With {name}`unwrap`, an old snapshot that is a {name}`CommandChildrenSnapshot` with one child
is replaced by that child's tree of its own children.

The tree is used only when {name}`ReceivedTree.keep` accepts it, with the syntax and the start of the
block, item or piece that elaborated it.
-/
public def takeOverOld (snap : SnapshotBundle DynamicSnapshot)
    (cancelTk? : Option IO.CancelToken) (unwrap := false) : BaseIO (Option TakenOver) := do
  let some old := snap.old? | return some { old? := none }
  let received ← receivedTree old
  let some t? ← received.tree.takeOver cancelTk? | return none
  let some t := t? | return some { old? := none }
  let mut t := t
  let mut cancelWrapper : BaseIO Unit := pure ()
  -- A top-level block that error recovery gave as a null node with one piece of recovered syntax
  -- ran that piece as the only child of a `CommandChildrenSnapshot`.
  if unwrap then
    if let some parent := t.task.get.toTyped? CommandChildrenSnapshot then
      if let #[child] := parent.children then
        if let some inner := child.inner then
          let some i? ← inner.takeOver cancelTk? | return none
          let some i := i? | return some { old? := none, cancelUnused := child.task.cancelRec }
          t := i
          cancelWrapper := child.task.cancelRec
  unless received.keep t do
    return some { old? := none, cancelUnused := do cancelWrapper; t.task.cancelRec }
  return some { old? := some { stx := t.stx, val := t.task }, cancelUnused := cancelWrapper }

/--
Resolves the promise of the bundle {name}`snap` with a {name}`PassOnMarker`, so that the next
version takes over the bundle's old snapshot. A reader of the bundle calls this function when the
reader is cancelled before it has taken the old snapshot over.
-/
public def passOnOld (snap : SnapshotBundle DynamicSnapshot) : BaseIO Unit := do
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
children, and for a reused child, the promise of their tree is resolved with the old tree.
-/
def runChild (c : CommandChild) (promises : ChildPromises CommandChildSnapshot)
    (reused? : Option (CommandChildSnapshot × SavedCommandState)) : CommandElabM Unit := do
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
      resolveReused promises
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
      let (interrupt?, lazyAssignment) ←
        try
          let interrupt? ← runChildAct c key promises.cancelTk (← promises.bundle?)
          pure (interrupt?, (← getInfoState).lazyAssignment)
        finally
          modifyInfoState fun s => { s with
            lazyAssignment := s.lazyAssignment.foldl (init := commandLazy) fun acc k v =>
              acc.insert k v }
      let passedHeartbeats := (← IO.getNumHeartbeats) - startHeartbeats
      let interrupted ← wasInterrupted interrupt? promises.cancelTk
      finishBundle promises interrupted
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
Waits for the snapshot of an old child that may be reused, while watching the cancellation token of
the new child. When the token is set first, the old child isn't used, so the old child is
cancelled, and the result is {name}`none`.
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

/-- Cancels the old children {name}`old` from the position {name}`start` on, with their own trees. -/
def cancelOldFrom [ToSnapshotTree α] (old : Array (ChildTasks α)) (start : Nat) : BaseIO Unit := do
  for o in old.extract start do
    o.task.cancelRec
    if let some t := o.inner then t.task.cancelRec

/--
Runs {name}`children` in order with {name}`run` and returns the results, and on every exit path
resolves the promises of the children that didn't run.

A child is reused only when it is among the first {name}`agreeing` children, every child before it
was reused, and {name}`reuse` returns a value for its old child in {name}`old`. The first child that
isn't reused receives the old child's snapshot tree of its own children, and every other old
snapshot that isn't reused is cancelled.

No child after the first child that isn't reused gets old data, so the old children after that
child are cancelled as soon as that child is known, before that child runs. The child at position
{name}`agreeing` is never reused, so the old children after position {name}`agreeing` are cancelled
before the first child runs.
-/
def runWithOldChildren [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] [MonadError m]
    [MonadOptions m] [Inhabited α] [ToSnapshotTree α]
    (children : Array (γ × ChildPromises α)) (old : Array (ChildTasks α)) (agreeing : Nat)
    (reuse : γ → α → m (Option ρ)) (run : γ → ChildPromises α → Option ρ → m β) :
    m (Array β) := do
  let started ← (IO.mkRef 0 : BaseIO _)
  try
    (cancelOldFrom old (min (agreeing + 1) children.size) : BaseIO Unit)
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
      if reusing && reused?.isNone then (cancelOldFrom old (i + 1) : BaseIO Unit)
      reusing := reusing && reused?.isSome
      (started.set (i + 1) : BaseIO Unit)
      results := results.push (← run c promises reused?)
    return results
  finally
    let started ← (started.get : BaseIO _)
    for (_, promises) in children.extract started, i in started...children.size do
      (passOnUnrun promises old[i]? : BaseIO Unit)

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
received, the function throws an interrupt. The function also throws one when it is cancelled
before it has taken over the old snapshot, and then leaves the old snapshot to the next version.
With {name}`wrapOld`, an old snapshot that isn't a {name}`CommandChildrenSnapshot` is the tree of
the own children of an old child at the first position.
-/
public def runChildren (snap : SnapshotBundle DynamicSnapshot) (desc : String)
    (children : Array CommandChild) (wrapOld := false) : CommandElabM Unit := do
  let opts ← getOptions
  let fileMap ← getFileMap
  let children ← children.mapM fun c =>
    return (c, ← ChildPromises.new c.stx.unsetTrailing fileMap (← c.nonIncremental)
      c.progressRange?)
  let some taken ← takeOverOld snap (← read).cancelTk?
    | passOnOld snap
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
  /-- The state after the child, without its messages, info trees, traces and snapshot tasks. -/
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
Moves the unreported messages after the first {name}`unreportedBefore` to the reported messages, and
returns them as unreported messages, with the reported messages after the first
{name}`reportedBefore` as reported messages.

The moved messages stay visible to checks such as {name}`MessageLog.hasErrors`, and the language
server reports them only through the snapshot that receives the returned log.
-/
def reportMessagesAfter (unreportedBefore reportedBefore : Nat) : DocElabM MessageLog := do
  let log ← Core.getMessageLog
  let child := log.unreported.foldl (init := {}) (·.push ·) unreportedBefore
  Core.setMessageLog { log with
    reported := child.foldl (init := log.reported) (·.push ·)
    unreported := Nat.repeat (·.pop) child.size log.unreported }
  return {
    unreported := child
    reported := log.reported.foldl (init := {}) (·.push ·) reportedBefore }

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
message log are set back afterwards.
-/
def inPriorityOrder (children : Array BlockChild) (priority : Syntax → CallbackM Nat) :
    DocElabM (Array BlockChild) := do
  let prioritized ← CallbackM.runRestoringState <|
    children.mapM fun c => return (← priority c.stx, c)
  let sorted := prioritized.qsort fun (p, c) (p', c') => p > p' || (p == p' && c.index < c'.index)
  return sorted.map (·.2)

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
    reported := old.diagnostics.msgLog.reportedPlusUnreported.foldl (init := s.messages.reported)
      (·.push ·) } }
  modifyInfoState fun s => { s with
    lazyAssignment := old.lazyAssignment.foldl (init := s.lazyAssignment) fun acc k v =>
      acc.insert k v }
  resolveReused promises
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

The child runs with a bundle for its own children and with the cancellation token of
{name}`promises`. Its traces and what it prints become messages, as {name}`withOutputAsMessage`
describes.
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
      let result ← observingAll (withOutputAsMessage promises.stx (act promises.stx))
      addTraceAsMessages
      return result
  return (result, (← IO.getNumHeartbeats) - startHeartbeats)

/--
The snapshot of an elaborated child of a block, and the child's info trees with the current
trailing whitespace {name}`trailing`.

The child's messages are the unreported messages after the first {name}`unreportedBefore`, and they
become reported messages of the message log. The snapshot keeps them, and also the reported messages
after the first {name}`reportedBefore`, which the child logged as reported. The info trees of the
child's asynchronous elaboration tasks are the entries of the info state's
{name}`InfoState.lazyAssignment`, which the child started with empty. The snapshot saves the state
after the child, with the local state {name}`local?` if there is one, when {name}`result` is a term
and the child wasn't cancelled.
-/
def blockChildSnapshot (child : BlockChild) (promises : ChildPromises BlockChildSnapshot)
    (trailing : Substring.Raw) (result : Except Exception Term) (passedHeartbeats : Nat)
    (unreportedBefore reportedBefore : Nat) (local? : Option LocalState) :
    DocElabM (BlockChildSnapshot × PersistentArray InfoTree) := do
  let childMessages ← reportMessagesAfter unreportedBefore reportedBefore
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

The child's messages and logged snapshot tasks are moved to its snapshot, and its messages stay in
the message log as reported messages. The child's info trees go to the block's info trees in a
group that the snapshots of the enclosing children leave out, since the child's snapshot reports
them.
-/
def runBlockChild (act : Syntax → DocElabM Term) (child : BlockChild)
    (promises : ChildPromises BlockChildSnapshot) (local? : Option LocalState)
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
    modifyInfoState fun s => { s with
      trees := if childTrees.isEmpty then trees else trees.push (snapshotInfoGroup childTrees) }
  if let some (old, result) := reused? then
    restoreAround (← restoreBlockChild promises old result trailing)
    return result.term
  let log ← Core.getMessageLog
  -- The child runs with an empty map of asynchronous info trees, so that the map after it has
  -- exactly the child's entries. The block's entries are restored with the child's added.
  let blockLazy := (← getInfoState).lazyAssignment
  modifyInfoState fun s => { s with lazyAssignment := {} }
  let (result, snapshot, childTrees) ←
    try
      let (result, passedHeartbeats) ← elabBlockChild act child promises
      let ex? := match result with | .error ex => some ex | .ok _ => none
      finishBundle promises (← wasInterrupted ex? promises.cancelTk)
      let (snapshot, childTrees) ← blockChildSnapshot child promises trailing result
        passedHeartbeats log.unreported.size log.reported.size local?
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
          withChildErrorSettings c.errorSettings (withOutputAsMessage stx (act stx terms)))
      return terms
  let opts ← getOptions
  let candidate? := (← readThe DocElabContext).candidate?
  let fileMap ← getFileMap
  let children ← children.mapM fun c => do
    let promises ← ChildPromises.new c.child.stx.unsetTrailing fileMap c.nonIncremental
      c.child.progressRange?
    return ((c.child, c.act), promises)
  -- The bundle is a child's, and the child passes the old snapshot on when the interrupt ends it.
  let some taken ← takeOverOld snap cancelTk? (unwrap := true)
    | throwInterruptException
  unless ← claim snap.new (.ofTyped ({
      desc := "children", diagnostics := .empty, children := children.map (·.2.tasks), candidate?
    } : BlockChildrenSnapshot)) do
    throwInterruptException
  -- A cancellation of the block reaches the children's tokens through the claimed snapshot. A
  -- cancellation between the check above and the claim sets them here.
  if let some tk := cancelTk? then
    if ← tk.isSet then children.forM (·.2.cancelTk.set)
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
  discard <| runWithOldChildren children old agreeing reuse fun (c, act) promises reused? => do
    let before ← terms.get
    let term ← withChildDelayedHighlightNames sequence before.size <|
      runBlockChild (act · before) c promises local? reused?
    terms.modify (·.push term)
  terms.get

/--
Elaborates the children of a block with {name}`act` by descending {name}`priority` and in source
order among equal priorities, as {lit}`elabChildrenByPriority` describes. Returns the children and
their terms in the order of elaboration.

{name}`act` receives a child's syntax and the terms of the children that were elaborated before it.
A reused child doesn't run {name}`act`, and the state after its earlier run is restored.
-/
def runChildrenByPriority (children : Array Syntax) (act : Syntax → Array Term → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool) (priority : Syntax → CallbackM Nat) :
    DocElabM (Array BlockChild × Array Term) := do
  let children ← children.mapIdxM fun i stx => do
    return {
      stx, errorSettings := ← childErrorSettings stx (i + 1 == children.size), index := i
      : BlockChild }
  let children ← withTheReader DocElabContext ({ · with snap? := none }) do
    let children ← inPriorityOrder children priority
    children.mapM fun c => return { child := c, nonIncremental := ← nonIncremental c.stx, act }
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

With an unused snapshot bundle in the context, each child is reported through a snapshot of its own,
with a bundle for the child's own children unless {name}`nonIncremental` is true. The children are
reused along the order of elaboration, when they were run by the same candidate
({name}`DocElabContext.candidate?`). A child is reused when every child before it in that order was
reused, its syntax is that of the old child at its place, and it starts on the old child's line and
column. The caller must make sure that the children's elaboration depends on nothing that the
caller computed before them, apart from syntax compared with {lit}`withNarrowedReuse`.

When the next version of the block took over the tree that the block received in its bundle, the
function throws an interrupt. It also throws one when it is cancelled before it has taken over that
tree, and then the block passes the tree on to the next version. When it is cancelled during the
calls of {name}`priority`, it throws an interrupt before any child runs.
-/
public def elabChildrenByPriority (children : Array Syntax) (act : Syntax → Nat → DocElabM Term)
    (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → CallbackM Nat := fun _ => pure 0) : DocElabM (Array Term) := do
  let (children, terms) ←
    runChildrenByPriority children (fun stx before => act stx before.size) nonIncremental priority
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
  /-- Whether the elaboration errors of the chunks are suppressed. -/
  suppressElabErrors : Bool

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

The array's expected type is the term's expected type when that type is closed, and
{lit}`Array T` otherwise. Postponed problems of {lit}`xs` are solved before it returns. Its
unknown-identifier errors say that a child's term can't refer to a local variable that its parent's
term binds.
-/
public def elabChildArraySyntax : TermElab := fun stx expectedType? => do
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
  -- Most containers have a closed expected type, which saves elaborating `Array T` again.
  let known? ← match expectedType? with
    | some type => do
      let type ← instantiateMVars type
      pure (if type.hasMVar || type.hasFVar then none else some type)
    | none => pure none
  withChildTermNote <| withLCtx lctx #[] <| withSynthesize do
    let type ← match known? with
      | some type => pure type
      | none => elabType (← `(Array $elemType))
    elabTermEnsuringType array type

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
Compiles the chunk {name}`name` whose value is the array {name}`array`. An unknown-identifier error
of the compilation says that a child's term can't refer to a local variable of its parent's term.

When {name}`array` has errors, they are logged, the chunk's value is the empty array, the chunk is
recorded in {name}`DocElabM.State.failedChildChunks`, and the elaboration of the block's other
children continues.
-/
def ChildDefinitions.compile (d : ChildDefinitions) (name : Name) (array : Term) :
    DocElabM Unit := do
  let type ← ``(DocReconstruction $(d.genre) → Array $(d.elemType))
  let compiled ← withChildTermNote <|
      withTheReader Core.Context ({ · with suppressElabErrors := d.suppressElabErrors }) do
    try
      compileDefinition type name (← `(fun $(d.placeholder) => $array)) (skipIfErrors := true)
        (bodyThreshold := Chunks.definitionBodyThreshold)
    catch ex =>
      if ex.isInterrupt then throw ex
      logException ex
      pure false
  unless compiled do
    discard <| compileDefinition type name (← `(fun _ => #[]))
    modifyThe DocElabM.State fun st =>
      { st with failedChildChunks := st.failedChildChunks.insert name }

/--
Compiles the chunks that the child with the term {name}`term` completes. The terms
{name}`before` are those of the children before it in the order of elaboration.
-/
def ChildDefinitions.compileCompleted (d : ChildDefinitions) (before : Array Term) (term : Term) :
    DocElabM Unit := do
  let place := before.size
  unless (place + 1) % childChunkSize == 0 do return
  let k := place / childChunkSize
  let elems := (before.extract (place + 1 - childChunkSize)).push term
  d.compile (d.defName 0 k) (← childArrayTerm d.elemType elems)
  let mut level := 1
  let mut completed := k
  while (completed + 1) % childChunkSize == 0 do
    let k := completed / childChunkSize
    let refs ← (List.range childChunkSize).toArray.mapM fun i =>
      d.ref (level - 1) (k * childChunkSize + i)
    d.compile (d.defName level k) (← d.flatten refs)
    completed := k
    level := level + 1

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
Reorders the term {name}`array` into the source order of {name}`children`. Without the children at
the places for which {name}`dropped` is true, {name}`array` has an element for each child in the
order of elaboration.

The size of the resulting term doesn't depend on the number of children.
-/
def inSourceOrderTerm (children : Array BlockChild) (dropped : Nat → Bool) (array : Term) :
    DocElabM Term := do
  -- The number of dropped places before each place.
  let droppedBefore := (List.range children.size).toArray.foldl (init := #[0]) fun acc place =>
    acc.push (acc.back! + if dropped place then 1 else 0)
  let places := (children.zipIdx.qsort (·.1.index < ·.1.index)).filterMap fun (_, place) =>
    if dropped place then none else some (place - droppedBefore[place]!)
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
  return some {
    «prefix», placeholder, elemType, genre := ⟨ctx.genreSyntax⟩
    suppressElabErrors := ctx.topLevelSuppressElabErrors }

/--
Elaborates the children of a block as {name}`elabChildrenByPriority` does, and returns the term of
the array of their terms in source order. {name}`elemType` is the type of the terms.

In a top-level block of a document, every 64 consecutive children in the order of elaboration are
compiled as a chunk, which the array refers to. The chunks are compiled with the suppression of
elaboration errors of the top-level block. A chunk that fails to compile is left out of the array,
and the other children stay in source order. An edit keeps a chunk when it reuses all of the
chunk's children. The only local variables of the children's terms are the document reconstruction
placeholder and {name}`DocElabContext.childLetVariables`, so a child's term can't refer to another
local variable that its parent's term binds.
-/
public def elabChildArray (children : Array Syntax) (act : Syntax → Nat → DocElabM Term)
    (elemType : Term) (nonIncremental : Syntax → DocElabM Bool := fun _ => pure false)
    (priority : Syntax → CallbackM Nat := fun _ => pure 0) : DocElabM Term := do
  let some defs ← childDefinitions? elemType
    | childArrayTerm elemType (← elabChildrenByPriority children act nonIncremental priority)
  let (children, terms) ← runChildrenByPriority children (nonIncremental := nonIncremental)
    (priority := priority) fun stx before => do
      let term ← withTheReader DocElabContext
        ({ · with childDefinitionPrefix := defs.prefixOfChild before.size }) (act stx before.size)
      defs.compileCompleted before term
      return term
  let failed := (← getThe DocElabM.State).failedChildChunks
  -- Whether a chunk that contains the child at `place` failed to compile.
  let dropped (place : Nat) : Bool := Id.run do
    let mut size := childChunkSize
    let mut level := 0
    while size ≤ terms.size do
      if failed.contains (defs.defName level (place / size)) then return true
      size := size * childChunkSize
      level := level + 1
    return false
  inSourceOrderTerm children dropped (← defs.arrayTerm terms)

/--
Runs {name}`act` with the context's bundle, whose old snapshot is used only when {name}`outer`
selects the same syntax from {name}`stx` and from the old block or item, and both start on the same
line and column.

The old block or item is the one that elaborated the old snapshot. The start of a top-level block
that Lean's snapshot of its command gives isn't compared. An old snapshot that isn't used is
cancelled.

{name}`stx` is the syntax of a block or item that runs children, and {name}`outer` selects the part
of {name}`stx` outside of those children that the block or item may elaborate before them.
{name}`outer` returns {name}`none` for syntax of another shape, and the old snapshot of such a
block or item isn't used.
-/
public def withNarrowedReuse (outer : Syntax → Option Syntax) (stx : Syntax) (act : DocElabM α) :
    DocElabM α := do
  let some snap := (← readThe DocElabContext).snap? | act
  let some old := snap.old? | act
  let opts ← getOptions
  -- The block or item that elaborated the old snapshot is known only once `takeOverOld` takes
  -- the snapshot over, so the comparison is made then.
  let r ← receivedTree old
  let startPos? := stx.getPos?.map (← getFileMap).toPosition
  let keep (oldTree : ChildrenTree) :=
    r.keep oldTree &&
    (oldTree.startPos?.isNone || startsAtSamePlace opts oldTree.startPos? stx startPos?) &&
    match outer stx, outer oldTree.stx with
      | some new, some old => new.eqWithInfoAndTraceReuse opts old
      | _, _ => false
  let r := { r with keep }
  withTheReader DocElabContext ({ · with snap? := some { snap with old? := some r.old } }) act

/-! # Code Blocks -/

/-- The snapshot of a code block that an expander with the attribute {lit}`incremental` elaborated. -/
structure CodeBlockSnapshot extends Snapshot where
  /-- The syntax that the expander elaborated. -/
  stx : Syntax
  /-- The declaration name of the expander, if it ran as a candidate. -/
  candidate? : Option Name
  /--
  The expander's own snapshot, which is an empty leaf when the expander's start threw an exception.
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
receives {name}`none`, and the old snapshot is cancelled. Without a snapshot bundle, {name}`start`
receives {name}`none` and the language server doesn't report its data.

When the next version of the document has taken over the code block, this function throws an
interrupt without running {name}`start`. Otherwise the next version reads the data once
{name}`start` returns, so {name}`start` returns data whose tasks the expander's further work
finishes. When {name}`start` throws an exception, the old snapshot is cancelled. An expander calls
this function at most once, and only when it has the attribute {lit}`incremental`.
-/
public def withCodeBlockSnapshot [TypeName α] [ToSnapshotTree α] (start : Option α → DocElabM α) :
    DocElabM (α × Bool) := do
  let some snap ← unusedBundle? | return (← start none, false)
  withTheReader DocElabContext ({ · with snap? := none }) do
  let some taken ← takeOverOld snap (← readThe Core.Context).cancelTk? (unwrap := true)
    | throwInterruptException
  let candidate? := (← readThe DocElabContext).candidate?
  let oldBlock? := taken.old?.bind (·.val.get.toTyped? CodeBlockSnapshot)
    |>.filter (fun old => candidate?.isSome && old.candidate? == candidate?)
  let oldData? ← oldBlock?.bindM fun old => return (← IO.wait old.data.task).toTyped? α
  if let some old := taken.old? then
    if oldData?.isNone then
      if (← getOptions).getBool `trace.Elab.reuse then
        IO.eprintln s!"reuse stopped: the old code block has no snapshot of the same expander at \
          {old.stx}"
      old.val.cancelRec
  -- The code block is claimed before `start` runs, so that the work that `start` begins belongs
  -- to the version that the language server keeps.
  let data ← IO.Promise.new
  let empty : DynamicSnapshot := .ofTyped ({ diagnostics := .empty } : SnapshotLeaf)
  unless ← claim snap.new (.ofTyped ({
      diagnostics := .empty, stx := ← getRef, candidate?
      data := { stx? := some (← getRef), task := data.resultD empty, cancelTk? := none }
    } : CodeBlockSnapshot)) do
    throwInterruptException
  try
    let d ← start oldData?
    data.resolve (.ofTyped d)
    taken.cancelUnused
    return (d, true)
  catch ex =>
    -- The old snapshot isn't used once `start` has failed.
    taken.cancelUnused
    if let some old := taken.old? then old.val.cancelRec
    throw ex
  finally
    data.resolve empty
