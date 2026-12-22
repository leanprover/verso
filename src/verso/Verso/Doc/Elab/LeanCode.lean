/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Language.Lean
public import Lean.Linter.UnusedVariables
public import SubVerso.Highlighting
public import Verso.Doc.Elab.Incremental
import Verso.Doc.Elab.LeanCodeRecord
import Verso.SyntaxUtils

set_option doc.verso true

/-!
Elaboration of the Lean commands in a code block, with Lean's own incremental command processing.

In the language server, the commands' snapshots are part of the document's snapshot tree under the
code block, so that each command's messages and info trees, and each tactic's, are reported as soon
as they are done. After an edit in the code block, Lean reuses the commands before the edit and, in
the first changed command, the tactics before the edit.
-/

namespace Verso.Doc.Elab

open Lean Elab Command Language Language.Lean
open SubVerso.Highlighting (Highlighted BinderIds highlightManyWithBinderIds)

/--
Sets {option}`linter.unusedVariables` to {lean}`false` in every command context of an info tree.

Lean code in a document is linted when it is elaborated. A tree with this change can be added to the
document's info trees without the document's own linting reporting the code's variables again.
-/
public partial def disableUnusedVarLinterInInfoTree : InfoTree → InfoTree
  | .context (.commandCtx ci) child =>
    .context (.commandCtx { ci with
        options := Lean.Linter.linter.unusedVariables.set ci.options false })
      (disableUnusedVarLinterInInfoTree child)
  | .context pci child =>
    .context pci (disableUnusedVarLinterInInfoTree child)
  | .node info children =>
    .node info (children.map disableUnusedVarLinterInInfoTree)
  | .hole id => .hole id

/-- The highlighting of a command of a code block, and what highlighting it depended on. -/
structure CommandHighlighting where
  /-- The command's syntax. -/
  stx : Syntax
  /-- The end of the source text that the highlighted code covers. -/
  stop : String.Pos.Raw
  /-- Whether a message in the command's text was logged by another command. -/
  hasForeignMessage : Bool
  /--
  The highlighted code and the binder IDs after the command, which the next command is highlighted
  with. The value is {name}`none` when the highlighting of the command or of an earlier one failed
  or was cancelled.
  -/
  result : Task (Option (Highlighted × BinderIds))
  /-- The snapshot tree that reports the highlighting's messages and its exception. -/
  report : Task SnapshotTree
  /-- The cancellation token of the highlighting. -/
  cancelTk : IO.CancelToken

/--
What is done with a message of a code block's commands for the author's diagnostics, in the editor
and the build log: the message is dropped, or the given message is reported in its place.
-/
public inductive MessageReport where
  /-- The message isn't reported. -/
  | drop
  /-- The given message is reported in place of the original one. -/
  | reported (msg : Message)

/-- How {lit}`elabLeanCode` reports the messages of the commands and highlights them. -/
public structure LeanCodeConfig where
  /--
  What is done with each message of the commands. When the code block ends at a parse error of the
  document, the messages of all its commands first go through the rule that
  {name}`Core.Context.suppressElabErrors` gives for elaboration, which drops most of them. The
  messages in {lit}`LeanCodeResult.commands` are as Lean logged them, whatever this function does.
  -/
  messageReporting : Message → MessageReport := .reported
  /--
  The variable IDs of binders in earlier code, which the highlighting of the commands starts from.
  Section variables then show the IDs of their {lit}`variable` commands.
  -/
  binderIds : BinderIds := {}

/-- The snapshot of the Lean commands of a code block. -/
structure LeanCodeSnapshot extends Snapshot where
  /-- The input context in which the commands were parsed. -/
  ictx : Parser.InputContext
  /-- The snapshot task of the first command. -/
  first : SnapshotTask CommandParsedSnapshot
  /-- What the language server does with each message of the commands. -/
  messageReporting : Message → MessageReport
  /--
  The highlighting of each command, in order. The array is empty when the elaboration of the code
  block ended before the commands were done. It has only the first commands when the next version
  took the snapshot before the commands were done.
  -/
  highlighting : Task (Array CommandHighlighting)
  /--
  Resolved when the next version of the document takes the snapshot or when the snapshot is
  cancelled. From then on, this version takes only the commands that are already finished.
  -/
  takenByNext : IO.Promise Unit
  /-- The snapshot's cancellation token, which resolves {name}`LeanCodeSnapshot.takenByNext`. -/
  cancelTk : IO.CancelToken
deriving TypeName

private unsafe def mapDiagnosticsUnsafe (f : Message → MessageReport)
    (d : Snapshot.Diagnostics) : Snapshot.Diagnostics :=
  unsafeBaseIO <| Snapshot.Diagnostics.ofMessageLog
    { d.msgLog with
      unreported := d.msgLog.unreported.foldl (init := {}) fun ms m => match f m with
        | .drop => ms
        | .reported m => ms.push m }

/--
The diagnostics {name}`d` with each unreported message dropped or replaced as {name}`f` says.
-/
@[implemented_by mapDiagnosticsUnsafe]
private opaque mapDiagnostics (f : Message → MessageReport) (d : Snapshot.Diagnostics) :
  Snapshot.Diagnostics

private def mapSnapshot (f : Message → MessageReport) (s : Snapshot) : Snapshot :=
  if s.diagnostics.msgLog.hasUnreported then { s with diagnostics := mapDiagnostics f s.diagnostics }
  else s

/--
The tree {name}`t` with the messages of every node dropped or replaced as {name}`f` says, as the
nodes finish.
-/
private partial def mapTree (f : Message → MessageReport) (t : SnapshotTree) : SnapshotTree :=
  ⟨mapSnapshot f t.element, t.children.map (·.map (sync := true) (mapTree f))⟩

/-- Whether {name}`s` is the command at the end of the input. -/
private def isEndOfInput (s : CommandParsedSnapshot) : Bool :=
  s.stx.isOfKind ``Parser.Command.eoi

/--
The snapshot tree of the command {name}`s` and the commands after it, with their messages dropped or
replaced as {name}`f` says. The task of the next command has the syntax of the text from its start to
{name}`endPos`, so that the language server looks for info trees in it. The elaboration of the
command at the end of the input is an empty leaf.
-/
private partial def commandTree (f : Message → MessageReport) (endPos : String.Pos.Raw)
    (s : CommandParsedSnapshot) : ToSnapshotTreeM SnapshotTree := do
  let elabTree ← if isEndOfInput s then pure (toSnapshotTree (default : SnapshotLeaf))
    else pure (mapTree f (← toSnapshotTreeM s.elabSnap))
  let next? ← s.nextCmdSnap?.mapM fun t => do
    let t ← t.transformWith (commandTree f endPos)
    return { t with stx? := some (Syntax.ofRange ⟨s.parserState.pos, endPos⟩) }
  return ⟨mapSnapshot f (← s.toSnapshot.transform), #[.finished s.stx elabTree] ++ next?.toArray⟩

-- The tree has a leaf for each command's highlighting with its cancellation token, so that
-- cancelling a snapshot that no version uses also cancels its highlighting, and the snapshot's own
-- token is set too. The highlighting's messages are reported through the code block's snapshot
-- tasks.
instance : ToSnapshotTree LeanCodeSnapshot where
  toSnapshotTreeM s := do
    let first ← s.first.transformWith (commandTree s.messageReporting s.ictx.endPos)
    let leaf : SnapshotTree := toSnapshotTree (default : SnapshotLeaf)
    let highlighting : SnapshotTask SnapshotTree := {
      stx? := none, reportingRange := .skip, cancelTk? := some s.cancelTk
      task := s.highlighting.map (sync := true) fun hs => ⟨{ diagnostics := .empty },
        hs.map fun h => {
          stx? := none, reportingRange := .skip, cancelTk? := some h.cancelTk
          task := h.result.map (sync := true) fun _ => leaf }⟩ }
    return ⟨← s.toSnapshot.transform, #[first, highlighting]⟩

/-- A command of a code block, after its elaboration. -/
public structure LeanCodeCommand where
  /-- The command's syntax. -/
  stx : Syntax
  /-- The command state before the command. -/
  cmdStateBefore : Command.State
  /-- The command's info tree. -/
  infoTree? : Option InfoTree
  /--
  The messages of the command and of its tactics, as Lean logged them. What the command printed to
  standard output is one of them.
  -/
  messages : Array Message

/-- The result of elaborating the Lean commands of a code block with {lit}`elabLeanCode`. -/
public structure LeanCodeResult where
  /-- The commands, in order. The last one is the terminal command at the end of the input. -/
  commands : Array LeanCodeCommand
  /-- The command state after the last command, without its messages. -/
  cmdState : Command.State
  /--
  The highlighted code of the commands, which a task of its own computes. When highlighting fails,
  the task's value is the code as plain text, and the error is reported at the command whose
  highlighting failed.
  -/
  highlighted : Task Highlighted

/-- The messages of the result's commands, in order. -/
public def LeanCodeResult.messages (r : LeanCodeResult) : Array Message :=
  r.commands.flatMap (·.messages)

/--
Whether the message {name}`msg` is kept when elaboration errors are suppressed, which happens in
syntax that ends at a parse error. This is the rule of Lean's {name}`MonadLog` instance of
{name}`CoreM`.
-/
private def keptWhenSuppressed (msg : Message) : Bool :=
  msg.data.hasTag (· matches `Elab.synthPlaceholder | `Tactic.unsolvedGoals |
    `lean.inductionWithNoAlts._namedError | `trace)

/-- A task that finishes when the command {name}`s` is finished, as {lit}`finishedCommand` needs. -/
private def commandDone (s : CommandParsedSnapshot) : BaseIO (Task Unit) :=
  if isEndOfInput s then
    return s.elabSnap.infoTreeSnap.task.bind (sync := true) fun _ =>
      s.elabSnap.resultSnap.task.map (sync := true) fun _ => ()
  else
    (toSnapshotTree s.elabSnap).waitAll

/--
The parse messages of the command {name}`s` in the text of {name}`ictx`. A command with a parse
error is parsed again from the parser state {name}`before`, in the scope of the command state
{name}`cmdState`, which are those after the command before it.
-/
private def parseMessages (ictx : Parser.InputContext) (before : Parser.ModuleParserState)
    (cmdState : Command.State) (s : CommandParsedSnapshot) : MessageLog :=
  if !s.diagnostics.msgLog.hasErrors then s.diagnostics.msgLog else
  let scope := cmdState.scopes.head!
  let pmctx := {
    env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  (Parser.parseCommand ictx pmctx before .empty).2.2

/--
The command {name}`s` once it is finished, with the parse messages {name}`parsed` and the command
state {name}`before` before it.

A command before the end of the input is finished with all of its snapshot tasks. The command at the
end of the input has only its parse messages. Once its info tree is done, the snapshot tasks of its
elaboration are cancelled.
-/
private def finishedCommand (s : CommandParsedSnapshot) (parsed : MessageLog)
    (before : Command.State) : BaseIO LeanCodeCommand := do
  let info ← IO.wait s.elabSnap.infoTreeSnap.task
  let elabMessages ← if isEndOfInput s then
      (toSnapshotTree s.elabSnap).children.forM (·.cancelRec)
      pure #[]
    else
      pure <| (toSnapshotTree s.elabSnap).getAll.flatMap (·.diagnostics.msgLog.toArray)
  return {
    stx := s.stx, cmdStateBefore := before, infoTree? := info.infoTree?
    messages := parsed.toArray ++ elabMessages }

/--
The syntax {name}`stx` with an empty leading text at its first token.

Highlighted from the command's start, the syntax shows the text before its first token once, as text
outside of the syntax.
-/
private def withoutLeadingText (stx : Syntax) : Syntax :=
  match stx.getHeadInfo with
  | .original leading pos trailing endPos =>
    stx.setHeadInfo (.original { leading with startPos := leading.stopPos } pos trailing endPos)
  | _ => stx

/--
Starts the highlighting of the command {name}`cmd`, which covers the text from {name}`start` to
{name}`stop`, with the messages {name}`shown`, once the highlighting {name}`before` of the command
before it is done. Its value is {name}`none` when that of {name}`before` is, or when the
highlighting fails or is cancelled.

The highlighting runs on a copy of the current state, with a cancellation token of its own. Its
messages and its exception are reported at the command's syntax.
-/
private def highlightAfter (before : Task (Option (Highlighted × BinderIds)))
    (cmd : LeanCodeCommand) (start stop : String.Pos.Raw) (shown : Array Message) :
    TermElabM (Task (Option (Highlighted × BinderIds)) × Task SnapshotTree × IO.CancelToken) := do
  let metaCtx ← readThe Meta.Context
  let metaSt ← getThe Meta.State
  let termCtx ← readThe Term.Context
  let termSt ← getThe Term.State
  let promise ← IO.Promise.new
  let cancelTk ← IO.CancelToken.new
  let run ← withRef cmd.stx <| Core.wrapAsyncAsSnapshot (cancelTk? := some cancelTk)
    (desc := "highlighting")
    fun (before? : Option (Highlighted × BinderIds)) => do
      try
        let some (_, binderIds) := before? | return
        Core.checkInterrupted
        let act : TermElabM (Array Highlighted × BinderIds) :=
          highlightManyWithBinderIds binderIds #[withoutLeadingText cmd.stx] shown #[cmd.infoTree?]
            (includeUnparsed := true) (startPos? := some start) (endPos? := some stop)
        let ((hls, ids), _) ← (act.run termCtx termSt).run' metaCtx metaSt
        promise.resolve (some (hls.foldl (· ++ ·) .empty, ids))
      finally
        promise.resolve none
  let report ← BaseIO.bindTask before fun before? => BaseIO.asTask (run before?)
  return (promise.resultD none, report, cancelTk)

/--
The highlighting of each of the commands {name}`commands` by itself, with the messages
{name}`messages` that start in its part of the text from {name}`startPos` to {name}`endPos`. Each
message comes with the index of the command that logged it. The first command is highlighted with
the binder IDs {name}`binderIds`, and each later one with those after the command before it. The
last command's text extends to {name}`endPos` only when the commands are {name}`complete`.

A command at the same position in {name}`old` keeps the old command's highlighting when its syntax
equals the old command's, positions included, and its syntax covers its text. In addition, every
command before it kept the old highlighting, the command doesn't have a parse error, and neither the
old nor the new command has a message in its text that another command logged. The old
highlighting of the other commands is cancelled.
-/
private def highlightCommands (startPos endPos : String.Pos.Raw) (complete : Bool)
    (binderIds : BinderIds) (commands : Array (CommandParsedSnapshot × LeanCodeCommand))
    (messages : Array (Nat × Message)) (old : Array CommandHighlighting) :
    TermElabM (Array CommandHighlighting) := do
  let fileMap ← getFileMap
  let mut before : Task (Option (Highlighted × BinderIds)) := .pure (some (.empty, binderIds))
  let mut start := startPos
  let mut reusing := true
  -- The number of commands that keep the old highlighting.
  let mut kept := 0
  let mut out := #[]
  for h : i in [0:commands.size] do
    let (snap, cmd) := commands[i]
    let last := complete && i + 1 == commands.size
    let tail := (SubVerso.Highlighting.Internal.getTrailingOrTailPos? cmd.stx).getD start
    let stop := if last then endPos else tail
    -- A message that starts where one command's text ends belongs to the next command.
    let inText (msg : Message) :=
      let pos := fileMap.ofPosition msg.pos
      start ≤ pos && (pos < stop || (last && pos == stop))
    let hasForeignMessage := messages.any fun (j, msg) => j != i && inText msg
    if reusing then
      if let some o := old[i]? then
        if o.stx.eqWithInfo snap.stx && o.stop == stop && tail == stop &&
            !snap.diagnostics.msgLog.hasErrors && !o.hasForeignMessage && !hasForeignMessage then
          out := out.push o
          kept := kept + 1
          before := o.result
          start := stop
          continue
      reusing := false
    let shown := messages.filterMap fun (_, msg) => if inText msg then some msg else none
    let (result, report, cancelTk) ← highlightAfter before cmd start stop shown
    out := out.push { stx := snap.stx, stop, hasForeignMessage, result, report, cancelTk }
    before := result
    start := stop
  for o in old[kept:] do o.cancelTk.set
  return out

/--
Elaborates the Lean commands in the code literal {name}`code`, starting from the command state
{name}`cmdState`, and returns the commands, the final command state and the highlighted code.

The commands' messages are logged after {name}`config` is applied to them. Their info trees are
added to the document's info trees, with the unused variable linter turned off. When the code block
is elaborated in the language server, the messages, info trees and proof states of each command and
tactic are reported as soon as that command or tactic is done.

Called from a code block expander that has the attribute {lit}`incremental`, the function reuses the
code block's previous elaboration: the commands before an edit, and in the first changed command,
the tactics before the edit. The expander calls it at most once, with its own code and from the
state in which the code block started. Called from anywhere else, it elaborates every command.

The highlighted code is computed in tasks, so the function returns before it is done. It consists of
each command's code highlighted by itself in a task of its own, with the non-silent messages that
start in its text. A reused command keeps the task of the previous elaboration, also while that
task is running, as {lit}`highlightCommands` describes.

The previous elaboration of the code block doesn't delay the highlighted code. Once the next one
starts, or once the previous one's snapshot is cancelled, the previous one highlights only its
finished commands, whose highlighting the next one may keep. It throws an interrupt when other
commands remain.
-/
public def elabLeanCode (code : Syntax) (cmdState : Command.State) (config : LeanCodeConfig := {}) :
    DocElabM LeanCodeResult := do
  let (ictx, startPos) ← SyntaxUtils.strLitInputContext code (← getFileName)
  let endPos := ictx.endPos
  let suppress := (← readThe Core.Context).suppressElabErrors
  let messageReporting (msg : Message) : MessageReport :=
    if suppress && !keptWhenSuppressed msg then .drop else config.messageReporting msg
  -- Lean's command-line driver sets `internal.cmdlineSnapshots`, under which a command's snapshot
  -- keeps neither its syntax nor its command state.
  let cmdState := { cmdState with
    scopes := cmdState.scopes.modifyHead fun sc =>
      { sc with opts := sc.opts.setBool `internal.cmdlineSnapshots false } }
  -- The first command's leading text, which Lean's reuse and the highlighting's reuse compare,
  -- starts at the code's start.
  let pstate : Parser.ModuleParserState :=
    { pos := startPos, recovering := false, leadingStartPos? := some startPos }
  let highlighting ← IO.Promise.new
  let takenByNext ← IO.Promise.new
  let cancelTk ← IO.CancelToken.new
  -- Dropping the token also resolves `takenByNext`, so the loop over the commands keeps it.
  cancelTk.onSet (takenByNext.resolve ())
  let oldHighlighting ← IO.mkRef none
  let oldFirstCommand ← IO.mkRef none
  let (snap, isReported) ← Incremental.withCodeBlockSnapshot fun (old? : Option LeanCodeSnapshot) => do
    old?.forM (·.takenByNext.resolve ())
    let oldFirst? ← old?.mapM fun old => return (old.ictx, ← IO.wait old.first.task)
    oldFirstCommand.set (oldFirst?.map (·.2))
    oldHighlighting.set (old?.map (·.highlighting))
    let first ← Language.Lean.processCommands ictx pstate cmdState oldFirst?
    return {
      diagnostics := .empty, ictx, messageReporting, highlighting := highlighting.resultD #[]
      takenByNext, cancelTk
      first := { stx? := some (Syntax.ofRange ⟨startPos, endPos⟩), task := first, cancelTk? := none } }
  -- The commands and their highlighting aren't cancelled with the code block: the next version may
  -- reuse them. Lean's command processing in the next version cancels the commands from the first
  -- changed one on, and so does the next version's highlighting. A version that doesn't use them
  -- cancels the whole snapshot.
  let cancelTk? := (← readThe Core.Context).cancelTk?
  let (commands, finalState, highlighting, complete) ← try
      -- Each command is taken once it is finished. After the next version has taken the snapshot or
      -- the snapshot was cancelled, the commands that aren't finished are left out.
      let mut before := (pstate, cmdState)
      let mut commands := #[]
      let mut next := snap.first.task
      let mut complete := false
      repeat
        let some s ← waitUnlessResolved takenByNext next | break
        let some _ ← waitUnlessResolved takenByNext (← commandDone s) | break
        commands := commands.push
          (s, ← finishedCommand s (parseMessages ictx before.1 before.2 s) before.2)
        before := (s.parserState, (← IO.wait s.elabSnap.resultSnap.task).cmdState)
        match s.nextCmdSnap? with
        | some t => next := t.task
        | none => complete := true; break
      let finalState := before.2
      -- The non-silent messages, each with the index of the command that logged it.
      let logged := commands.zipIdx.flatMap fun ((_, cmd), i) =>
        cmd.messages.filterMap fun msg => if msg.isSilent then none else some (i, msg)
      -- The highlighting starts also when the code block is cancelled, so that the next version can
      -- keep it whatever the timing.
      let old ← match ← oldHighlighting.get with
        | some t => IO.wait t
        | none => pure #[]
      let hs ← withEnv finalState.env <|
        (highlightCommands startPos endPos complete config.binderIds commands logged old :
          TermElabM _)
      highlighting.resolve hs
      pure (commands, finalState, hs, complete)
    finally
      highlighting.resolve #[]
  -- The next version of the document took the snapshot, or the snapshot was cancelled, before the
  -- commands were finished.
  unless complete do throwInterruptException
  if let some tk := cancelTk? then
    if ← tk.isSet then throwInterruptException
  traceLeanCodeRecord startPos endPos (commands.map (·.1)) (← oldFirstCommand.get)
  for h in highlighting do
    Core.logSnapshotTask
      { stx? := none, reportingRange := .skip, cancelTk? := none, task := h.report }
  let messages := commands.flatMap (·.2.messages)
  let shown := messages.filterMap fun msg => match messageReporting msg with
    | .drop => none
    | .reported msg => some msg
  if isReported then
    modifyThe Core.State fun s => { s with messages := { s.messages with
      reported := shown.foldl (init := s.messages.reported) (·.push ·) } }
  else
    for msg in shown do logMessage msg
  let trees := commands.filterMap (·.2.infoTree?.map disableUnusedVarLinterInInfoTree)
  -- The commands' snapshots report their info trees, and the document's info tree has them too.
  if isReported then Incremental.pushSnapshotInfoTrees trees
  else for t in trees do pushInfoTree t
  let plain := Highlighted.text (startPos.extract ictx.inputString endPos)
  let joined := Task.mapList (tasks := highlighting.toList.map (·.result)) fun results =>
    match results.mapM id with
    | some hls => hls.foldl (· ++ ·.1) .empty
    | none => plain
  return {
    commands := commands.map (·.2), cmdState := { finalState with messages := {} }
    highlighted := joined }
