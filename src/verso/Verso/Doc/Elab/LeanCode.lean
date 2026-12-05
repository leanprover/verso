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

/-- The highlighted code of a command of a code block, and what highlighting it depended on. -/
structure HighlightedCommand where
  /-- The task of the command's elaboration result, which a reused command shares. -/
  result : Task CommandResultSnapshot
  /-- The end of the source text that the highlighted code covers. -/
  stop : String.Pos.Raw
  /-- The highlighted code. -/
  highlighted : Highlighted
  /-- The binder IDs after the command, which the next command is highlighted with. -/
  binderIds : BinderIds
  /-- Whether a message in the command's text was logged by another command. -/
  hasForeignMessage : Bool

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
  The highlighted code of the first commands, in order. The highlighting task adds each command once
  it is highlighted, so a later version of the code block takes the commands that are done.
  -/
  highlighted : IO.Ref (Array HighlightedCommand)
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

/--
The snapshot tree of the command {name}`s` and the commands after it, with their messages dropped or
replaced as {name}`f` says. The task of the next command has the syntax of the text from its start to
{name}`endPos`, so that the language server looks for info trees in it.
-/
private partial def commandTree (f : Message → MessageReport) (endPos : String.Pos.Raw)
    (s : CommandParsedSnapshot) : ToSnapshotTreeM SnapshotTree := do
  let elabTree := mapTree f (← toSnapshotTreeM s.elabSnap)
  let next? ← s.nextCmdSnap?.mapM fun t => do
    let t ← t.transformWith (commandTree f endPos)
    return { t with stx? := some (Syntax.ofRange ⟨s.parserState.pos, endPos⟩) }
  return ⟨mapSnapshot f (← s.toSnapshot.transform), #[.finished s.stx elabTree] ++ next?.toArray⟩

instance : ToSnapshotTree LeanCodeSnapshot where
  toSnapshotTreeM s := do
    let first ← s.first.transformWith (commandTree s.messageReporting s.ictx.endPos)
    return ⟨← s.toSnapshot.transform, #[first]⟩

/-- A command of a code block, after its elaboration. -/
public structure LeanCodeCommand where
  /-- The command's syntax. -/
  stx : Syntax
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
  the task's value is the code as plain text, and the error is reported at the code block.
  -/
  highlighted : Task Highlighted

/-- The messages of the result's commands, in order. -/
public def LeanCodeResult.messages (r : LeanCodeResult) : Array Message :=
  r.commands.flatMap (·.messages)

private unsafe def samePtrUnsafe {α : Type} (a b : α) : Bool := ptrEq a b

/-- Whether {name}`a` and {name}`b` are the same object. -/
@[implemented_by samePtrUnsafe]
private opaque samePtr {α : Type} (a b : α) : Bool

/--
Whether the message {name}`msg` is kept when elaboration errors are suppressed, which happens in
syntax that ends at a parse error. This is the rule of Lean's {name}`MonadLog` instance of
{name}`CoreM`.
-/
private def keptWhenSuppressed (msg : Message) : Bool :=
  msg.data.hasTag (· matches `Elab.synthPlaceholder | `Tactic.unsolvedGoals |
    `lean.inductionWithNoAlts._namedError | `trace)

/-- The commands of the chain that starts with {name}`s`, once each one is parsed. -/
private partial def chain (s : CommandParsedSnapshot) (acc : Array CommandParsedSnapshot := #[]) :
    BaseIO (Array CommandParsedSnapshot) := do
  let acc := acc.push s
  match s.nextCmdSnap? with
  | some next => chain (← IO.wait next.task) acc
  | none => return acc

/-- The command {name}`s` once it and all of its snapshot tasks are finished. -/
private def finishedCommand (s : CommandParsedSnapshot) : BaseIO LeanCodeCommand := do
  let info ← IO.wait s.elabSnap.infoTreeSnap.task
  let elabSnaps := toSnapshotTree s.elabSnap |>.getAll
  return {
    stx := s.stx, infoTree? := info.infoTree?
    messages := s.diagnostics.msgLog.toArray ++ elabSnaps.flatMap (·.diagnostics.msgLog.toArray) }

/--
Highlights each of the commands {name}`commands` by itself, with the messages {name}`messages` that
start in its part of the text from {name}`startPos` to {name}`endPos`, and adds the highlighted
command to {name}`out`. Each message comes with the index of the command that logged it. The first
command is highlighted with the binder IDs {name}`binderIds`, and each later one with those after
the command before it.

A command at the same position in {name}`old` is taken from there when Lean reused it, every
command before it was taken from there, and neither the old nor the new command has a message in
its text that another command logged. The highlighting stops when it is cancelled.
-/
private def highlightCommands (startPos endPos : String.Pos.Raw) (binderIds : BinderIds)
    (commands : Array (CommandParsedSnapshot × LeanCodeCommand))
    (messages : Array (Nat × Message)) (old : Array HighlightedCommand)
    (out : IO.Ref (Array HighlightedCommand)) : TermElabM Unit := do
  let fileMap ← getFileMap
  let mut binderIds := binderIds
  let mut start := startPos
  let mut reusing := true
  for h : i in [0:commands.size] do
    let (snap, cmd) := commands[i]
    let last := i + 1 == commands.size
    let stop := if last then endPos
      else (SubVerso.Highlighting.Internal.getTrailingOrTailPos? cmd.stx).getD start
    -- A message that starts where one command's text ends belongs to the next command.
    let inText (msg : Message) :=
      let pos := fileMap.ofPosition msg.pos
      start ≤ pos && (pos < stop || (last && pos == stop))
    let hasForeignMessage := messages.any fun (j, msg) => j != i && inText msg
    if reusing then
      if let some o := old[i]? then
        if samePtr o.result snap.elabSnap.resultSnap.task && o.stop == stop &&
            !o.hasForeignMessage && !hasForeignMessage then
          out.modify (·.push o)
          binderIds := o.binderIds
          start := stop
          continue
      reusing := false
    Core.checkInterrupted
    let shown := messages.filterMap fun (_, msg) => if inText msg then some msg else none
    let (hls, ids) ← highlightManyWithBinderIds binderIds #[cmd.stx] shown
      #[cmd.infoTree?] (includeUnparsed := true) (startPos? := some start) (endPos? := some stop)
    out.modify (·.push {
      result := snap.elabSnap.resultSnap.task, stop
      highlighted := hls.foldl (· ++ ·) .empty, binderIds := ids, hasForeignMessage })
    binderIds := ids
    start := stop

/--
Runs {name}`act` in a task of its own on a copy of the current state, and returns that task. The
task's value is the result of {name}`act`, or {name}`none` when {name}`act` throws an exception.

A snapshot task reports the task's messages and its exception. The task stops when the current
cancellation token is set.
-/
private def inTask (desc : String) (act : TermElabM α) : TermElabM (Task (Option α)) := do
  let metaCtx ← readThe Meta.Context
  let metaSt ← getThe Meta.State
  let termCtx ← readThe Term.Context
  let termSt ← getThe Term.State
  let promise ← IO.Promise.new
  let cancelTk? := (← readThe Core.Context).cancelTk?
  let run ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk?) (desc := desc) fun () => do
    try
      let (a, _) ← (act.run termCtx termSt).run' metaCtx metaSt
      promise.resolve (some a)
    finally
      promise.resolve none
  let snap ← BaseIO.asTask (run ())
  Core.logSnapshotTask { stx? := none, reportingRange := .skip, cancelTk?, task := snap }
  return promise.resultD none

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

The highlighted code is computed in a task of its own, so the function returns before it is done.
It consists of each command's code highlighted by itself, with the non-silent messages that start in
its text. A reused command keeps its highlighted code when the previous elaboration had highlighted
it by the time this one's highlighting starts.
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
  -- The text before the code isn't part of the first command's leading whitespace.
  let pstate : Parser.ModuleParserState :=
    { pos := startPos, recovering := false, leadingStartPos? := none }
  let highlighted ← IO.mkRef #[]
  let oldHighlighted ← IO.mkRef none
  let oldFirstCommand ← IO.mkRef none
  let (snap, isReported) ← Incremental.withCodeBlockSnapshot fun (old? : Option LeanCodeSnapshot) => do
    let oldFirst? ← old?.mapM fun old => return (old.ictx, ← IO.wait old.first.task)
    oldFirstCommand.set (oldFirst?.map (·.2))
    oldHighlighted.set (old?.map (·.highlighted))
    let first ← Language.Lean.processCommands ictx pstate cmdState oldFirst?
    return {
      diagnostics := .empty, ictx, messageReporting, highlighted
      first := { stx? := some (Syntax.ofRange ⟨startPos, endPos⟩), task := first, cancelTk? := none } }
  -- The commands aren't cancelled with the code block: the next version may reuse them. Lean's
  -- command processing in the next version cancels the commands from the first changed one on, and
  -- a version that doesn't use them cancels the whole snapshot.
  let cancelTk? := (← readThe Core.Context).cancelTk?
  let snaps ← chain (← IO.wait snap.first.task)
  let commands ← snaps.mapM fun s => return (s, ← finishedCommand s)
  if let some tk := cancelTk? then
    if ← tk.isSet then throwInterruptException
  traceLeanCodeRecord startPos endPos snaps (← oldFirstCommand.get)
  let some (last, _) := commands.back?
    | throwError "Lean's command processing returned no command"
  let finalState := (← IO.wait last.elabSnap.resultSnap.task).cmdState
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
  let oldHighlighted ← oldHighlighted.get
  -- The non-silent messages, each with the index of the command that logged it.
  let logged := commands.zipIdx.flatMap fun ((_, cmd), i) =>
    cmd.messages.filterMap fun msg => if msg.isSilent then none else some (i, msg)
  let plain := Highlighted.text (startPos.extract ictx.inputString endPos)
  let joined ← (inTask "highlighting" do
    -- The old code block's highlighting is taken as far as it is done when the highlighting starts.
    let old ← oldHighlighted.mapM (·.get)
    withEnv finalState.env do
      highlightCommands startPos endPos config.binderIds commands
        logged (old.getD #[]) highlighted
    return (← highlighted.get).foldl (· ++ ·.highlighted) .empty : TermElabM _)
  return {
    commands := commands.map (·.2), cmdState := { finalState with messages := {} }
    highlighted := joined.map (sync := true) (·.getD plain) }
