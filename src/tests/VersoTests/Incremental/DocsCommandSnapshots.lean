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
public meta import VersoTests.Incremental.Promises

set_option doc.verso true

/-!
Tests of the snapshots through which a {lit}`#docs` command reports its children: the child that
starts the document, a child for each top-level block, and the child that closes the document's
parts, checks its links and footnotes and defines its constant.

A failure means that a block is reused after a change to the genre, the name or the title, that the
old command's snapshots aren't cancelled when the document can't be started, or that messages are
out of the text's order. It can also mean that without snapshots, as on the command line, the
command doesn't report the messages of every block and those given when the document is finished.
The tests elaborate documents with Lean's incremental processing of commands, under the options of
the language server or of the command line.
-/

namespace Verso.Tests.Incremental.DocsCommandSnapshots

open Lean Elab Command Language
open Verso.Doc.Elab.Incremental (CommandChildrenSnapshot)
open Verso.Tests.Incremental.Promises (cancelled waitInTime)

/-- The options of the language server, under which commands are reused and run asynchronously. -/
public meta def serverOptions : CommandElabM Options := do
  -- Lean's command-line driver sets `internal.cmdlineSnapshots`. With it set, snapshots don't keep
  -- commands' syntax, so no command is reused.
  return (← getOptions).setBool `internal.cmdlineSnapshots false |>.setBool `Elab.async true

/--
Elaborates {name}`input` as commands in the current environment with the options {name}`opts`,
reusing the results of the commands of {name}`old?` that are unchanged. Throws an error when the
elaboration and its snapshot tasks haven't finished within a minute.
-/
public meta def elabInputWith (opts : Options) (input : String) (old? : Option IncrementalState) :
    CommandElabM IncrementalState := do
  let elaboration ← BaseIO.asTask (prio := .dedicated) <|
    IO.processCommandsIncrementally (Parser.mkInputContext input "Input.lean") {}
      (Command.mkState (← getEnv) {} opts) old?
  waitInTime elaboration "the elaboration of the commands"

/--
Elaborates {name}`input` as commands in the current environment with the options of the language
server, reusing the results of the commands of {name}`old?` that are unchanged.
-/
public meta def elabInput (input : String) (old? : Option IncrementalState) :
    CommandElabM IncrementalState := do
  elabInputWith (← serverOptions) input old?

/--
Finds the {name}`CommandChildrenSnapshot` of the first {lit}`#docs` command of {name}`st`.

The result is {name}`none` when {name}`st` has no {lit}`#docs` command, or when the command failed
before it ran its children.
-/
meta def docsParent (st : IncrementalState) : Option CommandChildrenSnapshot := Id.run do
  let mut snap := st.initialSnap
  repeat
    if snap.stx[0] matches .atom _ "#docs" then
      return snap.elabSnap.elabSnap.get.toTyped? CommandChildrenSnapshot
    match snap.nextCmdSnap? with
    | some next => snap := next.task.get
    | none => break
  return none

/-
After the title of a `#docs` document changes and keeps its length, the document has the new title.
The blocks' positions are unchanged, but the blocks aren't reused. A reused block would restore the
old title, which is part of the state that is saved after each block.
-/
/-- info: the document's title: "Moss!" -/
#test_msgs in
run_cmd do
  let docs (title : String) :=
    s!"#docs (Verso.Doc.Genre.none) trees \"{title}\" :=\n:::::::\n\
      Oaks grow slowly.\n\nMoss covers the stones.\n:::::::\n\n#eval trees.toPart.titleString\n"
  let old ← elabInput (docs "Trees") none
  let new ← elabInput (docs "Moss!") (some old)
  let messages ← new.commandState.messages.toArray.mapM (·.data.toString)
  logInfo m!"the document's title: {", ".intercalate messages.toList}"

/--
Whether the environment of {name}`st` has a constant whose name extends {name}`n`, other than
{name}`n` itself. A private constant counts with its name in the source.
-/
meta def hasConstantUnder (st : IncrementalState) (n : Name) : Bool :=
  st.commandState.env.constants.map₂.toList.any fun (c, _) =>
    let c := privateToUserName c
    c != n && n.isPrefixOf c

/-
After the name of a `#docs` document changes and keeps its length, its block definitions, which are
the definitions compiled for its blocks, are named under the new name. The blocks' positions are
unchanged, but the blocks aren't reused, since their definitions were created under the old name.
-/
/-- info: block definitions under the old name: false, under the new name: true -/
#test_msgs in
run_cmd do
  let docs (name : String) :=
    s!"#docs (Verso.Doc.Genre.none) {name} \"Trees\" :=\n:::::::\n\
      Oaks grow slowly.\n\nMoss covers the stones.\n:::::::\n"
  let old ← elabInput (docs "trees") none
  let new ← elabInput (docs "roots") (some old)
  logInfo m!"block definitions under the old name: {hasConstantUnder new `trees}, \
    under the new name: {hasConstantUnder new `roots}"

/-
After an edit that makes the genre of a `#docs` document unknown, the snapshots of the old command's
children are cancelled. The new command fails before it elaborates any child.
-/
/-- info: every old child is cancelled: true -/
#test_msgs in
run_cmd do
  let docs (genre : String) :=
    s!"#docs ({genre}) trees \"Trees\" :=\n:::::::\nOaks grow slowly.\n\nMoss covers the stones.\n\
      :::::::\n"
  let old ← elabInput (docs "Verso.Doc.Genre.none") none
  let some oldParent := docsParent old | logInfo "the #docs command has no child snapshots"
  discard <| elabInput (docs "Verso.Doc.Genre.nonx") (some old)
  logInfo m!"every old child is cancelled: {(← cancelled oldParent).all id}"

/-- The texts of the messages in the finished snapshots of {name}`t`. -/
meta partial def reportedMessages (t : SnapshotTree) : IO (Array String) := do
  let mut messages ← t.element.diagnostics.msgLog.toArray.mapM (·.data.toString)
  for c in t.children do
    if ← IO.hasFinished c.task then
      messages := messages ++ (← reportedMessages c.get)
  return messages

/--
Waits for every snapshot task of {name}`t`. When a task hasn't finished within a minute, throws an
error with the description of the snapshot that lists the task.
-/
public meta partial def waitForAll (t : SnapshotTree) : IO Unit := do
  for c in t.children do
    waitForAll (← waitInTime c.task s!"a snapshot task under the snapshot {t.element.desc}")

/-
In the snapshots of a `#docs` command, the errors in the document's title come before the errors of
its blocks, as in the text.
-/
/-- info: [No registered role `nosuchrole`., No registered role `nosuchrole2`.] -/
#test_msgs in
run_cmd do
  let input := "#docs (Verso.Doc.Genre.none) trees \"Oaks {nosuchrole}[x]\" :=\n:::::::\n\
    Moss {nosuchrole2}[y].\n:::::::\n"
  let tree := toSnapshotTree (← elabInput input none).initialSnap
  waitForAll tree
  logInfo m!"{← reportedMessages tree}"

/-- Logs the time at which it is elaborated, in nanoseconds, and elaborates to an empty inline. -/
@[role]
public meta def stamp : Verso.Doc.Elab.RoleExpanderOf Unit
  | (), _ => do
    logInfo m!"stamped at {← IO.monoNanosNow}"
    ``(Verso.Doc.Inline.concat #[])

/-- The messages in the finished snapshots of {name}`t`, each with its line and the stamps' times. -/
meta partial def reportedLines (t : SnapshotTree) : IO (Array (Nat × String)) := do
  let mut messages ← t.element.diagnostics.msgLog.toArray.mapM fun m =>
    return (m.pos.line, ← m.data.toString)
  for c in t.children do
    if ← IO.hasFinished c.task then
      messages := messages ++ (← reportedLines c.get)
  return messages

/-- The messages that the snapshots of {name}`st` report once they are finished. -/
meta def finishedLines (st : IncrementalState) : IO (Array (Nat × String)) := do
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  reportedLines tree

/-
An edit of the same length that adds a line between the first two top-level blocks of a `#docs`
command reuses the first block, and the second block's messages are on a fresh elaboration's lines.
-/
/-- info: first block reused: true, same lines: true -/
#test_msgs in
run_cmd do
  -- The texts between the blocks have the same length, and the second has one more line break.
  let docs (gap : String) := s!"open Verso.Tests.Incremental.DocsCommandSnapshots\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n\
    Oaks \{stamp}[] grow slowly.\n{gap}Moss \{nosuchrole}[x] covers the stones.\n:::::::\n"
  let old ← elabInput (docs "\n \n") none
  let before ← finishedLines old
  let after ← finishedLines (← elabInput (docs "\n\n\n") (some old))
  let fresh ← finishedLines (← elabInput (docs "\n\n\n") none)
  let stamps (ms : Array (Nat × String)) := ms.filter (·.2.startsWith "stamped at")
  let withoutTimes (ms : Array (Nat × String)) :=
    ms.map fun (l, m) => (l, if m.startsWith "stamped at" then "stamped" else m)
  logInfo m!"first block reused: {!(stamps before).isEmpty && stamps before == stamps after}, \
    same lines: {withoutTimes after == withoutTimes fresh}"

/-- The line, column, severity and text of the message {name}`m`. -/
meta def describeMessage (m : Message) : IO String := do
  let severity := match m.severity with
    | .error => "error"
    | .warning => "warning"
    | .information => "info"
  return s!"{m.pos.line}:{m.pos.column} {severity}: {← m.data.toString}"

/-- The line, column, severity and text of each message of {name}`st`. -/
meta def describeMessages (st : IncrementalState) : IO (Array String) :=
  st.commandState.messages.toArray.mapM describeMessage

/-
Without snapshots, as on the command line, a `#docs` document with a parse error in one block
reports the errors of its other blocks and its undefined link. These are the messages that the
language server reports for the document.
-/
/--
info: 5:23 error: unexpected newline; expected '*' to close bold text
3:6 error: No registered role `nosuchrole`.
7:8 error: No registered role `nosuchrole2`.
3:34 error: No definition for link [nowhere]
-/
#test_msgs in
run_cmd do
  let input := "#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n\
    Oaks {nosuchrole}[x] and [a link][nowhere].\n\nMoss *unclosed emphasis\n\n\
    Leaves {nosuchrole2}[y].\n:::::::\n"
  let opts := (← getOptions).setBool `internal.cmdlineSnapshots true
  logInfo ("\n".intercalate (← describeMessages (← elabInputWith opts input none)).toList)

/--
Elaborates the commands of {name}`input` one after another in the current environment without a
snapshot bundle, as Lean elaborates a command that is nested in another. Returns the line, column,
severity and text of each message.

The current environment and messages are unchanged afterwards.
-/
meta def elabCommandsWithoutSnapshots (input : String) : CommandElabM (Array String) :=
  withoutModifyingEnv do
  let ictx := Parser.mkInputContext input "Input.lean"
  let saved ← modifyGet fun st => (st.messages, { st with messages := {} })
  withReader ({ · with fileMap := ictx.fileMap, fileName := "Input.lean", snap? := none }) do
    let mut parserState : Parser.ModuleParserState := {}
    repeat
      let scope := (← get).scopes.head!
      let pmctx : Parser.ParserModuleContext := {
        env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
      let (stx, s, parseMessages) := Parser.parseCommand ictx pmctx parserState {}
      parserState := s
      modify fun st => { st with messages := st.messages ++ parseMessages }
      if Parser.isTerminalCommand stx then break
      elabCommand stx
  let messages ← modifyGet fun st => (st.messages, { st with messages := saved })
  messages.toArray.mapM (describeMessage ·)

/--
Two {lit}`#docs` documents, the second of which has a title that doesn't parse, followed by commands
that show the second document's title and content.
-/
meta def malformedSecondTitle : String :=
  "#docs (Verso.Doc.Genre.none) firstDoc \"First title\" :=\n:::::::\nFirst paragraph.\n:::::::\n\n\
  #docs (Verso.Doc.Genre.none) secondDoc \"*unclosed\" :=\n:::::::\nSecond paragraph.\n:::::::\n\n\
  #eval secondDoc.toPart.titleString\n#eval secondDoc.toPart.content\n"

/-
In the snapshots of a `#docs` command after another `#docs` command, a title that doesn't parse is
reported, and the document is defined with an empty title and only its own blocks.
-/
/--
info: (6, Failed to parse Verso markup:
  6:49: unterminated bold text; expected '*')
(11, "")
(12, #[Verso.Doc.Block.para #[Verso.Doc.Inline.text "Second paragraph."]])
-/
#test_msgs in
run_cmd do
  let lines ← finishedLines (← elabInput malformedSecondTitle none)
  logInfo ("\n".intercalate (lines.map toString).toList)

/-
Without snapshots, a `#docs` command after another `#docs` command reports a title that doesn't
parse, and the document is defined with an empty title and only its own blocks.
-/
/--
info: 6:49 error: Failed to parse Verso markup:
  6:49: unterminated bold text; expected '*'
11:0 info: ""
12:0 info: #[Verso.Doc.Block.para #[Verso.Doc.Inline.text "Second paragraph."]]
-/
#test_msgs in
run_cmd do
  logInfo ("\n".intercalate (← elabCommandsWithoutSnapshots malformedSecondTitle).toList)
