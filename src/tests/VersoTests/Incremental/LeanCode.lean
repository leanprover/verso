/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoManual
import VersoBlog
import Lean.Language.Lean.Util
import VersoTests.Incremental.Children.Reuse
import VersoTests.Incremental.InfoTrees
import VersoTests.Incremental.Progress
import VersoTests.Incremental.LeanCodeWatch

/-!
Tests of the incremental elaboration of the manual's {lit}`lean` code blocks in the language server.
A failure means that a command or tactic before an edit is elaborated again, that a command's
messages or proof states are reported only when its code block is done, or that an edited
document's value or messages differ from those of a fresh elaboration.

The tests elaborate {lit}`#docs` documents with Lean's incremental processing of commands under the
options of the language server. A command or tactic whose stamp is the same before and after an
edit was reused.
-/

namespace Verso.Tests.Incremental.LeanCode

open Lean Elab Command Language Language.Lean
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt docsCommand elabVersionWithSnapshotsOf
  versionsNotReturnedWithin)
open Verso.Tests.Incremental.InfoTrees (finalInfoTrees reportedInfoTrees)
open Verso.Tests.Incremental.Progress (markedLines pause pausePromises progress whilePaused)
open Verso.Tests.Incremental.Promises (waitInTime)
open Verso.Doc.Elab.Incremental (CommandChildrenSnapshot)

/--
Logs the time at which it is elaborated, in nanoseconds, in a silent message, which highlighted code
doesn't show.
-/
elab "#stamp " n:num : command => do
  logAt (← getRef) m!"stamped at {← IO.monoNanosNow} by {n.getNat}" .information (isSilent := true)

/--
Logs the time at which it is elaborated, in nanoseconds, in a silent message, which highlighted code
doesn't show.
-/
elab "stamp_tac " n:num : tactic => do
  logAt (← getRef) m!"stamped at {← IO.monoNanosNow} by {n.getNat}" .information (isSilent := true)

/-- Pauses the elaboration as the {lit}`pauseHere` role does. -/
elab "#pauseHere" : command => pause

/-- Pauses the elaboration as the {lit}`pauseHere` role does. -/
elab "pause_here" : tactic => pause

/-- A {lit}`#docs` document of the manual genre with the given blocks. -/
def manualDocs (blocks : String) : String :=
  s!"open Verso.Stem.InlineLean Verso.Tests.Incremental.Progress \
    Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.LeanCode\n\n\
    #docs (Verso.Genre.Manual) leanDoc \"Lean\" :=\n:::::::\n{blocks}:::::::\n"

/-- The numbers of the stamps that the messages {name}`messages` contain, by their texts. -/
def stamps (messages : Array (Position × String)) : Array (Nat × String) :=
  messages.filterMap fun (_, m) =>
    if m.startsWith "stamped at" then
      (m.splitOn " by ")[1]?.bind (·.toNat?) |>.map (·, m)
    else none

/-- The numbers of the stamps that are the same in {name}`before` and {name}`after`, in order. -/
def sameStamps (before after : Array (Position × String)) : Array Nat :=
  let old := stamps before
  let same := stamps after |>.filterMap fun (n, m) => if old.contains (n, m) then some n else none
  same.qsort (· < ·)

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and returns the messages that
the snapshots report after each, with the state after the edit.
-/
def elabEdit (old new : String) :
    CommandElabM
      (Array (Position × String) × Array (Position × String) × IncrementalState) := do
  let before ← elabInput old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInput new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree, after)

/--
The texts of the messages in Verso's message log after each top-level block of the first
{lit}`#docs` command of {name}`st`, reported or not, without stamps.
-/
def logged (st : IncrementalState) : IO (Array (Array String)) := do
  let some cmd := docsCommand st | return #[]
  let some parent := cmd.elabSnap.elabSnap.get.toTyped? CommandChildrenSnapshot | return #[]
  parent.children.mapM fun c => do
    let texts ← c.task.get.diagnostics.msgLog.reportedPlusUnreported.toArray.mapM (·.data.toString)
    return texts.filter (!·.startsWith "stamped at")

/--
The values of the document's constant {lit}`leanDoc` in {name}`env` and of every constant of the
elaborated input that it uses, at any depth, in the order in which they are found.

The document's value refers to its blocks' definitions by name, so two documents are the same only
when these values are.
-/
def docValuesIn (env : Environment) : Option (Array (Name × Expr)) := Id.run do
  let some doc := env.find? `leanDoc |>.bind (·.value?) | return none
  let mut todo := #[(`leanDoc, doc)]
  let mut seen : NameSet := NameSet.empty.insert `leanDoc
  let mut out := #[]
  while h : todo.size > 0 do
    let (n, v) := todo.back
    todo := todo.pop
    out := out.push (n, v)
    for c in v.getUsedConstants do
      unless seen.contains c || (env.getModuleIdxFor? c).isSome do
        seen := seen.insert c
        if let some cv := env.find? c |>.bind (·.value?) then
          todo := todo.push (c, cv)
  return some out

/--
The values of the document's constant {lit}`leanDoc` in {name}`st` and of the constants that it
uses, as {name}`docValuesIn` says.
-/
def docValue (st : IncrementalState) : Option (Array (Name × Expr)) :=
  docValuesIn st.commandState.env

/--
Whether the reported messages, the messages in Verso's log and the document's values, as
{name}`docValue` gives them, after an edit equal those of a fresh elaboration of the edited text {name}`new`, not counting stamps.
-/
def sameAsFresh (new : String) (after : Array (Position × String)) (st : IncrementalState) :
    CommandElabM Bool := do
  let fresh ← elabInput new none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  let withoutStamps (ms : Array (Position × String)) :=
    ms.filter (!·.2.startsWith "stamped at") |>.map fun (p, m) => s!"{p}: {m}"
  return withoutStamps after == withoutStamps (← reportedAt freshTree) &&
    (← logged st) == (← logged fresh) && docValue st == docValue fresh && (docValue st).isSome

/-- The lines of a {lit}`lean` block with the stamps {name}`ns`. -/
def stampLines (ns : List Nat) : String :=
  String.join (ns.map (s!"#stamp {·}\n"))

/-
After an edit in the fifth of eight commands of a `lean` block, the first four commands are reused
and the other four are elaborated again.
-/
/--
info: reused: [1, 2, 3, 4]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (five : Nat) := manualDocs s!"```lean\n{stampLines [1, 2, 3, 4, five, 6, 7, 8]}```\n"
  let (before, after, st) ← elabEdit (doc 5) (doc 50)
  logInfo m!"reused: {sameStamps before after}\n\
    same as fresh: {← sameAsFresh (doc 50) after st}"

/-- A theorem whose proof has the tactics {name}`tactics`, each on a line of its own. -/
def proof (tactics : List String) : String :=
  "theorem stamped : True := by\n" ++ String.join (tactics.map (s!"  {·}\n"))

/-
After an edit in the third of four tactics of a proof, the command before the proof and the first
two tactics are reused.
-/
/--
info: reused: [0, 1, 2]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (three : Nat) := manualDocs s!"```lean\n#stamp 0\n\
    {proof ["stamp_tac 1", "stamp_tac 2", s!"stamp_tac {three}", "stamp_tac 4", "trivial"]}```\n"
  let (before, after, st) ← elabEdit (doc 3) (doc 30)
  logInfo m!"reused: {sameStamps before after}\n\
    same as fresh: {← sameAsFresh (doc 30) after st}"

/-
A `lean` block in an item of a list reuses its commands before an edit, and so does one in an
incremental directive.
-/
/--
info: in a list item: [1, 2]
same as fresh: true
in a directive: [1, 2]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let item (three : Nat) := manualDocs s!"* Oaks grow slowly.\n\n\
    * Moss covers the stones.\n\n  ```lean\n  #stamp 1\n  #stamp 2\n  #stamp {three}\n  ```\n"
  let (before, after, st) ← elabEdit (item 3) (item 30)
  let inItem ← sameAsFresh (item 30) after st
  let directive (three : Nat) := manualDocs s!":::pauseAfterChildren\nOaks grow slowly.\n\n\
    ```lean\n#stamp 1\n#stamp 2\n#stamp {three}\n```\n:::\n"
  let (before', after', st') ← elabEdit (directive 3) (directive 30)
  logInfo m!"in a list item: {sameStamps before after}\nsame as fresh: {inItem}\n\
    in a directive: {sameStamps before' after'}\n\
    same as fresh: {← sameAsFresh (directive 30) after' st'}"

/-
A `lean` block in a list item that is reused isn't elaborated again, and its error is still
reported and still in Verso's message log.
-/
/--
info: reused: [1]
errors: 1
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (later : String) := manualDocs s!"* Oaks grow slowly.\n\n  ```lean\n  #stamp 1\n  \
    example : Nat := \"x\"\n  ```\n\n* Moss covers the stones {later}.\n"
  let (before, after, st) ← elabEdit (doc "slowly") (doc "in the fall")
  let errors := after.filter (·.2.contains "Type mismatch") |>.size
  logInfo m!"reused: {sameStamps before after}\nerrors: {errors}\n\
    same as fresh: {← sameAsFresh (doc "in the fall") after st}"

/-
A `lean` block that expects an error and names its output reuses its commands, and `leanOutput`
finds the same output and the block reports the same messages as after a fresh elaboration.
-/
/--
info: reused: [1]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (three : Nat) := manualDocs s!"```lean +error (name := out)\n#stamp 1\n\
    example : Nat := \"x\"\n#stamp {three}\n```\n\n```leanOutput out\n\
    Type mismatch\n  \"x\"\nhas type\n  String\nbut is expected to have type\n  Nat\n```\n"
  let (before, after, st) ← elabEdit (doc 3) (doc 30)
  logInfo m!"reused: {sameStamps before after}\n\
    same as fresh: {← sameAsFresh (doc 30) after st}"

/-- Whether the finished snapshots of {name}`first` report a stamp by {name}`n`. -/
def stampReported (first : CommandParsedSnapshot) (n : Nat) : IO Bool := do
  return (stamps (← reportedAt (toSnapshotTree first))).any (·.1 == n)

/-
While the second command of a `lean` block is paused, the first command's message is reported and
the editor doesn't mark the first command's line. The marked lines are the opening fence on line 5,
the paused command on line 7 and everything after it, and line 3 for Lean's command of the
document.
-/
/--
info: while the second command runs: first reported: true, third reported: false, lines: [3, 5, 7, 8, 9, 10, 11]
afterwards: first reported: true, third reported: true, lines: []
-/
#test_msgs in
run_cmd do
  let input := manualDocs "```lean\n#stamp 1\n#pauseHere\n#stamp 3\n```\n"
  let #[running, after] ← whilePaused input 1 fun first => do
      return s!"first reported: {← stampReported first 1}, third reported: \
        {← stampReported first 3}, lines: \
        {markedLines (← progress (.finished none (toSnapshotTree first))) input}"
    | throwError "expected two steps"
  logInfo m!"while the second command runs: {running}\nafterwards: {after}"

/--
The number of goals after the tactic that ends with the first occurrence of {name}`part` in
{name}`text`, as the language server finds them in the snapshots of
{name}`first`, or {name}`none` when it finds no tactic there.
-/
partial def goalsAfter (first : CommandParsedSnapshot) (text part : String) : IO (Option Nat) := do
  let fileMap := FileMap.ofString text
  let pos := (text.find part).offset.offsetBy part.rawEndPos
  let some cmd := findCmd? first pos | return none
  -- The language server's goal request folds over the command's snapshots in this way.
  let t := toSnapshotTree cmd.elabSnap |>.foldSnaps [] fun snap goals => Id.run do
    let some stx := snap.stx? | return .pure (goals, .proceed (foldChildren := false))
    let some range := stx.getRange? (canonicalOnly := true)
      | return .pure (goals, .proceed (foldChildren := true))
    let some trailing := stx.getTrailingTailPos? (canonicalOnly := true)
      | return .pure (goals, .proceed (foldChildren := true))
    unless fileMap.rangeContainsHoverPos ⟨range.start, trailing⟩ pos (includeStop := true) do
      return .pure (goals, .proceed (foldChildren := false))
    return snap.task.map (sync := true) fun tree =>
      match tree.element.infoTree? with
      | some infoTree =>
        let found := infoTree.goalsAt? fileMap pos
        if found.isEmpty then (goals, .proceed (foldChildren := true)) else (found, .done)
      | none => (goals, .proceed (foldChildren := true))
  let found ← waitInTime t "the goal request"
  return found.head?.map (·.tacticInfo.goalsAfter.length)
where
  findCmd? (s : CommandParsedSnapshot) (pos : String.Pos.Raw) : Option CommandParsedSnapshot :=
    if (s.stx.getRange?.any (·.contains pos)) then some s
    else s.nextCmdSnap?.bind fun next => findCmd? next.task.get pos

/-
While the second tactic of a proof is paused, the proof state after the first tactic is found, and
the editor marks the proof's lines as in a Lean file. The proof state has two goals, and the marked
lines are the theorem's first line on line 6 and the proof from the paused tactic on line 8 on, but
not the finished first tactic on line 7. The opening fence on line 5, the rest of the document and
line 3 for Lean's command of the document are marked too.
-/
/--
info: while the second tactic runs: goals after the first: (some 2), lines: [3, 5, 6, 8, 9, 10, 11, 12, 13]
-/
#test_msgs in
run_cmd do
  let input := manualDocs s!"```lean\n\
    theorem paused : 1 = 1 ∧ 2 = 2 := by\n  constructor\n  pause_here\n  rfl\n  rfl\n```\n"
  let #[running, _] ← whilePaused input 1 fun first => do
      return s!"goals after the first: {← goalsAfter first input "constructor"}, lines: \
        {markedLines (← progress (.finished none (toSnapshotTree first))) input}"
    | throwError "expected two steps"
  logInfo m!"while the second tactic runs: {running}"

/-! # Highlighting in a Task of Its Own -/

/-- A type whose name is printed by {name}`delabWatched`. -/
def Watched : Type := Nat

/-- A constant of type {name}`Watched`, whose highlighting prints its type. -/
def watchedValue : Watched := (0 : Nat)

open PrettyPrinter.Delaborator in
/--
Counts its runs in {name}`watchedPrints` and pauses as the {lit}`pauseHere` role does, and then
either throws a runtime exception, as {name}`watchedFails` says, or leaves the printing of
{name}`Watched` to the other delaborators. Highlighting runs it when it shows the type of
{name}`watchedValue`.
-/
@[delab app.Verso.Tests.Incremental.LeanCode.Watched]
def delabWatched : Delab := do
  watchedPrints.modify (· + 1)
  pause
  if ← watchedFails.get then throwMaxRecDepthAt (← getRef)
  failure

/--
The values of the document's constant {lit}`leanDoc` and of the constants that it uses after the
commands from {name}`first`, or {name}`none` when they aren't finished.
-/
partial def docValueAfter (first : CommandParsedSnapshot) : BaseIO (Option (Array (Name × Expr))) := do
  match first.nextCmdSnap? with
  | some next => if ← IO.hasFinished next.task then docValueAfter next.task.get else return none
  | none =>
    let result := first.elabSnap.resultSnap.task
    unless ← IO.hasFinished result do return none
    return docValuesIn result.get.cmdState.env

/--
Waits until the first {name}`n` top-level blocks of the {lit}`#docs` command after the command
{name}`first` are elaborated, or throws an exception after a minute. The command's first child is
its header, which isn't a block.
-/
def waitForBlocks (first : CommandParsedSnapshot) (n : Nat) : IO Unit := do
  let some next := first.nextCmdSnap? | throw <| .userError "expected a second command"
  let cmd ← waitInTime next.task "the document's command"
  let blocks ← waitInTime cmd.elabSnap.elabSnap.task
    "the document's elaboration"
  let some parent := blocks.toTyped? CommandChildrenSnapshot
    | throw <| .userError "expected the snapshot of the document's blocks"
  for c in parent.children.extract 1 (n + 1) do
    discard <| waitInTime c.task.task "a block"

/--
A document whose `lean` block highlights {name}`watchedValue` and whose paragraph after it has the
stamp {name}`n`.
-/
def watchedDoc (n : Nat) : String :=
  manualDocs s!"```lean\nexample := Verso.Tests.Incremental.LeanCode.watchedValue\n```\n\n\
    Oaks grow slowly \{stamp}[] {n}.\n"

/-
While the highlighting of a `lean` block is paused, the paragraph after it is elaborated and its
message is reported. The document's value is the same as when the highlighting doesn't pause.
-/
/--
info: while the highlighting runs: the paragraph's stamp is reported: true
the same value as without pausing: true
-/
#test_msgs in
run_cmd do
  let input := watchedDoc 1
  let fresh ← elabInput input none
  waitForAll (toSnapshotTree fresh.initialSnap)
  let #[running, value] ← whilePaused input 1 fun first => do
      waitForBlocks first 2
      return ((← reportedAt (toSnapshotTree first)).any (·.2.startsWith "stamped at"),
        ← docValueAfter first)
    | throwError "expected two steps"
  logInfo m!"while the highlighting runs: the paragraph's stamp is reported: {running.1}\n\
    the same value as without pausing: {value.2 == docValue fresh && value.2.isSome}"

/--
Whether a string literal in the value of the document's constant {lit}`leanDoc` in {name}`st`, or
of a constant that it uses, contains {name}`part`.
-/
def valueHasText (st : IncrementalState) (part : String) : Bool :=
  (docValue st).any fun values => values.any fun (_, e) =>
    (e.find? fun | .lit (.strVal s) => (s.splitOn part).length > 1 | _ => false).isSome

/-
After an edit that Lean's parser reads with the syntax of the old text up to a parse error, the
highlighted code and Verso's message log have the parse error of the edited text, as a fresh
elaboration does. Lean reuses the command with its old parse error, which the editor shows.
-/
/--
info: the parse error of the edited text in the value: true
the value and Verso's log as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (s : String) :=
    manualDocs s!"```lean\nexample : True {s}theorem t : True := trivial\n```\n"
  let (_, _, st) ← elabEdit (doc "") (doc ":")
  let fresh ← elabInput (doc ":") none
  waitForAll (toSnapshotTree fresh.initialSnap)
  logInfo m!"the parse error of the edited text in the value: \
      {valueHasText st "unexpected token ':'"}\n\
    the value and Verso's log as fresh: \
      {(← logged st) == (← logged fresh) && docValue st == docValue fresh && (docValue st).isSome}"

/-
When the highlighting of a `lean` block fails, its error is reported at the command, and the
document is still defined, with the code as plain text, whose line is in the value as it is.
-/
/--
info: errors: [maximum recursion depth has been reached
 use `set_option maxRecDepth <num>` to increase limit
 use `set_option diagnostics true` to get diagnostic information]
document defined: true
code as plain text: true
-/
#test_msgs in
run_cmd do
  watchedFails.set true
  try
    let st ← elabInput (watchedDoc 1) none
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    let errors := (← reportedAt tree).filter (·.2.startsWith "maximum") |>.map (·.2)
    logInfo m!"errors: {errors}\ndocument defined: {(docValue st).isSome}\n\
      code as plain text: \
      {valueHasText st "example := Verso.Tests.Incremental.LeanCode.watchedValue"}"
  finally
    watchedFails.set false

/-- The messages in the finished snapshots of {name}`t`, each with its range. -/
partial def reportedWithRanges (t : SnapshotTree) : IO (Array String) := do
  let mut out ← t.element.diagnostics.msgLog.toArray.mapM fun m =>
    return s!"{m.pos}-{m.endPos}: {← m.data.toString}"
  for c in t.children do
    if ← IO.hasFinished c.task then out := out ++ (← reportedWithRanges c.get)
  return out

/-
After an edit that appends commands to a `lean` block whose first command's highlighting fails, the
reported messages and their ranges equal those of a fresh elaboration.
-/
/--
info: highlighting errors: 1
same as fresh: true
-/
#test_msgs in
run_cmd do
  watchedFails.set true
  try
    let doc (more : String) := manualDocs
      s!"```lean\nexample := Verso.Tests.Incremental.LeanCode.watchedValue\n#check 2\n{more}```\n"
    let new := doc "#check 3\n#check Nat\n"
    let before ← elabInput (doc "") none
    waitForAll (toSnapshotTree before.initialSnap)
    let after ← elabInput new (some before)
    let afterTree := toSnapshotTree after.initialSnap
    waitForAll afterTree
    let fresh ← elabInput new none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    let reported ← reportedWithRanges afterTree
    logInfo m!"highlighting errors: {(reported.filter (·.contains "maximum recursion")).size}\n\
      same as fresh: {reported == (← reportedWithRanges freshTree)}"
  finally
    watchedFails.set false

/-
After an edit after a `lean` block whose highlighting is still running, the next version of the
document reuses the block and its running highlighting, which then runs once in all.
-/
/--
info: highlighting runs once: true
the same value as a fresh elaboration: true
-/
#test_msgs in
run_cmd do
  watchedPrints.set 0
  let fresh ← elabInput (watchedDoc 2) none
  waitForAll (toSnapshotTree fresh.initialSnap)
  let printsInOneRun ← watchedPrints.get
  let started ← IO.Promise.new
  let resume ← IO.Promise.new
  pausePromises.set (some (started, resume))
  watchedPrints.set 0
  try
    let ictx := Parser.mkInputContext (watchedDoc 1) "Input.lean"
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let first ← waitInTime (← processCommands ictx {} state)
    discard <| waitInTime started.result? "the pause"
    pausePromises.set none
    let ictx' := Parser.mkInputContext (watchedDoc 2) "Input.lean"
    let first' ← waitInTime
      (← processCommands ictx' {} state (some (ictx, first)))
    resume.resolve ()
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    logInfo m!"highlighting runs once: {(← watchedPrints.get) == printsInOneRun}\n\
      the same value as a fresh elaboration: \
      {(← docValueAfter first') == docValue fresh && (docValue fresh).isSome}"
  finally
    resume.resolve ()
    pausePromises.set none

/-- A type whose number is recorded by {name}`delabMarked`. -/
def Marked (_ : Nat) : Type := Nat

/-- A constant of type {lean}`Marked n`, whose highlighting prints its type. -/
def marked (n : Nat) : Marked n := (0 : Nat)

open PrettyPrinter.Delaborator in
/--
Records the number of a {name}`Marked` type in {name}`markedPrints`, pauses as the {lit}`pauseHere`
role does when the number is 4 or more, and leaves the printing to the other delaborators.
-/
@[delab app.Verso.Tests.Incremental.LeanCode.Marked]
def delabMarked : Delab := do
  let some n := (← SubExpr.getExpr).getAppArgs[0]?.bind (·.nat?) | failure
  markedPrints.modify (·.push n)
  if n ≥ 4 then pause
  failure

/-- A document whose `lean` block highlights {lean}`marked 1` to {lean}`marked 3` and {name}`last`. -/
def markedDoc (last : Nat) : String :=
  manualDocs s!"```lean\n\
    example := Verso.Tests.Incremental.LeanCode.marked 1\n\
    example := Verso.Tests.Incremental.LeanCode.marked 2\n\
    example := Verso.Tests.Incremental.LeanCode.marked 3\n\
    example := Verso.Tests.Incremental.LeanCode.marked {last}\n```\n"

/-
The commands of a `lean` block before an edit are highlighted once in all, also when later
versions of the document start while the highlighting of earlier versions runs. Each of the three
versions edits the block's last command, and the last version's value equals that of a fresh
elaboration.
-/
/--
info: the first three commands are highlighted once: true
the last commands highlighted: [4, 40, 400]
the same value as a fresh elaboration: true
-/
#test_msgs in
run_cmd do
  markedPrints.set #[]
  let fresh ← elabInput (markedDoc 400) none
  waitForAll (toSnapshotTree fresh.initialSnap)
  let printsOfFirst := (← markedPrints.get).filter (· < 4)
  markedPrints.set #[]
  let pauses ← (Array.range 2).mapM fun _ =>
    return ((← IO.Promise.new, ← IO.Promise.new) : _ × _)
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let mut old? := none
    let mut versions := #[]
    for (last, pause?) in [(4, pauses[0]?), (40, pauses[1]?), (400, none)] do
      pausePromises.set pause?
      let ictx := Parser.mkInputContext (markedDoc last) "Input.lean"
      let first ← waitInTime (← processCommands ictx {} state old?)
      if let some (started, _) := pause? then
        discard <| waitInTime started.result? s!"the pause at {last}"
      else
        waitForAll (toSnapshotTree first)
      versions := versions.push first
      old? := some (ictx, first)
    pausePromises.set none
    for (_, resume) in pauses do resume.resolve ()
    for first in versions do waitForAll (toSnapshotTree first)
    let prints ← markedPrints.get
    let lastValue ← match versions.back? with
      | some first => docValueAfter first
      | none => pure none
    logInfo m!"the first three commands are highlighted once: \
        {prints.filter (· < 4) == printsOfFirst}\n\
      the last commands highlighted: {(prints.filter (· ≥ 4)).toList.eraseDups}\n\
      the same value as a fresh elaboration: \
        {lastValue == docValue fresh && (docValue fresh).isSome}"
  finally
    for (_, resume) in pauses do resume.resolve ()
    pausePromises.set none

/--
A document whose `lean` block highlights {lean}`marked 5`, {lean}`marked 2`, {lean}`marked 3` and
{name}`last`, in this order.
-/
def markedFirstDoc (last : Nat) : String :=
  manualDocs s!"```lean\n\
    example := Verso.Tests.Incremental.LeanCode.marked 5\n\
    example := Verso.Tests.Incremental.LeanCode.marked 2\n\
    example := Verso.Tests.Incremental.LeanCode.marked 3\n\
    example := Verso.Tests.Incremental.LeanCode.marked {last}\n```\n"

/-
After an edit in the last command of a `lean` block, the commands before it keep the highlighting of
the previous version, also when that highlighting hasn't finished. The previous version's
highlighting is paused in its first command when the edit arrives, and each of the first three
commands is highlighted once in all.
-/
/--
info: the first three commands are highlighted once: true
the same value as a fresh elaboration: true
-/
#test_msgs in
run_cmd do
  markedPrints.set #[]
  let fresh ← elabInput (markedFirstDoc 40) none
  waitForAll (toSnapshotTree fresh.initialSnap)
  let firstThree (prints : Array Nat) := prints.filter (· ∈ [5, 2, 3])
  let printsOfFirst := firstThree (← markedPrints.get)
  markedPrints.set #[]
  let started ← IO.Promise.new
  let resume ← IO.Promise.new
  pausePromises.set (some (started, resume))
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let ictx := Parser.mkInputContext (markedFirstDoc 4) "Input.lean"
    let first ← waitInTime (← processCommands ictx {} state)
    discard <| waitInTime started.result? "the pause"
    pausePromises.set none
    let ictx' := Parser.mkInputContext (markedFirstDoc 40) "Input.lean"
    let first' ← waitInTime (← processCommands ictx' {} state (some (ictx, first)))
    resume.resolve ()
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    logInfo m!"the first three commands are highlighted once: \
        {firstThree (← markedPrints.get) == printsOfFirst}\n\
      the same value as a fresh elaboration: \
        {(← docValueAfter first') == docValue fresh && (docValue fresh).isSome}"
  finally
    resume.resolve ()
    pausePromises.set none

/-- An info tree value that holds a promise, which is dropped once nothing keeps the info tree. -/
structure PromiseInCodeInfoTree where
  promise : IO.Promise Unit
deriving TypeName

/--
Pushes an info leaf that holds a new promise, and adds the promise's result to
{name}`Children.Reuse.resultsOfPromisesInInfoTrees`.
-/
elab "#pushInfoWithWatchedPromise " _n:num : command => do
  let promise ← IO.Promise.new
  Children.Reuse.resultsOfPromisesInInfoTrees.modify (·.push promise.result?)
  pushInfoLeaf <| .ofCustomInfo
    { stx := ← getRef, value := Dynamic.mk ({ promise } : PromiseInCodeInfoTree) }

/-
After several edits of the last command of a `lean` block, the latest snapshots keep the info trees
of only the latest version of the command, also through the highlighting of the block's commands.
-/
/--
info: versions of the command whose info trees are kept: 1, latest state has the #docs command: true
-/
#test_msgs in
run_cmd do
  Children.Reuse.resultsOfPromisesInInfoTrees.set #[]
  let text (i : Nat) := manualDocs s!"```lean\nexample := 1\n#pushInfoWithWatchedPromise {i}\n```\n"
  let mut st ← elabInput (text 0) none
  waitForAll (toSnapshotTree st.initialSnap)
  for i in [1:5] do
    let next ← elabInput (text i) (some st)
    waitForAll (toSnapshotTree next.initialSnap)
    st := next
  -- A promise's result finishes when the last reference to the promise is released.
  let kept : IO Nat := return (← (← Children.Reuse.resultsOfPromisesInInfoTrees.get).filterM
    fun t => return !(← IO.hasFinished t)).size
  let start ← IO.monoMsNow
  while (← kept) > 1 && (← IO.monoMsNow) - start < 5000 do
    IO.sleep 10
  -- The latest state is used here, so that it is kept while the results are read.
  logInfo m!"versions of the command whose info trees are kept: {← kept}, \
    latest state has the #docs command: {(docsCommand st).isSome}"
  Children.Reuse.resultsOfPromisesInInfoTrees.set #[]

/-! # Other Code Blocks That Elaborate Lean Commands -/

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/-- The term of a code block whose value is the JSON of its highlighted code. -/
def highlightedJson (_ : Bool) (hls : Task SubVerso.Highlighting.Highlighted) (_ : Array Syntax)
    (_ : TSyntax k) : Verso.Doc.Elab.DocElabM Term := do
  ``(Verso.Doc.Block.code $(quote (toJson (← IO.wait hls)).compress))

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/-- Elaborates its Lean commands with {name}`elabCommands`, as an incremental expander. -/
@[incremental, code_block]
def leanAgain : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => elabCommands config str highlightedJson

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/--
Elaborates its Lean commands with {name}`elabCommands`, as an incremental expander, and has the text
of their highlighted code as its value.
-/
@[incremental, code_block]
def leanHighlightedText : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => elabCommands config str fun _ hls _ _ => do
    ``(Verso.Doc.Block.code $(quote (← IO.wait hls).toString))

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/-- Elaborates its Lean commands with {name}`elabCommands`, as an expander that isn't incremental. -/
@[code_block]
def leanAgainWhole : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => elabCommands config str highlightedJson

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/--
Elaborates its Lean commands twice with {name}`elabCommands`, as an incremental expander, and has
the second call's value.
-/
@[incremental, code_block]
def leanTwice : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => do
    discard <| elabCommands config str highlightedJson
    elabCommands config str highlightedJson

/-
A code block of another expander that elaborates its commands with `elabCommands` reuses the
commands before an edit only when the expander is incremental, and its highlighted code is the same
as after a fresh elaboration. An incremental expander that calls `elabCommands` twice reuses the
commands only in the first call. Its reused stamps are the first four of the first call, and its
twelve new ones are the other four of the first call and all eight of the second.
-/
/--
info: incremental: #[1, 2, 3, 4]
same as fresh: true
not incremental: #[]
same as fresh: true
two calls: #[1, 2, 3, 4], new stamps: 12
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (name : String) (five : Nat) :=
    manualDocs s!"```{name}\n{stampLines [1, 2, 3, 4, five, 6, 7, 8]}```\n"
  let mut out := #[]
  for (label, name) in [("incremental", "leanAgain"), ("not incremental", "leanAgainWhole"),
      ("two calls", "leanTwice")] do
    let (before, after, st) ← elabEdit (doc name 5) (doc name 50)
    let reused := sameStamps before after
    let new := (stamps after).size - reused.size
    let stampsText := if name == "leanTwice" then s!"{reused}, new stamps: {new}" else s!"{reused}"
    out := out.push s!"{label}: {stampsText}\nsame as fresh: \
      {← sameAsFresh (doc name 50) after st}"
  logInfo (String.intercalate "\n" out.toList)

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/--
Elaborates its Lean commands with {name}`elabCommands`, as an incremental expander, and logs the
source range and text of each command that its continuation receives.
-/
@[incremental, code_block]
def leanCommandRanges : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => elabCommands config str fun shouldShow hls commands str => do
    let text := (← getFileMap).source
    let ranges := commands.filterMap fun c => c.getRange?.map fun r =>
      s!"{r.start}-{r.stop}: {r.start.extract text r.stop}"
    logInfo m!"commands: {ranges}"
    highlightedJson shouldShow hls commands str

/-
The continuation of `elabCommands` receives the syntax of every command of the code block with its
current source range, also after an edit that reuses the first command and a tactic of the second.
-/
/--
info: reused: [1, 2]
commands: [207-215: #stamp 1, 216-271: theorem t : True := by   stamp_tac 2   exact True.intro]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (proof : String) :=
    manualDocs s!"```leanCommandRanges\n#stamp 1\ntheorem t : True := by\n  stamp_tac 2\n  {proof}\n```\n"
  let (before, after, st) ← elabEdit (doc "trivial") (doc "exact True.intro")
  let received := after.filterMap fun (_, m) => if m.startsWith "commands:" then some m else none
  logInfo m!"reused: {sameStamps before after}\n{"\n".intercalate received.toList}\n\
    same as fresh: {← sameAsFresh (doc "exact True.intro") after st}"

/-! # Versions Compared With Fresh Elaborations -/

/--
Elaborates the versions {name}`versions` in order, each with the snapshots of the one before, and
returns for each whether it equals a fresh elaboration, as {name}`sameAsFresh` says.
-/
def versionsSameAsFresh (versions : List String) : CommandElabM (List Bool) := do
  let mut prev : Option IncrementalState := none
  let mut out := #[]
  for v in versions do
    let st ← elabInput v prev
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    out := out.push (← sameAsFresh v (← reportedAt tree) st)
    prev := some st
  return out.toList

/-- A `lean` block with the opening line {name}`head` and the code {name}`code`. -/
def leanBlock (code : String) (head := "lean") : String := s!"```{head}\n{code}```\n\n"

/-
After an edit that keeps a command's length, the command's highlighted code is that of the new
text, and so is the highlighted code of the commands after it.
-/
/--
info: [true, true, true, true]
-/
#test_msgs in
run_cmd do
  logInfo m!"{← versionsSameAsFresh [
    manualDocs (leanBlock "def y := 2\n#check (1 : Nat)\ndef z := y\n"),
    manualDocs (leanBlock "def y := 2\n#check (3 : Nat)\ndef z := y\n"),
    manualDocs (leanBlock "def y := 2\n#check (3 : Int)\ndef z := y\n"),
    manualDocs (leanBlock "def y := 5\n#check (3 : Int)\ndef z := y\n")]}"

/-
After an edit of the text that follows a command that ends Lean's processing of a `lean` block, the
document's value, the reported messages and Verso's message log are those of a fresh elaboration.
The edits keep the text's length.
-/
/--
info: #exit: [true, true, true, true, true]
import Foo: [true, true, true, true, true]
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for terminal in ["#exit", "import Foo"] do
    let doc (rest : String) := manualDocs (leanBlock s!"def a := 1\n{terminal}\n{rest}\n")
    let same ← versionsSameAsFresh
      (["def aaa := 1", "def bbb := 1", "def bbb := 2", "-- bbb := 2", "xyz bbb := 2"].map doc)
    out := out.push s!"{terminal}: {same}"
  logInfo (String.intercalate "\n" out.toList)

/-
After an edit of the text before a `lean` block's first command, the document's value, the reported
messages and Verso's message log are those of a fresh elaboration. The edits change a comment,
replace it by text that doesn't parse and back, and change spaces into line breaks.
-/
/--
info: [true, true, true, true, true, true]
-/
#test_msgs in
run_cmd do
  -- The texts before the first command have the same length, so the commands keep their positions.
  let doc (leading : String) := manualDocs (leanBlock s!"{leading}\ndef lx := 1\n#check lx\n")
  logInfo m!"{← versionsSameAsFresh
    (["-- AAA", "-- BBB", "xxxxxx", "-- BBB", "      ", "\n\n\n\n\n\n"].map doc)}"

/-
The text of a code block's highlighted code is its code, with the text before the first command
once, also after an edit of that text.
-/
/--
info: [true, true, true, true]
-/
#test_msgs in
run_cmd do
  let mut prev := none
  let mut out := #[]
  for leading in ["-- AAA", "xxxxxx", "/- A -/", "\n\n\n\n"] do
    let code := s!"{leading}\ndef lx := 1\n#check lx\n"
    let st ← elabInput (manualDocs (leanBlock code "leanHighlightedText")) prev
    waitForAll (toSnapshotTree st.initialSnap)
    let isCode (e : Expr) := (e.find? fun | .lit (.strVal s) => s == code | _ => false).isSome
    out := out.push ((docValue st).any (·.any (isCode ·.2)))
    prev := some st
  logInfo m!"{out.toList}"

/-
A command after an edit that uses a `variable` binder of a reused command highlights the binder with
the same identity as a fresh elaboration.
-/
/--
info: [true, true, true]
-/
#test_msgs in
run_cmd do
  logInfo m!"{← versionsSameAsFresh [
    manualDocs (leanBlock "variable (vb : Nat)\ndef fb := vb + 1\n#check fb\n"),
    manualDocs (leanBlock "variable (vb : Nat)\ndef fb := vb + 2\n#check fb\n"),
    manualDocs (leanBlock "variable (vb : Nat)\ndef fb := vb + 2\n#check fb vb\n")]}"

/-
A change of a `lean` block's opening line that keeps its length, from `-fresh` to `+fresh`, doesn't
reuse the block's commands, which start from other scopes.
-/
/--
info: [true, true, true]
-/
#test_msgs in
run_cmd do
  let doc (flag : String) := manualDocs (leanBlock "variable (vw : Nat)\n" ++
    leanBlock "def fw := vw + 1\n#check fw\n" s!"lean {flag}fresh")
  logInfo m!"{← versionsSameAsFresh [doc "-", doc "+", doc "-"]}"

/-
An edit in an earlier `lean` block that keeps the text's length doesn't let a later block reuse its
commands, which start from another environment.
-/
/--
info: [true, true, true]
-/
#test_msgs in
run_cmd do
  let doc (n : Nat) := manualDocs (leanBlock s!"def xx := {n}\n" ++ "Text.\n\n" ++
    leanBlock "#check xx\ntheorem tt : xx = 1 := rfl\n")
  logInfo m!"{← versionsSameAsFresh [doc 1, doc 2, doc 1]}"

/--
The messages in the finished snapshots of {name}`t`, each with its line, severity and whether it is
silent, without stamps.
-/
partial def reportedKinds (t : SnapshotTree) : IO (Array (Nat × MessageSeverity × Bool)) := do
  let mut out := #[]
  for m in t.element.diagnostics.msgLog.toArray do
    unless (← m.data.toString).startsWith "stamped at" do
      out := out.push (m.pos.line, m.severity, m.isSilent)
  for c in t.children do
    if ← IO.hasFinished c.task then out := out ++ (← reportedKinds c.get)
  return out

/-
In a `lean +error` block, the language server reports each error as a warning, also an error of a
tactic on line 9, and every message silently, also a tactic's message on line 11.
-/
/--
info: [line 6: warning, silent, line 7: information, silent, line 9: warning, silent, line 11: information, silent]
-/
#test_msgs in
run_cmd do
  let input := manualDocs (leanBlock "example : Nat := \"x\"\n#check 1\n\
    example : Nat := by\n  exact \"x\"\ntheorem tr : True := by\n  trace \"tactic\"\n  trivial\n"
    "lean +error")
  let st ← elabInput input none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  let kinds := (← reportedKinds tree).filter (·.1 ≥ 6) |>.qsort (·.1 < ·.1)
  let describe : Nat × MessageSeverity × Bool → String
    | (l, s, silent) =>
      let severity := match s with
        | .error => "error" | .warning => "warning" | .information => "information"
      s!"line {l}: {severity}{if silent then ", silent" else ""}"
  logInfo m!"{kinds.map describe}"

/-! # Edits While a Command Runs -/

/--
Resolves the first promise of {name}`cancelPromises`, runs until its elaboration is cancelled or a
minute has passed, and resolves the second promise when it was cancelled.
-/
elab "#untilCancelled" : command => do
  let some (started, stopped) ← cancelPromises.get | return
  let some tk := (← read).cancelTk? | return
  started.resolve ()
  let start ← IO.monoMsNow
  while !(← tk.isSet) && (← IO.monoMsNow) - start < 60000 do
    IO.sleep 1
  if ← tk.isSet then stopped.resolve ()

/--
Elaborates {name}`old` until it pauses, and then {name}`new` with the snapshots of {name}`old`.
Returns the first commands of both versions once {name}`old` has resumed and both are finished.
-/
def editWhilePaused (old new : String) :
    CommandElabM (CommandParsedSnapshot × CommandParsedSnapshot) := do
  let started ← IO.Promise.new
  let resume ← IO.Promise.new
  pausePromises.set (some (started, resume))
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let ictx := Parser.mkInputContext old "Input.lean"
    let first ← waitInTime (← processCommands ictx {} state)
    discard <| waitInTime started.result? "the pause"
    pausePromises.set none
    let first' ← waitInTime
      (← processCommands (Parser.mkInputContext new "Input.lean") {} state (some (ictx, first)))
    resume.resolve ()
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    return (first, first')
  finally
    resume.resolve ()
    pausePromises.set none

/--
Whether the messages that the snapshots from {name}`first` report and the document's value equal
those of a fresh elaboration of {name}`input`, not counting stamps, and whether the number of goals
after the tactic that ends with {name}`part` does too.
-/
def sameAsFreshFrom (input part : String) (first : CommandParsedSnapshot) : CommandElabM Bool := do
  let fresh ← elabInput input none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  let withoutStamps (ms : Array (Position × String)) :=
    ms.filter (!·.2.startsWith "stamped at") |>.map fun (p, m) => s!"{p}: {m}"
  let goals ← goalsAfter first input part
  return withoutStamps (← reportedAt (toSnapshotTree first)) == withoutStamps (← reportedAt freshTree)
    && (← docValueAfter first) == docValue fresh && (docValue fresh).isSome
    && goals == (← goalsAfter fresh.initialSnap input part) && goals.isSome

/-
An edit after a command whose proof is paused lets the next version reuse the paused command, which
then finishes as in a fresh elaboration: the later command finds the theorem, and the proof's goals
are found.
-/
/--
info: same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (last : String) := manualDocs s!"```lean\ndef a := 1\n\
    theorem slow : True := by\n  pause_here\n  trivial\n{last}\n```\n"
  let (_, after) ← editWhilePaused (doc "#check a") (doc "#check slow")
  logInfo m!"same as fresh: {← sameAsFreshFrom (doc "#check slow") "pause_here" after}"

/-
An edit in a later command while an earlier command's proof is paused doesn't elaborate the paused
command again: its stamps before and after the edit are the same.
-/
/--
info: reused: [1, 2]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (three : Nat) := manualDocs s!"```lean\n#stamp 1\n\
    theorem paused : True := by\n  stamp_tac 2\n  pause_here\n  trivial\n#stamp {three}\n```\n"
  let (before, after) ← editWhilePaused (doc 3) (doc 30)
  let stampsOf (first : CommandParsedSnapshot) := reportedAt (toSnapshotTree first)
  logInfo m!"reused: {sameStamps (← stampsOf before) (← stampsOf after)}\n\
    same as fresh: {← sameAsFreshFrom (doc 30) "pause_here" after}"

/-
An edit in an earlier command while a later command runs stops the later command.
-/
/--
info: the running command stopped: true
-/
#test_msgs in
run_cmd do
  let doc (one : Nat) := manualDocs s!"```lean\n#stamp {one}\n#untilCancelled\n```\n"
  let started ← IO.Promise.new
  let stopped ← IO.Promise.new
  cancelPromises.set (some (started, stopped))
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let ictx := Parser.mkInputContext (doc 1) "Input.lean"
    let first ← waitInTime (← processCommands ictx {} state)
    discard <| waitInTime started.result? "the running command"
    cancelPromises.set none
    let first' ← waitInTime
      (← processCommands (Parser.mkInputContext (doc 10) "Input.lean") {} state (some (ictx, first)))
    discard <| waitInTime stopped.result? "the cancellation"
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    logInfo m!"the running command stopped: {← stopped.isResolved}"
  finally
    cancelPromises.set none

/--
Elaborates {name}`old` until its command {lit}`#untilCancelled` runs, and then {name}`new` with the
snapshots of {name}`old` until the new version pauses. Returns whether the running command stopped
within a minute while the new version was paused, and then resumes the new version.
-/
def stoppedWhilePaused (old new : String) : CommandElabM Bool := do
  let started ← IO.Promise.new
  let stopped ← IO.Promise.new
  let paused ← IO.Promise.new
  let resume ← IO.Promise.new
  cancelPromises.set (some (started, stopped))
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let ictx := Parser.mkInputContext old "Input.lean"
    let first ← waitInTime (← processCommands ictx {} state)
    discard <| waitInTime started.result? "the running command"
    cancelPromises.set none
    pausePromises.set (some (paused, resume))
    let first' ← waitInTime
      (← processCommands (Parser.mkInputContext new "Input.lean") {} state (some (ictx, first)))
    discard <| waitInTime paused.result? "the pause"
    try discard <| waitInTime stopped.result? catch _ => pure ()
    let stoppedWhilePaused ← stopped.isResolved
    resume.resolve ()
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    return stoppedWhilePaused
  finally
    resume.resolve ()
    cancelPromises.set none
    pausePromises.set none

/-
An edit in a block stops the commands of a later `lean` block while the new version is still
paused in the edited block. The later block is an item of a list, a top-level block of `#docs` or
of `#doc`, or a child of a directive.
-/
/--
info: in a list: true
at the top level of #docs: true
at the top level of #doc: true
in a directive: true
-/
#test_msgs in
run_cmd do
  let item (first : String) := manualDocs s!"* Oaks grow slowly.\n\n  ```lean\n  {first}\n  ```\n\n\
    * Moss covers the stones.\n\n  ```lean\n  #untilCancelled\n  ```\n"
  let inList ← stoppedWhilePaused (item "#stamp 1") (item "#stamp 1\n  #pauseHere")
  let docs (first : String) := manualDocs s!"```lean\n{first}\n```\n\n```lean\n#untilCancelled\n```\n"
  let inDocs ← stoppedWhilePaused (docs "#stamp 1") (docs "#stamp 1\n#pauseHere")
  let doc (first : String) := s!"open Verso.Stem.InlineLean \
    Verso.Tests.Incremental.LeanCode\n\n#doc (Verso.Genre.Manual) \"Lean\" =>\n\n\
    ```lean\n{first}\n```\n\n```lean\n#untilCancelled\n```\n"
  let inDoc ← stoppedWhilePaused (doc "#stamp 1") (doc "#stamp 1\n#pauseHere")
  let directive (first : String) := manualDocs s!":::pauseAfterChildren\nOaks {first} slowly.\n\n\
    ```lean\n#untilCancelled\n```\n:::\n"
  let inDirective ← stoppedWhilePaused (directive "grow") (directive "{pauseHere}[] grow")
  logInfo m!"in a list: {inList}\nat the top level of #docs: {inDocs}\n\
    at the top level of #doc: {inDoc}\nin a directive: {inDirective}"

/-
While a command of a `lean` block is paused, an edit that replaces the paused command lets the next
version finish without waiting for the paused command, and the next version's value equals that of
a fresh elaboration. The command before the paused one is highlighted once in all. The paused
command is the block's last one or comes before another command.
-/
/--
info: last command: finished while paused: true, highlighted once: true, same as fresh: true
before another command: finished while paused: true, highlighted once: true, same as fresh: true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (what, after) in [("last command", ""), ("before another command", "#check 2\n")] do
    let doc (cmd : String) := manualDocs
      s!"```lean\nexample := Verso.Tests.Incremental.LeanCode.marked 1\n{cmd}\n{after}```\n"
    let fresh ← elabInput (doc "#check Nat") none
    waitForAll (toSnapshotTree fresh.initialSnap)
    markedPrints.set #[]
    let started ← IO.Promise.new
    let resume ← IO.Promise.new
    pausePromises.set (some (started, resume))
    try
      let state := Command.mkState (← getEnv) {} (← serverOptions)
      let ictx := Parser.mkInputContext (doc "#pauseHere") "Input.lean"
      let first ← waitInTime (← processCommands ictx {} state)
      discard <| waitInTime started.result? "the pause"
      pausePromises.set none
      let first' ← waitInTime (← processCommands (Parser.mkInputContext (doc "#check Nat") "Input.lean")
        {} state (some (ictx, first)))
      let finished ← try waitForAll (toSnapshotTree first'); pure true catch _ => pure false
      let value ← docValueAfter first'
      resume.resolve ()
      waitForAll (toSnapshotTree first)
      out := out.push s!"{what}: finished while paused: {finished}, highlighted once: \
        {(← markedPrints.get) == #[1]}, same as fresh: {value == docValue fresh && value.isSome}"
    finally
      resume.resolve ()
      pausePromises.set none
  logInfo (String.intercalate "\n" out.toList)

/-
While a command of a `lean` block is paused, an edit in a later block or in a later command of the
block keeps the paused command: it isn't elaborated again, and the result equals a fresh
elaboration. The blocks are in a list or at the top level.
-/
/--
info: edit in a later item: [1, 2]
same as fresh: true
edit in a later top-level block: [1, 2]
same as fresh: true
edit in the paused block: [1, 2]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let paused := "#stamp 1\ntheorem paused : True := by\n  stamp_tac 2\n  pause_here\n  trivial\n"
  let indented := paused.replace "\n" "\n  "
  let item (later : String) := manualDocs s!"* Oaks grow slowly.\n\n  ```lean\n  {indented}```\n\n\
    * Moss covers the stones {later}.\n"
  let docs (later : String) :=
    manualDocs s!"```lean\n{paused}```\n\nMoss covers the stones {later}.\n"
  let inBlock (three : Nat) := manualDocs s!"* Oaks grow slowly.\n\n* Moss.\n\n  ```lean\n  \
    {indented}#stamp {three}\n  ```\n"
  let stampsOf (first : CommandParsedSnapshot) := reportedAt (toSnapshotTree first)
  let mut out := #[]
  for (what, old, new) in [("edit in a later item", item "slowly", item "in the fall"),
      ("edit in a later top-level block", docs "slowly", docs "in the fall"),
      ("edit in the paused block", inBlock 3, inBlock 30)] do
    let (before, after) ← editWhilePaused old new
    out := out.push s!"{what}: {(sameStamps (← stampsOf before) (← stampsOf after)).toList}\n\
      same as fresh: {← sameAsFreshFrom new "pause_here" after}"
  logInfo (String.intercalate "\n" out.toList)

/-- Waits until the promise in {name}`releasePromiseOfWaitingCommand` is resolved, if there is one. -/
elab "#waitForReleasePromise" : command => do
  if let some release ← releasePromiseOfWaitingCommand.get then
    discard <| IO.wait release.result?

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/--
Elaborates its Lean commands with {name}`elabCommands`, as an incremental expander, and counts its
elaborations in {name}`startedCountingCodeBlocks` and {name}`runningCountingCodeBlocks`.
-/
@[incremental, code_block]
def leanCountingElaborations : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => do
    startedCountingCodeBlocks.modify (· + 1)
    runningCountingCodeBlocks.modify (· + 1)
    try elabCommands config str highlightedJson
    finally runningCountingCodeBlocks.modify (· - 1)

/--
Waits until {name}`p` returns {lean}`true` or {name}`ms` milliseconds have passed, and returns the
last result of {name}`p`.
-/
def pollUntilTrueOrTimeout (p : IO Bool) (ms : Nat := 10000) : IO Bool := do
  let start ← IO.monoMsNow
  while !(← p) && (← IO.monoMsNow) - start < ms do
    IO.sleep 10
  p

/-
While the first command of a code block runs, versions that edit the command after it don't
accumulate running elaborations of the block: after 8 and after 16 versions, at most two of them
are running. Neither do the 16 versions after them, which also change the block's opening line in
turn. Once the first command ends, the last version's messages and value, which contains the
highlighted code, equal those of a fresh elaboration.
-/
/--
info: after 8 versions, at most two running: true
after 16 versions, at most two running: true
after 24 versions, at most two running: true
after 32 versions, at most two running: true
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (n : Nat) :=
    let flag := if n > 16 && n % 2 == 1 then " -fresh" else ""
    manualDocs s!"```leanCountingElaborations{flag}\n#waitForReleasePromise\n#check {n}\n```\n"
  let fresh ← elabInput (doc 32) none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  let release ← IO.Promise.new
  releasePromiseOfWaitingCommand.set (some release)
  startedCountingCodeBlocks.set 0
  runningCountingCodeBlocks.set 0
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let mut old? := none
    let mut versions := #[]
    let mut out := #[]
    for i in [1:33] do
      let ictx := Parser.mkInputContext (doc i) "Input.lean"
      let first ← waitInTime (← processCommands ictx {} state old?)
      unless ← pollUntilTrueOrTimeout (return (← startedCountingCodeBlocks.get) ≥ i) do
        throwError "the code block of version {i} didn't start"
      if i % 8 == 0 then
        let fewRunning := return (← runningCountingCodeBlocks.get) ≤ 2
        out := out.push s!"after {i} versions, at most two running: \
          {← pollUntilTrueOrTimeout fewRunning}"
      versions := versions.push first
      old? := some (ictx, first)
    release.resolve ()
    for first in versions do waitForAll (toSnapshotTree first)
    let some last := versions.back? | throwError "expected versions"
    let same := (← reportedAt (toSnapshotTree last)) == (← reportedAt freshTree) &&
      (← docValueAfter last) == docValue fresh && (docValue fresh).isSome
    out := out.push s!"same as fresh: {same}"
    logInfo (String.intercalate "\n" out.toList)
  finally
    release.resolve ()
    releasePromiseOfWaitingCommand.set none

/-! # Superseded Versions While Work Is Stalled -/

/--
Resolves the first promise of {name}`cancelPromises`, and then waits until its elaboration is
cancelled or the promise in {name}`releasePromiseOfWaitingCommand` is resolved. It resolves the
second promise of {name}`cancelPromises` when it was cancelled.
-/
elab "#untilCancelledOrReleased" : command => do
  let some (started, stopped) ← cancelPromises.get | return
  let some tk := (← read).cancelTk? | return
  let some release ← releasePromiseOfWaitingCommand.get | return
  -- Resolved with whether the cancellation ended the wait. A callback of `onSet` runs before
  -- `isSet` returns `true`.
  let ended ← IO.Promise.new
  tk.onSet (ended.resolve true)
  discard <| BaseIO.mapTask (fun _ => ended.resolve false) release.result?
  started.resolve ()
  if (← IO.wait ended.result?) == some true then stopped.resolve ()

/--
Whether the messages that the snapshots from {name}`first` report and the document's value equal
those of a fresh elaboration of {name}`input`.
-/
def sameAsFreshElaborationOf (input : String) (first : CommandParsedSnapshot) :
    CommandElabM Bool := do
  let fresh ← elabInput input none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  return (← reportedAt (toSnapshotTree first)) == (← reportedAt freshTree) &&
    (← docValueAfter first) == docValue fresh && (docValue fresh).isSome

/-
While a command of a `lean` block runs, versions that edit a later paragraph return once the next
version starts. A version that then replaces the running command cancels it, and every version
returns. The last version's value equals that of a fresh elaboration.
-/
/--
info: running command, versions 2 to 7 returned: true
the running command stopped: true
every version returned: true
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (cmd : String) (n : Nat) :=
    manualDocs s!"```lean\n#check 1\n{cmd}\n```\n\nOaks grow slowly {n}.\n"
  let started ← IO.Promise.new
  let stopped ← IO.Promise.new
  let release ← IO.Promise.new
  cancelPromises.set (some (started, stopped))
  releasePromiseOfWaitingCommand.set (some release)
  try
    let mut versions := #[]
    for n in [0:8] do
      versions := versions.push
        (← elabVersionWithSnapshotsOf (doc "#untilCancelledOrReleased" n) versions.back?)
      if n == 0 then
        discard <| waitInTime started.result? "the running command"
        cancelPromises.set none
    let notReturned ← versionsNotReturnedWithin 60000 (versions.map (·.2)) (List.range' 1 6)
    let last := doc "#check Nat" 8
    versions := versions.push (← elabVersionWithSnapshotsOf last versions.back?)
    try discard <| waitInTime stopped.result? "the cancellation" catch _ => pure ()
    let stoppedInTime ← stopped.isResolved
    let notReturned' ←
      versionsNotReturnedWithin 60000 (versions.map (·.2)) (List.range versions.size)
    release.resolve ()
    for (_, first) in versions do waitForAll (toSnapshotTree first)
    let some (_, first) := versions.back? | throwError "expected versions"
    logInfo m!"running command, versions 2 to 7 returned: {notReturned.isEmpty}\n\
      the running command stopped: {stoppedInTime}\n\
      every version returned: {notReturned'.isEmpty}\n\
      same as fresh: {← sameAsFreshElaborationOf last first}"
  finally
    release.resolve ()
    cancelPromises.set none
    releasePromiseOfWaitingCommand.set none

/-
While a command of the `leanCommand` role runs, a version that edits the role's paragraph or deletes
it cancels the command, and every version returns. The last version's value equals that of a fresh
elaboration.
-/
/--
info: every running command stopped: true
every version returned: true
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (n : Nat) := manualDocs s!"Oaks grow slowly {n} \{leanCommand}`#untilCancelledOrReleased`.\n\n\
    Moss covers the stones.\n"
  let mut versions := #[]
  let mut stopped := #[]
  let release ← IO.Promise.new
  releasePromiseOfWaitingCommand.set (some release)
  try
    for n in [0:4] do
      let started ← IO.Promise.new
      let stoppedHere ← IO.Promise.new
      cancelPromises.set (some (started, stoppedHere))
      versions := versions.push (← elabVersionWithSnapshotsOf (doc n) versions.back?)
      discard <| waitInTime started.result? "the running command"
      cancelPromises.set none
      stopped := stopped.push stoppedHere
    let last := manualDocs "Moss covers the stones.\n"
    versions := versions.push (← elabVersionWithSnapshotsOf last versions.back?)
    let notReturned ←
      versionsNotReturnedWithin 60000 (versions.map (·.2)) (List.range versions.size)
    let mut allStopped := true
    for p in stopped do
      try discard <| waitInTime p.result? "the cancellation" catch _ => pure ()
      allStopped := allStopped && (← p.isResolved)
    release.resolve ()
    for (_, first) in versions do waitForAll (toSnapshotTree first)
    let some (_, first) := versions.back? | throwError "expected versions"
    logInfo m!"every running command stopped: {allStopped}\n\
      every version returned: {notReturned.isEmpty}\n\
      same as fresh: {← sameAsFreshElaborationOf last first}"
  finally
    release.resolve ()
    cancelPromises.set none
    releasePromiseOfWaitingCommand.set none

/-
While the highlighting of a command is paused, versions that edit the text around it return once
the next version starts, and the last version's value equals that of a fresh elaboration. The
command is the first one of a `lean` block or that of a `leanCommand` role. The versions edit the
block's second command, which keeps the first command's highlighting, so that it runs once in all.
An edit of the role's paragraph elaborates the role's command again.
-/
/--
info: `lean` block: versions 1 to 7 returned: true, same as fresh: true, highlighting runs once: true
`leanCommand` role: versions 1 to 7 returned: true, same as fresh: true
-/
#test_msgs in
run_cmd do
  let block (n : Nat) :=
    manualDocs s!"```lean\nexample := Verso.Tests.Incremental.LeanCode.watchedValue\n#check {n}\n```\n"
  let role (n : Nat) := manualDocs s!"Oaks grow slowly {n} \
    \{leanCommand}`example := Verso.Tests.Incremental.LeanCode.watchedValue`.\n"
  let mut out := #[]
  for (what, doc, keepsHighlighting) in [("`lean` block", block, true),
      ("`leanCommand` role", role, false)] do
    watchedPrints.set 0
    let fresh ← elabInput (doc 7) none
    waitForAll (toSnapshotTree fresh.initialSnap)
    let printsInOneRun ← watchedPrints.get
    watchedPrints.set 0
    let started ← IO.Promise.new
    let resume ← IO.Promise.new
    pausePromises.set (some (started, resume))
    try
      let mut versions := #[]
      for n in [0:8] do
        versions := versions.push (← elabVersionWithSnapshotsOf (doc n) versions.back?)
        if n == 0 then
          discard <| waitInTime started.result? "the pause"
          pausePromises.set none
      let notReturned ← versionsNotReturnedWithin 60000 (versions.map (·.2)) (List.range 7)
      resume.resolve ()
      for (_, first) in versions do waitForAll (toSnapshotTree first)
      let some (_, first) := versions.back? | throwError "expected versions"
      let runsOnce := (← watchedPrints.get) == printsInOneRun
      out := out.push m!"{what}: versions 1 to 7 returned: {notReturned.isEmpty}, \
        same as fresh: {← sameAsFreshElaborationOf (doc 7) first}\
        {if keepsHighlighting then m!", highlighting runs once: {runsOnce}" else m!""}"
    finally
      resume.resolve ()
      pausePromises.set none
  logInfo (MessageData.joinSep out.toList "\n")

/-
While the highlighting of a code block is paused, the editor marks only the lines that wait for
the highlighted code, and line 3 for Lean's command of the document. For a `lean` block on lines 5
to 7, those are lines 10 and 11, where the document is finished, and not the block or the paragraph
after it on line 9. For a code block that waits for its highlighting in the function given to
`elabCommands`, those are the block's fences on lines 5 and 7 and the rest of the document from
line 9 on.
-/
/--
info: lean: [3, 10, 11]
leanAgain: [3, 5, 7, 9, 10, 11]
-/
#test_msgs in
run_cmd do
  let lines (name : String) : CommandElabM (List Nat) := do
    let input := manualDocs s!"```{name}\n\
      example := Verso.Tests.Incremental.LeanCode.watchedValue\n```\n\nOaks grow slowly.\n"
    -- The paragraph's task finishes after the code block's when the code block doesn't wait.
    let #[running, _] ← whilePaused input 1 fun first => do
        if name == "lean" then waitForBlocks first 2
        return markedLines (← progress (.finished none (toSnapshotTree first))) input
      | throwError "expected two steps"
    return running
  logInfo m!"lean: {← lines "lean"}\nleanAgain: {← lines "leanAgain"}"

/-! # The Blog's Lean Code Blocks -/

/--
A {lit}`#docs` document of the blog genre with the given blocks, after a block that starts the
example context {lit}`demo`.
-/
def blogDocs (blocks : String) : String :=
  s!"open Verso.Genre.Blog Verso.Tests.Incremental.LeanCode\n\n\
    #docs (Verso.Genre.Blog.Post) leanDoc \"Lean\" :=\n:::::::\n```leanInit demo\n```\n\n\
    {blocks}:::::::\n"

/-
The blog's `lean` blocks reuse their commands before an edit. After an edit in the fifth of eight
commands of a block, the first four commands are reused, and a later block that uses an earlier
block's definitions also reuses its commands before an edit.
-/
/--
info: reused: [1, 2, 3, 4]
same as fresh: true
in a later block: [1, 2]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (five : Nat) := blogDocs s!"```lean demo\n{stampLines [1, 2, 3, 4, five, 6, 7, 8]}```\n"
  let (before, after, st) ← elabEdit (doc 5) (doc 50)
  let first ← sameAsFresh (doc 50) after st
  let later (three : Nat) := blogDocs s!"```lean demo\ndef oaks := 3\n```\n\n\
    ```lean demo\n#stamp 1\n#stamp 2\n#stamp {three}\nexample : oaks = 3 := rfl\n```\n"
  let (before', after', st') ← elabEdit (later 3) (later 30)
  logInfo m!"reused: {sameStamps before after}\nsame as fresh: {first}\n\
    in a later block: {sameStamps before' after'}\n\
    same as fresh: {← sameAsFresh (later 30) after' st'}"

/-
A blog `lean` block that expects an error and names its output reuses its commands, and
`leanOutput` finds the same output as after a fresh elaboration.
-/
/--
info: reused: [1]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (three : Nat) := blogDocs s!"```lean demo +error (name := out)\n#stamp 1\n\
    example : Nat := \"x\"\n#stamp {three}\n```\n\n```leanOutput out\n\
    Type mismatch\n  \"x\"\nhas type\n  String\nbut is expected to have type\n  Nat\n```\n"
  let (before, after, st) ← elabEdit (doc 3) (doc 30)
  logInfo m!"reused: {sameStamps before after}\n\
    same as fresh: {← sameAsFresh (doc 30) after st}"

/-! # Info Trees -/

/--
The Lean code of a code block for the info tree tests, with the indentation {name}`indent`. Its
first command defines {name}`marker`, and the later ones use it.
-/
def infoTreeCode (marker : String) (indent := "") : String :=
  String.join <| ([s!"def {marker} := 0", s!"theorem {marker}_zero : {marker} = 0 := by",
    s!"  simp [{marker}]", s!"#check {marker}", s!"#eval {marker}",
    s!"open Nat in example : succ {marker} = 1 := rfl",
    s!"macro \"{marker}_mac\" : term => `({marker})", s!"example : {marker}_mac = 0 := rfl",
    s!"example : Nat := \"{marker}\""] : List String).map (indent ++ · ++ "\n")

/--
The info nodes of the Lean code in {name}`input` in the info tree {name}`t`, each with its marker
and whether it has an enclosing context from Lean's elaboration of that code.

The code of a block starts at the definition of a marker and ends at the next fence, or at the end
of a role's code. A node needs an enclosing context whose environment lacks the document's constant
{lit}`leanDoc`, which Verso's own contexts have. In a command after the first, that environment also
has the marker.
-/
partial def codeNodes (input : String) (markers : List String) (t : InfoTree)
    (env? : Option Environment := none) : Array (String × Bool) :=
  match t with
  | .context (.commandCtx ci) t => codeNodes input markers t (some ci.env)
  | .context _ t => codeNodes input markers t env?
  | .hole _ => #[]
  | .node info children =>
    let here := Id.run do
      -- Verso's record of the code's syntax is part of Verso's info tree.
      if let .ofCustomInfo { value, .. } := info then
        if value.typeName == ``Verso.Doc.EmbeddedLeanSyntax then return #[]
      let some pos := info.stx.getPos? | return #[]
      for marker in markers do
        let some start := (input.find? s!"def {marker} :=").map (·.offset) | continue
        let rest := start.extract input input.rawEndPos
        let ends := ["```", "`."].filterMap fun e => (rest.find? e).map (·.offset.byteIdx)
        let stop : String.Pos.Raw := ⟨start.byteIdx + ends.foldl min rest.utf8ByteSize⟩
        unless start ≤ pos && pos < stop do continue
        -- Verso's syntax for the whole code block starts with the first command.
        if (info.stx.getTailPos?.getD pos) ≥ stop then return #[]
        let inFirst := pos < start + s!"def {marker} := 0"
        let ok := match env? with
          | some env => !env.contains `leanDoc && (inFirst || env.contains marker.toName)
          | none => false
        return #[(marker, ok)]
      return #[]
    here ++ children.toArray.flatMap (codeNodes input markers · env?)

/--
Whether the reported info trees of {name}`input` have info nodes of the code with each marker, and
the number of nodes of each marker without a context from Lean's elaboration of that code.
-/
def infoTreeContexts (input : String) (markers : List String) : CommandElabM MessageData := do
  let nodes := (← reportedInfoTrees (← elabInput input none)).flatMap (codeNodes input markers ·)
  let found := markers.all fun m => nodes.any (·.1 == m)
  let without := markers.map fun m => (m, nodes.filter (· == (m, false)) |>.size)
  return m!"nodes of every code: {found}\nwithout a context: {without}"

/-
Every info node of the Lean code of the manual's `lean` blocks and `leanCommand` role, at top
level, in a list item and in a directive, has an enclosing context from Lean's elaboration of that
code. A hover on a name that an earlier command of the code defines resolves in that context.
-/
/--
info: nodes of every code: true
without a context: [(topOak, 0), (itemOak, 0), (dirOak, 0), (roleOak, 0)]
-/
#test_msgs in
run_cmd do
  let input := manualDocs s!"```lean +error\n{infoTreeCode "topOak"}```\n\n\
    * An item:\n\n  ```lean +error\n{infoTreeCode "itemOak" "  "}  ```\n\n\
    :::Verso.Stem.paragraph\n```lean +error\n{infoTreeCode "dirOak"}```\n:::\n\n\
    A command: \{leanCommand}`def roleOak := 0`.\n\n"
  logInfo (← infoTreeContexts input ["topOak", "itemOak", "dirOak", "roleOak"])

/-
Every info node of the Lean code of the blog's `lean` blocks, at top level, in a list item and in a
directive, has an enclosing context from Lean's elaboration of that code.
-/
/--
info: nodes of every code: true
without a context: [(topElm, 0), (itemElm, 0), (dirElm, 0)]
-/
#test_msgs in
run_cmd do
  let input := blogDocs s!"```lean demo +error\n{infoTreeCode "topElm"}```\n\n\
    * An item:\n\n  ```lean demo +error\n{infoTreeCode "itemElm" "  "}  ```\n\n\
    :::htmlDiv (class := \"x\")\n```lean demo +error\n{infoTreeCode "dirElm"}```\n:::\n\n"
  logInfo (← infoTreeContexts input ["topElm", "itemElm", "dirElm"])

/-- The number of command info nodes in {name}`t` whose syntax is a declaration at {name}`pos`. -/
partial def declarationNodes (pos : String.Pos.Raw) : InfoTree → Nat
  | .context _ t => declarationNodes pos t
  | .hole _ => 0
  | .node info children =>
    let here := match info with
      | .ofCommandInfo ci =>
        if ci.stx.isOfKind ``Lean.Parser.Command.declaration && ci.stx.getPos? == some pos then 1
        else 0
      | _ => 0
    children.foldl (· + declarationNodes pos ·) here

/-
The command info of a definition in a `lean` block at top level, in a list item and in a directive
is in two of the reported info trees: in the one of Lean's snapshot of the command, and in the one of
the document's command. The latter is the final state's info tree, which hovers read.
-/
/--
info: topOak: reported 2, in final states 1
itemOak: reported 2, in final states 1
dirOak: reported 2, in final states 1
-/
#test_msgs in
run_cmd do
  let input := manualDocs s!"```lean\n{infoTreeCode "topOak"}```\n\n\
    * An item:\n\n  ```lean\n{infoTreeCode "itemOak" "  "}  ```\n\n\
    :::Verso.Stem.paragraph\n```lean\n{infoTreeCode "dirOak"}```\n:::\n\n"
  let st ← elabInput input none
  let reported ← reportedInfoTrees st
  let final := finalInfoTrees st.initialSnap
  let lines := ["topOak", "itemOak", "dirOak"].filterMap fun marker =>
    (input.find? s!"def {marker} :=").map fun p =>
      let count (ts : Array InfoTree) := ts.foldl (· + declarationNodes p.offset ·) 0
      s!"{marker}: reported {count reported}, in final states {count final}"
  logInfo (String.intercalate "\n" lines)

/-! # Variable IDs Across Lean Blocks -/

open SubVerso.Highlighting (Highlighted) in
/-- The names and variable IDs of the variable tokens in the highlighted code {name}`hl`. -/
partial def variableIds (hl : Highlighted) : List (String × String) :=
  match hl with
  | .token ⟨.var id _ _, content⟩ => [(content, toString id.name)]
  | .seq hls => hls.toList.flatMap variableIds
  | .span _ hl | .tactics _ _ _ hl => variableIds hl
  | .token _ | .text _ | .point .. | .unparsed _ => []

open Verso.Stem.InlineLean (LeanBlockConfig elabCommands) in
/--
Elaborates its Lean commands with {name}`elabCommands`, as an incremental expander, and logs the
names and variable IDs of the variables in its highlighted code.
-/
@[incremental, code_block]
def leanVariableIds : Verso.Doc.Elab.CodeBlockExpanderOf LeanBlockConfig
  | config, str => elabCommands config str fun shouldShow hls commands str => do
    logInfo m!"variables: {(variableIds (← IO.wait hls)).eraseDups}"
    highlightedJson shouldShow hls commands str

/-- The logged variable IDs among the messages {name}`messages`, in order. -/
def loggedVariableIds (messages : Array (Position × String)) : Array String :=
  messages.filterMap fun (_, m) => if m.startsWith "variables:" then some m else none

/--
A document with a `lean` block of the expander {name}`first` that declares the section variable
{lit}`vs`, and a {name}`leanVariableIds` block that uses it in {name}`body`. The first block also
highlights {name}`watchedValue`, so that {name}`delabWatched` pauses its highlighting.
-/
def sharedVariableDoc (first : String) (body : String := "vs + 1") : String :=
  manualDocs s!"```{first}\nvariable (vs : Nat)\n\
    example := Verso.Tests.Incremental.LeanCode.watchedValue\n```\n\n\
    ```leanVariableIds\ndef fs := {body}\n```\n"

/-
While the highlighting of a `lean` block that declares a section variable is paused, a later block
that uses the variable is elaborated, and its highlighted code gives the variable the ID of the
`variable` command. The ID is the one that the first block's own highlighted code shows when both
blocks log their variables.
-/
/--
info: while the first block's highlighting runs, the second block is highlighted: true
the variable has the first block's ID: true
-/
#test_msgs in
run_cmd do
  let both ← elabInput (sharedVariableDoc "leanVariableIds") none
  let bothTree := toSnapshotTree both.initialSnap
  waitForAll bothTree
  let #[firstIds, secondIds] := loggedVariableIds (← reportedAt bothTree)
    | throwError "expected the variables of two blocks"
  let #[running, _] ← whilePaused (sharedVariableDoc "lean") 1 fun first => do
      waitForBlocks first 2
      return loggedVariableIds (← reportedAt (toSnapshotTree first))
    | throwError "expected two steps"
  let vsId (logged : String) : Option String :=
    (logged.splitOn "(vs, ")[1]?.map (·.takeWhile (· != ')') |>.copy)
  logInfo m!"while the first block's highlighting runs, the second block is highlighted: \
      {running == #[secondIds]}\n\
    the variable has the first block's ID: \
      {(vsId secondIds).isSome && vsId secondIds == vsId firstIds}"

/-
After an edit of a `lean` block that uses a section variable of an earlier block, the variable IDs
of both blocks' highlighted code are those of a fresh elaboration of the edited text.
-/
/--
info: reused: true
same as fresh: true
-/
#test_msgs in
run_cmd do
  let doc (body : String) := sharedVariableDoc "leanVariableIds" body
  let (before, after, st) ← elabEdit (doc "vs + 1") (doc "vs + 2")
  logInfo m!"reused: {(loggedVariableIds before)[0]? == (loggedVariableIds after)[0]?}\n\
    same as fresh: {← sameAsFresh (doc "vs + 2") after st}"

/-! # Messages Logged at Another Command -/

/-- Logs a warning with the text {name}`s` at the first occurrence of {lit}`markerA` in the file. -/
elab "#warnAtMarkerA " s:str : command => do
  let source := (← getFileMap).source
  let start : String.Pos.Raw := ⟨((source.splitOn "markerA")[0]?.getD "").utf8ByteSize⟩
  logWarningAt (Syntax.ofRange ⟨start, start + "markerA"⟩) s.getString

/--
A document with a `lean` block that defines {lit}`markerA` and then runs {name}`later`, which may log
at {lit}`markerA`.
-/
def markerDoc (later : String) : String :=
  manualDocs (leanBlock s!"def markerA := 0\n\n{later}\n")

/-
After an edit to a later command that logs a warning at an earlier command, the earlier command's
highlighted code has the new warning, and the document's value equals that of a fresh elaboration.
The same holds when the edit removes the warning.
-/
/--
info: changed warning: same as fresh: true, old warning in the value: false, new warning in the value: true
removed warning: same as fresh: true, old warning in the value: false
-/
#test_msgs in
run_cmd do
  let (_, after, st) ←
    elabEdit (markerDoc "#warnAtMarkerA \"oldNote\"") (markerDoc "#warnAtMarkerA \"newNote\"")
  let sameChanged ← sameAsFresh (markerDoc "#warnAtMarkerA \"newNote\"") after st
  let (_, after', st') ← elabEdit (markerDoc "#warnAtMarkerA \"oldNote\"") (markerDoc "#check 1")
  let sameRemoved ← sameAsFresh (markerDoc "#check 1") after' st'
  logInfo m!"changed warning: same as fresh: {sameChanged}, old warning in the value: \
      {valueHasText st "oldNote"}, new warning in the value: {valueHasText st "newNote"}\n\
    removed warning: same as fresh: {sameRemoved}, old warning in the value: \
      {valueHasText st' "oldNote"}"

/-! # Module Linters -/

/--
Logs the warning {lit}`module linter warning` at the first of the commands that it is given, when
one of them contains the identifier {lit}`moduleLinterMarker`.
-/
def logWarningAtFirstCommandOfModule : ModuleLinter where
  run cmds := do
    let marked := cmds.any fun c => (c.find? (·.getId == `moduleLinterMarker)).isSome
    if marked then
      if let some c := cmds[0]? then logWarningAt c "module linter warning"

/-
A module linter doesn't report on `lean` blocks, in the language server and on the command line, for
a block that is elaborated synchronously and for one that turns on asynchronous elaboration. A
command's message and an unterminated comment at the end of a block are still reported.
-/
/--
info: editor: #[⟨7, 0⟩: moduleLinterMarker : Nat, ⟨14, 0⟩: unterminated comment], logged: false, in the value: false
command line: #[⟨7, 0⟩: moduleLinterMarker : Nat, ⟨14, 0⟩: unterminated comment], logged: false, in the value: false
-/
#test_msgs in
run_cmd do
  let doc := manualDocs (leanBlock "def moduleLinterMarker := 0\n#check moduleLinterMarker\n" ++
    leanBlock "set_option Elab.async true\ndef moduleLinterMarker' := moduleLinterMarker\n\
      /- unterminated\n")
  let editor ← serverOptions
  addModuleLinter logWarningAtFirstCommandOfModule
  try
    let mut out := #[]
    for (mode, opts) in [("editor", editor),
        ("command line", editor.setBool `internal.cmdlineSnapshots true)] do
      let st ← elabInputWith opts doc none
      let tree := toSnapshotTree st.initialSnap
      waitForAll tree
      let reported := (← reportedAt tree).map fun (p, m) => s!"{p}: {m}"
      let logged := (← logged st).any (·.any (·.startsWith "module linter warning"))
      out := out.push s!"{mode}: {reported}, logged: {logged}, \
        in the value: {valueHasText st "module linter warning"}"
    logInfo ("\n".intercalate out.toList)
  finally
    moduleLintersRef.modify (·.filter (·.name != ``logWarningAtFirstCommandOfModule))
