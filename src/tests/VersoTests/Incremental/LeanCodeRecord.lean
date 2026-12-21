/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoTests.Incremental.LeanCode
import Verso.Doc.Elab.LeanCodeRecord
import VersoGen.Fuzz.Oracle
import VersoGen.Genre.Manual

/-!
Tests of the trace records of the trace class `Elab.Verso.leanCode`, which say which commands and
tactics of a {lit}`lean` block Lean reused after an edit. A failure means that a record claims a
reuse that didn't happen, or misses one that did.
-/

namespace Verso.Tests.Incremental.LeanCodeRecord

open Lean Elab Command
open Verso.Doc.Elab (leanCodeRecord? leanCodeTracePrefix LeanCodeRecord)
open Verso.Tests.Incremental.LeanCode (manualDocs elabEdit stampLines)

/-- A {lit}`#docs` document of the manual genre with the given blocks, with the trace records. -/
def tracedDocs (blocks : String) : String :=
  "set_option trace.Elab.Verso.leanCode true\n\n" ++ manualDocs blocks

/-- The trace records among the messages {name}`messages`. -/
def records (messages : Array (Position × String)) : Array LeanCodeRecord :=
  messages.filterMap (leanCodeRecord? ·.2)

/--
Describes the trace records among the messages {name}`messages`: for each command, whether it was
reused, followed by whether each of its tactics was reused.
-/
def describe (messages : Array (Position × String)) : String :=
  let mark (b : Bool) := if b then "r" else "-"
  " | ".intercalate <| (records messages).toList.map fun r =>
    " ".intercalate <| r.commands.toList.map fun c =>
      mark c.reused ++
        if c.tactics.isEmpty then ""
        else "(" ++ String.join (c.tactics.toList.map (mark ·.reused)) ++ ")"

/-
After an edit in the fifth of eight commands, the record marks the first four as reused. It marks
the rest as elaborated again, up to the terminal command at the end of the code.
-/
/--
info: before: - - - - - - - - -
after: r r r r - - - - -
-/
#test_msgs in
run_cmd do
  let doc (five : Nat) :=
    tracedDocs s!"```lean\n{stampLines [1, 2, 3, 4, five, 6, 7, 8]}```\n"
  let (before, after, _) ← elabEdit (doc 5) (doc 50)
  logInfo m!"before: {describe before}\nafter: {describe after}"

/-- A theorem whose proof has the tactics {name}`tactics`, each on a line of its own. -/
def proof (statement : String) (tactics : List String) : String :=
  s!"theorem traced : {statement} := by\n" ++ String.join (tactics.map (s!"  {·}\n"))

/-
After an edit in a proof, the command before the proof and each tactic that ends before the edit are
reused. These include a bullet before the edit with its tactics, and the tactics before the edit in
a bullet or a `have` that contains it. The tactics from the edit on are elaborated again, and so are
the bullet or `have` that contains the edit and the commands after the proof.
-/
/--
info: sequence: r -(r---) -
bullets: r -(rrrr-r-) -
have: r -(r-r--) -
-/
#test_msgs in
run_cmd do
  let haves (two : String) := tracedDocs s!"```lean\n#stamp 0\n{proof "True"
    ["have h1 : True := trivial", s!"have h2 : True := {two}", "have h3 : True := trivial",
     "exact h3"]}```\n"
  let (_, sequence, _) ← elabEdit (haves "trivial") (haves "True.intro")
  let bullets (two : String) := tracedDocs s!"```lean\n#stamp 0\n{proof "True ∧ True"
    ["constructor", "· have h1 : True := trivial\n    exact h1",
     s!"· have h2 : True := trivial\n    exact {two}"]}```\n"
  let (_, bullets, _) ← elabEdit (bullets "h2") (bullets "True.intro")
  let nested (two : String) := tracedDocs s!"```lean\n#stamp 0\n{proof "True"
    ["have h1 : True := trivial", s!"have h2 : True := by\n    have h3 : True := trivial\n    \
      exact {two}", "exact h2"]}```\n"
  let (_, nested, _) ← elabEdit (nested "h3") (nested "True.intro")
  logInfo m!"sequence: {describe sequence}\nbullets: {describe bullets}\nhave: {describe nested}"

/-
While a tactic is typed after another, the theorem has a parse error, and Lean parses the next
command from inside the typed name. The theorem's syntax goes on to the end of the typed name and
the whitespace after it, so its text in the record does too. A letter typed at the end of the name
changes the syntax, and Lean doesn't reuse the theorem. It reuses the tactic before the name.
-/
/--
info: before: "theorem traced (x : Nat) : x + 6 = 6 + x ∧ 6 ≤ x + 6 := by\n  sleep 1\n  con    "
after: "theorem traced (x : Nat) : x + 6 = 6 + x ∧ 6 ≤ x + 6 := by\n  sleep 1\n  constr    "
reused: -(r-) -
-/
#test_msgs in
run_cmd do
  let doc (typed : String) := tracedDocs s!"```lean\ntheorem traced (x : Nat) : \
    x + 6 = 6 + x ∧ 6 ≤ x + 6 := by\n  sleep 1\n  {typed}    omega\n```\n"
  let (before, after, _) ← elabEdit (doc "con") (doc "constr")
  let firstText (d : String) (messages : Array (Position × String)) : String :=
    match (records messages)[0]?.bind (·.commands[0]?) with
    | some c => (String.Pos.Raw.extract d ⟨c.start⟩ ⟨c.stop⟩).quote
    | none => "no record"
  logInfo m!"before: {firstText (doc "con") before}\nafter: {firstText (doc "constr") after}\n\
    reused: {describe after}"

/--
The messages {name}`messages` as the language server's diagnostics. Each trace record of
`Elab.Verso.leanCode` has its first tactic marked as not reused.
-/
def diagnosticsWithFirstTacticRunAgain (messages : Array (Position × String)) :
    Array VersoGen.Server.TextDiagnostic :=
  messages.map fun (p, m) =>
    let text := match leanCodeRecord? m with
      | some r =>
        let commands := r.commands.map fun c =>
          { c with tactics := c.tactics.modify 0 ({ · with reused := false }) }
        leanCodeTracePrefix ++ (toJson { r with commands }).pretty
      | none => m
    { pos := ⟨p.line - 1, p.column⟩, severity := "info", text }

/-
After the first edit of a proof that isn't the first command of its `lean` block, the reuse oracle
requires the tactics before the edit. The oracle approves the trace records of the elaboration, and
it rejects them when they say that the first tactic was elaborated again.
-/
/--
info: as elaborated: violation false
first tactic elaborated again: violation true
-/
#test_msgs in
run_cmd do
  let doc (two : String) := "set_option trace.Elab.Verso.blocks true\n" ++ tracedDocs
    s!"```lean\n#stamp 0\n{proof "True" ["have h1 : True := trivial",
      s!"have h2 : True := {two}", "exact h2"]}```\n"
  let (old, new) := (doc "trivial", doc "True.intro")
  let (before, after, _) ← elabEdit old new
  let asDiagnostics (ms : Array (Position × String)) := ms.map fun (p, m) =>
    ({ pos := ⟨p.line - 1, p.column⟩, severity := "info", text := m } :
      VersoGen.Server.TextDiagnostic)
  let prev := asDiagnostics before
  let outlines := prev.flatMap (Verso.Doc.Concrete.ReuseMeasure.parseBlocksTrace ·.text)
  let editPos := old.firstDiffPos new
  let violation (diags : Array VersoGen.Server.TextDiagnostic) :=
    (VersoGen.Fuzz.reuseViolation? VersoGen.Genre.manualProfile new outlines editPos true prev
      diags (changeEnd? := some (editPos + "trivial"))).isSome
  logInfo m!"as elaborated: violation {violation (asDiagnostics after)}\n\
    first tactic elaborated again: violation {violation (diagnosticsWithFirstTacticRunAgain after)}"

/--
The commands of a Lean elaboration that starts with {name}`first`, each once its result and info
tree are done.
-/
partial def finishedCommandsFrom (first : Language.Lean.CommandParsedSnapshot) :
    IO (Array Language.Lean.CommandParsedSnapshot) := do
  discard <| IO.wait first.elabSnap.resultSnap.task
  discard <| IO.wait first.elabSnap.infoTreeSnap.task
  match first.nextCmdSnap? with
  | some next => return #[first] ++ (← finishedCommandsFrom (← IO.wait next.task))
  | none => return #[first]

/--
Elaborates the Lean code {name}`old` and then {name}`new`, which receives the old commands only when
{name}`reuse` is true. Describes the trace record of the new commands with the old ones, as
{name}`describe` does.
-/
def describeWithOldCommandsInTraceOnly (old new : String) (reuse : Bool) : CommandElabM String := do
  let state := Command.mkState (← getEnv) {} {}
  let elabCode (code : String)
      (old? : Option (Parser.InputContext × Language.Lean.CommandParsedSnapshot)) := do
    let ictx := Parser.mkInputContext code "Input.lean"
    let first ← IO.wait (← Language.Lean.processCommands ictx {} state old?)
    return (ictx, first, ← finishedCommandsFrom first)
  let (oldIctx, oldFirst, _) ← elabCode old none
  let (ictx, _, commands) ← elabCode new (if reuse then some (oldIctx, oldFirst) else none)
  let traces ← liftCoreM <| withOptions (·.setBool `trace.Elab.Verso.leanCode true) do
    let saved ← getTraceState
    Verso.Doc.Elab.traceLeanCodeRecord 0 ictx.endPos commands (some oldFirst)
    let traces := (← getTraceState).traces.toArray.extract saved.traces.size
    modifyTraceState fun _ => saved
    traces.mapM fun t => return ((⟨0, 0⟩ : Position), ← t.msg.toString)
  return describe traces

/-
The record says that a command was reused exactly when Lean's command processor reused it. After an
edit of the last command, the two commands before it are reused, and so is the tactic of the second
one. When the processor doesn't receive the old commands, which the record still receives, no
command or tactic is reused.
-/
/--
info: old commands given to the processor: r r(r) - -
old commands given only to the record: - -(-) - -
-/
#test_msgs in
run_cmd do
  let code (n : Nat) := s!"def a := 1\nexample : True := by\n  trivial\n#check {n}\n"
  logInfo m!"old commands given to the processor: \
      {← describeWithOldCommandsInTraceOnly (code 2) (code 3) true}\n\
    old commands given only to the record: \
      {← describeWithOldCommandsInTraceOnly (code 2) (code 3) false}"
