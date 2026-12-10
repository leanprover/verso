/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoTests.Incremental.LeanCode
import Verso.Doc.Elab.LeanCodeRecord

/-!
Tests of the trace records of the trace class `Elab.Verso.leanCode`, which say which commands and
tactics of a {lit}`lean` block Lean reused after an edit. A failure means that a record claims a
reuse that didn't happen, or misses one that did.
-/

namespace Verso.Tests.Incremental.LeanCodeRecord

open Lean Elab Command
open Verso.Doc.Elab (leanCodeRecord? LeanCodeRecord)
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
