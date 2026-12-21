/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoGen.Fuzz
import VersoTests.VersoGen.Helpers

set_option doc.verso true

/-!
Tests of shrinking, which decide without a language server whether a candidate fails. A failure means that a shrunk fuzz run applies an edit to a node other than the
one that corresponds to the edit's original target node, or that shrinking keeps a candidate that
doesn't fail in the same way as the original fuzz run.
-/

open Lean Errata VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Doc.SurfaceDoc.Unidentified
  VersoGen.Genre VersoGen.Edit VersoGen.Edit.Unidentified VersoGen.TextEdit VersoGen.Fuzz

open Verso.Tests.VersoGen (para)

namespace Verso.Tests.VersoGen.Fuzz.Shrink

def note (bs : Array Block) : Block := .directive "note" "" bs

/-- An edit script of the minimal genre profile from edits at paths, each sent as whole hunks. -/
def pathEdits (base : Part) (edits : List PathEdit) :
    Except String (EditScript NodeId) :=
  pathScript minimalProfile base (edits.map (·, .wholeHunks))

def failing (n : Nat) : FailingSequence := { number := n }

/-- The recorded edits of an edit script without their node IDs, as JSON. -/
def editsJson (s : EditScript NodeId) : String :=
  (toJson (s.recorded.map fun r => (r.steps, r.edit.eraseIds))).compress

/-- Tests that {name}`TargetedScript.ofScript` succeeds for generated edit scripts. -/
@[test]
def generatedScriptsHaveTargets : Test := do
  for p in profiles do
    result p.name do
      for seed in 0...30 do
        let script := (generateScript p {} seed 30).script
        if let .error e := TargetedScript.ofScript p script then
          failHere s!"seed {seed}: {e}"

/--
Tests that {name}`TargetedScript.ofScript` succeeds for edits absent from generated edit scripts:
reference edits, an insertion among a node's children, and an edit of a description list item's
term.
-/
@[test]
def pathScriptsHaveTargets : Test := do
  let shed : Part := .mk "Shed" (blocks := #[para "The rake is in the shed."])
  let compost : Block := .dl #[.mk #[.text "Compost"] #[para "Turn it weekly."]]
  let base : Part := .mk "Notes"
    (blocks := #[note #[para "The roses need water.", para "The tulips are up.", compost],
      para "Rain is coming.", para "Bring the chairs in."])
    (subParts := #[shed])
  let reference (place : DefinitionPlace) : Edit := .reference (.mk
    (index := 1) (use := .link #[.text "garden"] (.ref "garden"))
    (definition := .linkDef "garden" "https://example.com/garden") place)
  -- An edit of the shed's paragraph, after the other edit, at the shed's index after that edit.
  let inShed (i : Nat) : PathEdit := .mk [i, 0] (.editText 0 0 1 "A")
  let cases : List (String × List PathEdit) := [
    ("reference, before the block", [.mk [1] (reference .beforeBlock), inShed 4]),
    ("reference, at the end of the document", [.mk [1] (reference .documentEnd), inShed 3]),
    ("insert a child",
      [.mk [0] (.contents (.insert 0 (.block (para "Weed the beds.")))), inShed 3]),
    ("edit a term", [.mk [0, 2, 0] (.editText 0 0 1 "Mulch"), inShed 3])
  ]
  for (name, edits) in cases do
    result name do
      let script ← IO.ofExcept <| pathEdits base edits
      discard <| IO.ofExcept <| TargetedScript.ofScript minimalProfile script

/--
Tests that after the shrinker removes a node of the base surface document, the edits are still
applied to the same nodes.
-/
@[test]
def removeSubtreeStep : Test := do
  let base : Part := .mk "Diary" (blocks := #[
    para "Monday was rainy.", note #[para "Tuesday was dry.", para "Wednesday was windy."],
    para "Thursday was cold.", para "Friday was warm.", para "Saturday was calm."])
  let removed : Part := .mk "Diary" (blocks := #[
    para "Monday was rainy.", para "Thursday was cold.", para "Friday was warm.",
    para "Saturday was calm."])
  let remove (script : EditScript NodeId) : TestM (EditScript NodeId) := do
    let a ← IO.ofExcept <| TargetedScript.ofScript minimalProfile script
    let some c := (shrinkCandidates a .waitForDiagnostics (failing 0)).find?
        (·.description == "remove the base node at [1]")
      | failHere "no candidate in which the directive is removed"
    return { script with base := c.script.base, edits := c.script.toEdits minimalProfile }
  let script ← IO.ofExcept <| pathEdits base
    [.mk [3] (.deleteSibling 1), .mk [3] (.editText 0 0 1 "Sunny")]
  let shrunk ← remove script
  let expected ← IO.ofExcept <| pathEdits removed
    [.mk [2] (.deleteSibling 1), .mk [2] (.editText 0 0 1 "Sunny")]
  assertBEq (editsJson expected) (editsJson shrunk)
  assertBEq ((replayDoc expected.base expected.recorded).map (·.eraseIds))
    ((replayDoc shrunk.base shrunk.recorded).map (·.eraseIds))

/--
Tests that the shrinker removes the runs of blocks before and after the edited block of a part with
many blocks, and their halves, and that the edit is applied to the same node. A node with fewer than
four children doesn't lose runs of children.
-/
@[test]
def removeHalvesStep : Test := do
  let days := #["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
  let base : Part := .mk "Diary" (blocks := days.map (para s!"{·} was calm.") |>.push
    (note #[para "Sunday was rainy.", para "The week ended."]))
  let script ← IO.ofExcept <| pathEdits base [.mk [4] (.editText 0 0 1 "Windy")]
  let a ← IO.ofExcept <| TargetedScript.ofScript minimalProfile script
  let candidates := shrinkCandidates a .waitForDiagnostics (failing 0)
  let runs := candidates.filter (·.description.startsWith "remove the children")
  let at0 (range : String) := s!"remove the children {range} of the base node at []"
  assertBEq (#["0...4", "0...2", "2...4", "5...7", "5...6", "6...7"].map at0)
    (runs.map (·.description))
  let some first := runs[0]? | failHere "the blocks before the edited one are removed"
  let shrunk :=
    { script with base := first.script.base, edits := first.script.toEdits minimalProfile }
  let expected ← IO.ofExcept <| pathEdits
    (.mk "Diary" (blocks := #[para "Friday was calm.", para "Saturday was calm.",
      note #[para "Sunday was rainy.", para "The week ended."]]))
    [.mk [0] (.editText 0 0 1 "Windy")]
  assertBEq ((replayDoc expected.base expected.recorded).map (·.eraseIds))
    ((replayDoc shrunk.base shrunk.recorded).map (·.eraseIds))

/--
Tests that when the shrinker removes an edit, it also removes the later edits that change the nodes
made by the removed edit. When the removed edit didn't make nodes, the other edits remain.
-/
@[test]
def removeEditStep : Test := do
  let postscript : Part := .mk "Postscript" (blocks := #[para "Best wishes."])
  let base : Part := .mk "Letters" (blocks := #[para "Dear Ann,"]) (subParts := #[postscript])
  let greetings : Part := .mk "Greetings" (blocks := #[para "I hope you are well."])
  let script ← IO.ofExcept <| pathEdits base [
    .mk [1] (.insertSibling 0 (.part greetings)),
    .mk [1] (.setTitle "Warm greetings"),
    .mk [2, 0] (.editText 0 0 1 "Warm")
  ]
  let a ← IO.ofExcept <| TargetedScript.ofScript minimalProfile script
  let candidate (description : String) : TestM TargetedScript := do
    let some c := (shrinkCandidates a .waitForDiagnostics (failing 0)).find?
        (·.description == description)
      | failHere s!"no candidate '{description}'"
    return c.script
  let shrunk := (← candidate "remove edit 0").toEdits minimalProfile
  let expected ← IO.ofExcept <| pathEdits base [.mk [1, 0] (.editText 0 0 1 "Warm")]
  assertBEq (editsJson expected) (editsJson { script with edits := shrunk })
  assertBEq 2 ((← candidate "remove edit 1").toEdits minimalProfile).size

/--
Tests that when the shrinker removes an inline of the base surface document or replaces it with its
content, it also removes the edits that refer to that inline. The other edits still refer to the
same inlines. With its index 2 shifted down to 1, the second edit below would remove the emphasis
on "rain" instead.
-/
@[test]
def removeInlineStep : Test := do
  let base : Part := .mk "Weather" (blocks := #[
    .para #[.emph #[.text "rain"], .text "and", .emph #[.text "snow"]]])
  let script ← IO.ofExcept <| pathEdits base
    [.mk [0] (.insertInline 0 (.code "forecast")), .mk [0] (.removeInline 2)]
  let a ← IO.ofExcept <| TargetedScript.ofScript minimalProfile script
  let some c := (shrinkCandidates a .waitForDiagnostics (failing 0)).find?
      (·.description == "remove inline 1 of the paragraph at [0]")
    | failHere "no candidate in which the inline is removed"
  let shrunk := c.script.toEdits minimalProfile
  assertBEq #[Edit.insertInline 0 (.code "forecast")] (shrunk.map (·.edit.eraseIds))
  let some c := (shrinkCandidates a .waitForDiagnostics (failing 0)).find?
      (·.description == "remove inline 2 of the paragraph at [0]")
    | failHere "no candidate in which the last inline is removed"
  let shrunk := c.script.toEdits minimalProfile
  assertBEq #[Edit.insertInline 0 (.code "forecast"), .removeInline 2]
    (shrunk.map (·.edit.eraseIds))
  -- Replacing the emphasis on "rain" with its text removes the edit that removes the emphasis.
  let script ← IO.ofExcept <| pathEdits base [.mk [0] (.removeInline 0)]
  let a ← IO.ofExcept <| TargetedScript.ofScript minimalProfile script
  let some c := (shrinkCandidates a .waitForDiagnostics (failing 0)).find?
      (·.description == "make inline 0 of the paragraph at [0] smaller")
    | failHere "no candidate in which the first inline is replaced with its content"
  assertBEq 0 (c.script.toEdits minimalProfile).size

/-! # Shrinking with Deliberate Failures -/

/-- An edit with the indices that shrinking may change set to 0. -/
def payload : VersoGen.Edit.Edit NodeId → VersoGen.Edit.Edit NodeId
  | .sibling (.insert _ n) => .sibling (.insert 0 n)
  | .inlines (.editText _ _ n t) => .inlines (.editText 0 0 n t)
  | .inlines (.insertInline _ inl) => .inlines (.insertInline 0 inl)
  | e => e

/-- Whether an edit inserts a node, an inline or text. -/
def insertsSomething : VersoGen.Edit.Edit NodeId → Bool
  | .sibling (.insert ..) | .inlines (.insertInline ..) => true
  | .inlines (.editText _ _ _ t) => !t.isEmpty
  | _ => false

/-- The node IDs of a base surface document. -/
def baseIds (base : SurfaceDoc.Part NodeId) : Std.HashSet NodeId :=
  ((base.mapIdsM (m := StateM _) fun i => modify (·.insert i)).run {}).2

/--
A generated fuzz run with an edit of a base node that inserts something, after at least three
other edits. The result is the fuzz run and the edit's index.
-/
def targetRun : Except String (Run × Nat) := do
  for p in profiles do
    for seed in 0...50 do
      -- Edits that aren't sent as whole hunks, which shrinking changes.
      let script := (generateScript p {} seed 30 [.typing, .garbage]).script
      let a ← TargetedScript.ofScript p script
      let base := baseIds script.base
      let targets := a.edits.zipIdx.filter fun (e, i) =>
        i ≥ 3 && base.contains e.target && e.indexed.all base.contains && insertsSomething e.edit
      if let some (_, i) := targets[0]? then
        return ({ delay := .ms 5, hoverSeed := 0, script }, i)
  throw "no generated edit script has a suitable edit"

/-- A state monad whose state is the fuzz runs executed by shrinking, in order. -/
abbrev Seen := StateM (Array Run)

/-- Appends the fuzz run {name}`run` to the state, and gives the result of {name}`fails` for it. -/
def recording (fails : Run → Option FailingSequence) (run : Run) :
    Seen (Option FailingSequence) := do
  modify (·.push run)
  return fails run

/--
Tests that shrinking reduces a fuzz run to one edit when the failure depends only on that edit.

In the shrunk fuzz run, the delay is waiting for diagnostics, the edits are sent as whole hunks, and
the base is smaller.
-/
@[test]
def shrinkToEdit : Test := do
  let (run, i) ← IO.ofExcept targetRun
  let goal := payload run.script.edits[i]!.edit
  let fails (r : Run) : Option FailingSequence :=
    (r.script.edits.findIdx? (payload ·.edit == goal)).map (failing <| · + 1)
  let (result, seen) := (shrink (recording fails) run (failing (i + 1))).run #[]
  assertTrue (seen.size > 0) "shrinking executed candidates"
  assertBEq #[] result.errors
  assertBEq #[goal] (result.run.script.edits.map (payload ·.edit))
  assertBEq (failing 1) result.failedAt
  assertBEq Delay.waitForDiagnostics result.run.delay
  assertTrue (result.run.script.edits.all (·.split == .wholeHunks)) "whole hunks"
  assertTrue (result.run.script.base.nodeCount < run.script.base.nodeCount) "a smaller base"
  assertTrue (result.run.script.provenance matches .shrunk (.generated ..)) "shrunk provenance"

/-- A fuzz run of the minimal genre profile whose base mentions pasta, with two edits elsewhere. -/
def pastaRun : Except String Run := do
  let base : Part := .mk "Recipe"
    (blocks := #[para "Boil the water.", note #[para "Add salt.", para "Stir the pasta gently."]])
    (subParts := #[.mk "Serving" (blocks := #[para "Serve it hot."])])
  let script ← pathEdits base
    [.mk [0] (.editText 0 0 1 "Heat"), .mk [2, 0] (.editText 0 0 0 "Always")]
  return { delay := .ms 5, hoverSeed := 0, script }

/--
Tests that shrinking reduces a fuzz run to one paragraph when the failure depends only on a word in
that paragraph. The shrunk fuzz run has no edits.
-/
@[test]
def shrinkToNode : Test := do
  let hasPasta (r : Run) : Option FailingSequence :=
    if (toJson r.script.base).compress.contains "pasta" then some (failing 0) else none
  let run := { (← IO.ofExcept pastaRun) with delay := .ms 0 }
  let (result, _) := (shrink (recording hasPasta) run (failing 2)).run #[]
  assertBEq #[] result.errors
  assertBEq 0 result.run.script.edits.size
  assertBEq (.mk "Recipe" (blocks := #[para "Stir the pasta gently."]) : Part)
    result.run.script.base.eraseIds

/--
Tests that shrinking keeps a candidate only if it fails in the same way as the original fuzz run. In
the test, a fuzz run with fewer edits fails in another LSP feature, so both edits remain in the
shrunk fuzz run.
-/
@[test]
def shrinkKeepsFailure : Test := do
  let exec (r : Run) : Seen (Option Failure) := do
    discard <| recording (fun _ => none) r
    if !(toJson r.script.base).compress.contains "pasta" then return none
    let change : Change :=
      if r.script.edits.size ≥ 2 then .onlyDiagnostic .cold default else .symbols default
    return some (.semantic 1 1 true "" none #[] #[{ change, range? := none, context? := none }])
  let run ← IO.ofExcept pastaRun
  let some original := (exec run).run' #[]
    | failHere "the original fuzz run doesn't fail"
  let (result, _) := (shrink (sameFailure original exec) run (failing 1)).run #[]
  assertBEq 2 result.run.script.edits.size
  assertTrue ((sameFailure original exec result.run).run' #[]).isSome "the same failure"
  assertTrue (result.run.script.base.nodeCount < run.script.base.nodeCount) "a smaller base"

/--
Tests that shrinking executes exactly as many candidates as the parameter {lit}`maxAttempts` of
{name}`shrink` allows, when none fails and the shrink strategies give more.
-/
@[test]
def shrinkBudget : Test := do
  let (run, _) ← IO.ofExcept targetRun
  let (_, seen) := (shrink (recording fun _ => none) run (failing 1) (maxAttempts := 5)).run #[]
  assertBEq 5 seen.size
