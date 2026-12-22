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
meta import VersoTests.Incremental.Extraction.Orchard
meta import Verso.Doc.Elab.ExtractionRecord

set_option doc.verso true

/-!
Tests of the trace records that the pieces of extracted syntax and the steps of a directive with
extraction report in the trace class `Elab.Verso.extraction`, which the fuzzer's reuse oracle reads.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard` in the language server.
-/

namespace Verso.Tests.Incremental.Extraction.Records

open Lean Elab Command Language
open Verso.Doc.Elab (extractionRecord?)
open Verso.Tests.Incremental.Extraction.Orchard
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt)
open Verso.Doc.Concrete.ReuseMeasure (parseBlockChildTrace)

/--
The messages after the elaboration of {name}`old` and after that of {name}`new` with the old
snapshots, with the trace class `Elab.Verso.extraction`.
-/
meta def elabTracedEdit (old new : String) :
    CommandElabM (Array (Position × String) × Array (Position × String)) := do
  let opts := (← serverOptions).setBool `trace.Elab.Verso.extraction true
  let before ← elabInputWith opts old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInputWith opts new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree)

/--
The records among {name}`messages`, each as its place, then the text at its range in {name}`text`
for a piece or the step's number for a step.
-/
meta def describe (text : String) (messages : Array (Position × String)) : List String :=
  let records := messages.filterMap (extractionRecord? ·.2) |>.qsort (·.place < ·.place)
  records.toList.map fun r => match r.step? with
    | some i => s!"{r.place}: step {i}"
    | none =>
      let range := String.Pos.Raw.extract text ⟨r.start⟩ ⟨r.stop⟩
      s!"{r.place}: {range.takeWhile (· != '\n')}"

/-- An orchard with pieces in the order {lit}`apple`, {lit}`birch`, step 0, {lit}`pear`. -/
meta def grove (last : String) : String :=
  docs s!":::orchard (first := 1)\nOaks \{fruit 2}[apple] grow slowly.\n\n```seed 1\nbirch\n```\n\n\
    Moss \{fruit}[pear] covers the stones.\n\nLeaves fall {last}.\n:::\n"

/-
Each piece and step reports a record with its place in the order of elaboration and its range. A
reused piece or step reports its old record again, and one that runs again reports a new one. A
step's record has the directive's range, so an edit that moves the directive's end runs the step
and everything after it again.
-/
/--
info: records: [0: {fruit 2}[apple], 1: ```seed 1, 2: step 0, 3: {fruit}[pear]]
edit in the body of the same length: reported again: 4 of 4
longer edit in the body: reported again: 2 of 4
edit in pear: reported again: 3 of 4
-/
#test_msgs in
run_cmd do
  let old := grove "in October"
  let (beforeSame, afterSame) ← elabTracedEdit old (grove "in January")
  let (before, after) ← elabTracedEdit old (grove "in the fall")
  let again (before after : Array (Position × String)) :=
    (before.filter (extractionRecord? ·.2 |>.isSome)).filter (after.contains ·) |>.size
  let (beforePear, afterPear) ← elabTracedEdit old (old.replace "[pear]" "[plum]")
  logInfo m!"records: {describe old before}\n\
    edit in the body of the same length: reported again: {again beforeSame afterSame} of 4\n\
    longer edit in the body: reported again: {again before after} of 4\n\
    edit in pear: reported again: {again beforePear afterPear} of 4"

/-
A child of the body that is a placeholder, or that contains one, has the range of the syntax that it
stands for in its trace record of `Elab.Verso.blocks`.
-/
/-- info: [Oaks {fruit 2}[apple] grow slowly., ```seed 1, Moss {fruit}[pear]] -/
#test_msgs in
run_cmd do
  let text := docs ":::orchard\nOaks {fruit 2}[apple] grow slowly.\n\n```seed 1\nbirch\n```\n\n\
    Moss {fruit}[pear]\n:::\n"
  let opts := (← serverOptions).setBool `trace.Elab.Verso.blocks true
  let st ← elabInputWith opts text none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  let children := (← reportedAt tree).flatMap (parseBlockChildTrace ·.2)
  let shown := children.qsort (·.startPos < ·.startPos) |>.toList.map fun b =>
    (String.Pos.Raw.extract text b.startPos b.stopPos).takeWhile (· != '\n')
  logInfo m!"{shown}"

/-- The ranges of the messages of the snapshots of {name}`t` that start with {name}`start`. -/
meta partial def rangesOf (t : SnapshotTree) (start : String) :
    IO (Array (Position × Option Position)) := do
  let mut out := #[]
  for m in t.element.diagnostics.msgLog.toArray do
    if (← m.data.toString).startsWith start then out := out.push (m.pos, m.endPos)
  for c in t.children do
    if ← IO.hasFinished c.task then out := out ++ (← rangesOf c.get start)
  return out

/--
An orchard whose step and body log their references, and whose last paragraph ends with
{name}`last`.
-/
meta def groveLoggingReferences (last : String) : String :=
  docs s!":::orchard (first := 1) +refs\nOaks \{fruit 2}[apple] grow slowly.\n\n\
    ```seed 1\nbirch\n```\n\nLeaves fall {last}.\n:::\n"

/-- The state and the finished snapshot tree of {name}`input` elaborated after {name}`old?`. -/
meta def elabFinished (input : String) (old? : Option IncrementalState := none) :
    CommandElabM (IncrementalState × SnapshotTree) := do
  let st ← elabInputWith (← serverOptions) input old?
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return (st, tree)

/-
The step and the body of a directive with extraction run with the whole directive as their
reference. After an edit, their messages have the ranges of a fresh elaboration, also when the step
is reused. An edit that moves the directive's end to another line runs the step again, also when
the end's byte position is unchanged.
-/
/--
info: kinds: [Lean.Doc.Parser.Block.directive, Lean.Doc.Parser.Block.directive]
same length in the body: step reused: true, as fresh: true
a line break in the body: step reused: false, as fresh: true
-/
#test_msgs in
run_cmd do
  let old := groveLoggingReferences "in October"
  let (_, oldTree) ← elabFinished old
  let kinds := (← reportedAt oldTree).toList.filterMap fun (_, m) =>
    ((m.splitOn " has the reference ").drop 1).head?
  let stamp (t : SnapshotTree) := do
    return (← reportedAt t).filter (·.2.startsWith "first step stamped")
  let ranges (t : SnapshotTree) := do
    return (← rangesOf t "first step") ++ (← rangesOf t "the body has the reference")
  let mut lines := #[s!"kinds: {kinds}"]
  for (what, last) in [("same length in the body", "in January"),
      ("a line break in the body", "in\nOctober")] do
    let (before, beforeTree) ← elabFinished old
    let (_, after) ← elabFinished (groveLoggingReferences last) (some before)
    let (_, fresh) ← elabFinished (groveLoggingReferences last)
    lines := lines.push s!"{what}: step reused: {(← stamp beforeTree) == (← stamp after)}, \
      as fresh: {(← ranges after) == (← ranges fresh)}"
  logInfo ("\n".intercalate lines.toList)
