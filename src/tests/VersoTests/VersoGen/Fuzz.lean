/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoGen.Fuzz
import all VersoGen.Fuzz.Execute
import all VersoGen.Fuzz.Oracle
import all VersoGen.Fuzz.Run
import all VersoGen.Server.Basic
import Lean.Server.Test.Runner
import all VersoTests.VersoGen.BlockOutline
import Verso.Doc.Elab.LeanCodeRecord
import Verso.Doc.Elab.ExtractionRecord

set_option doc.verso true

/-!
Tests of the fuzzer's parts that don't need a language server: fuzz runs from seeds, saved fuzz
runs, the seed queue, the reuse and semantic oracles, crashes, and failure reports. When a test
fails, the fuzzer generates, saves, judges or reports a fuzz run wrongly.
-/

open Lean Lean.Lsp Errata VersoGen.Doc VersoGen.Edit VersoGen.Genre VersoGen.Server
  VersoGen.TextEdit VersoGen.Fuzz

open Verso.Doc.Concrete (BlockOutline)

open Verso.Doc.Elab (CommandRecord TacticRecord LeanCodeRecord leanCodeTracePrefix)

open Lean.Server.Test.Runner.Client (Hyp InteractiveGoal MsgEmbed)

open Verso.Tests.VersoGen.BlockOutline (outline recoveredOutline traceMessage)

namespace Verso.Tests.VersoGen.Fuzz

/-! # Fuzz Runs from Seeds -/

/-- The small size with fewer top-level blocks, parts and edits. -/
def smallerEntry : SizeEntry :=
  { SizeEntry.small with topLevelBlocks := 2...=4, parts := 0...=1, edits := 1...=3 }

/-- Small documents with few edits. -/
def smallGenConfig : GenConfig := { sizes := [(smallerEntry, 1)] }

/--
Tests that the fuzz runs of 20 seeds have at least one edit, and that both genre profiles occur
among the seeds.
-/
@[test]
def runsFromSeeds : Test := do
  for seed in 0...20 do
    result s!"seed {seed}" do
      let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig seed)
      assertTrue (1 ≤ run.script.edits.size) "at least one edit"
  result "both genre profiles" do
    let runs ← (List.range 20).mapM fun seed => IO.ofExcept (Run.ofSeed smallGenConfig seed)
    let profiles := runs.map (·.1.script.profile)
    assertTrue (profiles.contains "minimal" && profiles.contains "manual") "both profiles occur"

/-- Tests that some of the fuzz runs of 20 seeds have an edit whose replacements are reordered. -/
@[test]
def runsReorder : Test := do
  let runs ← (List.range 20).mapM fun seed => IO.ofExcept (Run.ofSeed smallGenConfig seed)
  assertTrue (runs.any (·.1.script.edits.any (·.permuteSeed?.isSome))) "some edits are reordered"

/--
Tests that the seeds' sizes follow the weights of the default mix. Of 2000 seeds, 76 to 84 percent
are small, 12 to 18 percent medium and 3 to 7 percent very large.
-/
@[test]
def sizesFollowWeights : Test := do
  let sizes := (List.range 2000).map fun seed => (Choices.ofSeed {} seed).size.name
  let count (name : String) := (sizes.filter (· == name)).length
  let bounds := [("small", 1520, 1680), ("medium", 240, 360), ("very-large", 60, 140)]
  for (name, least, most) in bounds do
    result name do
      assertTrue (least ≤ count name && count name ≤ most) s!"{count name} of 2000 seeds"

/--
Tests that fuzz runs with only the medium size have documents with the numbers of top-level
blocks and parts of the medium size's ranges and its numbers of children, and that the fuzz run's
description names the size and the numbers.
-/
@[test]
def oneSize : Test := do
  let g : GenConfig := { sizes := [(.medium, 1)] }
  for seed in 0...10 do
    result s!"seed {seed}" do
      let c := Choices.ofSeed g seed
      assertBEq "medium" c.size.name
      let s := c.params.sizes
      assertTrue (6 ≤ s.topLevelBlocks && s.topLevelBlocks ≤ 24 && s.parts ≤ 9)
        s!"{s.topLevelBlocks} top-level blocks and {s.parts} parts"
      assertBEq (repr Sizes.medium.topLevel).pretty (repr s.topLevel).pretty
      let (run, _) ← IO.ofExcept (Run.ofSeed g seed)
      assertBEq (some "medium") run.size?
      let described := s!"size medium blocks {s.topLevelBlocks} parts {s.parts} "
      assertTrue (run.describe.contains described) run.describe

/--
Tests that a fuzz run saved as a fuzz run loads with the same size and description, and that one
saved as an edit script keeps the numbers of its document's size.
-/
@[test]
def savedRunKeepsSize : Test := do
  let (run, _) ← IO.ofExcept (Run.ofSeed { sizes := [(.medium, 1)] } 2)
  let dir := scratchDir "." "fuzz-saved"
  result "fuzz run" do
    saveJson run (dir / "size.json")
    let loaded ← Run.load (dir / "size.json")
    assertBEq (some "medium") loaded.size?
    assertBEq run.describe loaded.describe
  result "edit script" do
    run.saveScript (dir / "size-script.json")
    let loaded ← Run.load (dir / "size-script.json")
    assertBEq (toJson run.script.provenance).compress (toJson loaded.script.provenance).compress

/--
Tests that the fuzz runs of very large documents get a fixed delay and one or two edits wanted,
compare no intermediate states, have a time limit of at least 300 seconds, and say so in their
description. A size that has no such bounds keeps the configuration.
-/
@[test]
def veryLargeBounds : Test := do
  let g : GenConfig := { sizes := [(.veryLarge, 1)] }
  let choices := (List.range 200).map (Choices.ofSeed g)
  assertTrue (choices.all (·.delay != .waitForDiagnostics)) "no fuzz run waits for diagnostics"
  assertTrue (choices.all fun c => 1 ≤ c.edits && c.edits ≤ 2) "one or two edits are wanted"
  let waitOnly : GenConfig := { g with delays := [.waitForDiagnostics], delays_ne_nil := by simp }
  assertTrue ((Choices.ofSeed waitOnly 0).delay == .waitForDiagnostics)
    "the delay is a wait when it is the only delay"
  let config : Run.Config := { timeLimit := 1000 }
  assertBEq config (config.forSize .medium)
  let veryLarge := config.forSize .veryLarge
  assertBEq IntermediateStates.none veryLarge.intermediateStates
  assertBEq 300000 veryLarge.timeLimit
  let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig 0)
  let described := { run with config := veryLarge }.describe
  assertTrue (described.endsWith " no intermediate states time limit 300000 ms") described

/--
Tests that the summary of fuzz runs has a line for each size that some of them have, with the number
of runs and of failures, the total time and the median time, in the order of the sizes.
-/
@[test]
def summaryPerSize : Test := do
  let records : Array RunRecord := #[
    { size? := some "very-large", failed := false, ms := 9000 },
    { size? := some "small", failed := false, ms := 30 },
    { size? := some "small", failed := true, ms := 10 },
    { size? := some "small", failed := false, ms := 20 },
    { size? := none, failed := true, ms := 5 },
    { size? := some "small", failed := false, ms := 40 }]
  let sizes := ["small", "medium", "very-large"]
  assertBEq #[
      "small: 4 fuzz runs, 1 failed, 100 ms in total, median 20 ms",
      "very-large: 1 fuzz runs, 0 failed, 9000 ms in total, median 9000 ms",
      "not generated: 1 fuzz runs, 1 failed, 5 ms in total, median 5 ms"]
    (sizeSummary sizes records)
  assertBEq #[] (sizeSummary sizes #[])

/--
Tests that a fuzz run saved as an edit script or as a fuzz run loads with the same edit script,
delay, hover seed and configuration.
-/
@[test]
def savedRunKeepsConfig : Test := do
  let config : Run.Config :=
    { hovers := 3, intermediateStates := .typo, languageServerChecks := false, timeLimit := 9000 }
  let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig 5 config)
  let run := { run with delay := .ms 20, hoverSeed := 77 }
  assertTrue (config != {}) "the configuration differs from the default one"
  result "edit script" do
    let file := scratchDir "." "fuzz-saved" / "script.json"
    run.saveScript file
    let loaded ← Run.load file
    assertBEq (toJson run.script).compress (toJson loaded.script).compress
    assertBEq run.delay loaded.delay
    assertBEq run.hoverSeed loaded.hoverSeed
    assertBEq config loaded.config
    assertBEq (toJson run.script).compress (toJson (← EditScript.load file)).compress
  result "fuzz run" do
    let file := scratchDir "." "fuzz-saved" / "run.json"
    saveJson run file
    assertBEq (toJson run).compress (toJson (← Run.load file)).compress

/--
Tests that a saved fuzz run without a configuration loads with the default one, and that a
configuration that doesn't decode is an error that names the file and gives the decoder's message.
A configuration saved with the field {lit}`intermediateStates` as a Boolean doesn't decode.
-/
@[test]
def savedRunConfigDecoded : Test := do
  let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig 5 { hovers := 3 })
  let file := scratchDir "." "fuzz-saved" / "config.json"
  -- The fuzz run as a fuzz run or as an edit script, with the configuration `config?` or none
  let saved (asRun : Bool) (config? : Option Json) : Json :=
    let json := if asRun then toJson run else (toJson run.script).mergeObj <|
      Json.mkObj [("delay", toJson run.delay), ("hoverSeed", run.hoverSeed)]
    match json, config? with
    | .obj fields, some config => .obj (fields.insert "config" config)
    | .obj fields, none => .obj (fields.erase "config")
    | json, _ => json
  let badConfigs := [
    ("a configuration that doesn't decode", Json.mkObj [("hovers", "many")]),
    ("an older configuration", Json.mkObj [("hovers", 8), ("intermediateStates", true),
      ("languageServerChecks", true), ("timeLimit", 120000)])]
  for (form, asRun) in [("edit script", false), ("fuzz run", true)] do
    result s!"{form} without a configuration" do
      saveJson (saved asRun none) file
      assertBEq ({} : Run.Config) (← Run.load file).config
    for (name, config) in badConfigs do
      result s!"{form} with {name}" do
        saveJson (saved asRun (some config)) file
        let .error decoderMessage := (fromJson? config : Except String Run.Config)
          | failHere "the configuration doesn't decode"
        match ← (Run.load file).toBaseIO with
        | .ok _ => failHere "the file was read as a fuzz run"
        | .error e =>
          let e := toString e
          assertTrue (e.startsWith s!"Failed to deserialize fuzz run from {file}: ") e
          assertTrue (e.contains decoderMessage) e

/--
Tests that a configuration saved without the fields {lit}`stallCheck` and {lit}`earlyRequests`
decodes with the stall oracle and the early requests switched on.
-/
@[test]
def savedConfigWithoutNewerFields : Test := do
  let config := Json.mkObj [("hovers", 3), ("proofStates", 8), ("intermediateStates", "typo"),
    ("languageServerChecks", false), ("timeLimit", 9000)]
  let decoded ← IO.ofExcept (fromJson? config : Except String Run.Config)
  let expected : Run.Config :=
    { hovers := 3, intermediateStates := .typo, languageServerChecks := false, timeLimit := 9000 }
  assertBEq expected decoded
  assertTrue (decoded.stallCheck && decoded.earlyRequests) "both are on"

/--
Tests that an edit script without a delay and a hover seed loads with the default ones, and that a
delay or hover seed that doesn't decode is an error that names it.
-/
@[test]
def savedScriptFieldsDecoded : Test := do
  let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig 5)
  let file := scratchDir "." "fuzz-saved" / "fields.json"
  let script (fields : List (String × Json)) : Json :=
    (toJson run.script).mergeObj (Json.mkObj fields)
  result "without a delay and a hover seed" do
    saveJson (script []) file
    let loaded ← Run.load file
    assertBEq Delay.waitForDiagnostics loaded.delay
    assertBEq 0 loaded.hoverSeed
  let badFields := [("delay", "the delay", Json.str "soon"),
    ("hoverSeed", "the hover seed", Json.str "many")]
  for (field, name, value) in badFields do
    result s!"{name} that doesn't decode" do
      saveJson (script [(field, value)]) file
      match ← (Run.load file).toBaseIO with
      | .ok _ => failHere "the file was read as a fuzz run"
      | .error e => assertTrue ((toString e).contains name) (toString e)

/--
Tests that the error for a JSON file that doesn't decode as a fuzz run names the kind of value and
the file.
-/
@[test]
def loadErrorNamesFile : Test := do
  let file := scratchDir "." "fuzz-saved" / "not-a-run.json"
  saveJson (Json.mkObj [("seeds", "autumn leaves")]) file
  match ← (Run.load file).toBaseIO with
  | .ok _ => failHere "the file was read as a fuzz run"
  | .error e =>
    let prefix_ := s!"Failed to deserialize fuzz run from {file}: "
    assertTrue ((toString e).startsWith prefix_) s!"the error starts with '{prefix_}': {e}"

/--
Tests that a delay is read from a number of milliseconds, with or without the suffix {lit}`ms`, or
from {lit}`wait`, and that other words are rejected.
-/
@[test]
def delaysParse : Test := do
  assertBEq (some (Delay.ms 20)) (Delay.parse? "20")
  assertBEq (some (Delay.ms 20)) (Delay.parse? "20ms")
  assertBEq (some Delay.waitForDiagnostics) (Delay.parse? "wait")
  assertBEq none (Delay.parse? "soon")

/--
Tests that the fuzzer waits for diagnostics after the LSP edits of an edit sequence split with
{name}`SplitStrategy.typo` only when it compares the sequence's intermediate states.
-/
@[test]
def typoDelay : Test := do
  let (run, _) ← IO.ofExcept (Run.ofSeed smallGenConfig 5)
  let run := { run with delay := .ms 20 }
  result "intermediate states compared" do
    assertBEq Delay.waitForDiagnostics (run.delayFor .typo)
  result "no intermediate states" do
    assertBEq (Delay.ms 20) ({ run with config.intermediateStates := .none }.delayFor .typo)

/-- Tests that concurrent tasks that take seeds from one {name}`SeedQueue` take each seed once. -/
@[test]
def queueGivesEachSeedOnce : Test := do
  let queue ← SeedQueue.new 1000 (some 2999)
  let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut taken := #[]
    repeat
      let some seed ← queue.take? | break
      taken := taken.push seed
    return taken
  let mut seeds := #[]
  for task in tasks do
    seeds := seeds ++ (← IO.ofExcept (← IO.wait task))
  assertBEq ((Array.range 2000).map (1000 + ·)) (seeds.qsort (· < ·))

/-! # The Reuse Oracle -/

/-- Three paragraphs, the top-level blocks of the reuse oracle's tests. -/
def threeParagraphs : String := "First paragraph.\n\nSecond paragraph.\n\nThird paragraph.\n"

/-- A message of `Elab.Verso.blocks` for a top-level block, elaborated at {name}`time`. -/
def blockTrace (block : BlockOutline) (time : String) : TextDiagnostic :=
  { pos := ⟨0, 0⟩, severity := "info", text := traceMessage #[block] time }

/--
Tests that the reuse oracle reports a block that ends before the edit's first change when it is
elaborated again with the same range. After several LSP edits, the last block that starts before
that change may be elaborated again. Blocks with another range or without a range aren't reported.
-/
@[test]
def reuseOracle : Test := do
  let blocks ← outline threeParagraphs
  let (first, second, third) := (blocks[0]!, blocks[1]!, blocks[2]!)
  let before := blocks.map (blockTrace · "10:00")
  -- After an edit at the third paragraph's start, the command of the second paragraph differs,
  -- since that command ends where the third paragraph starts.
  let check (oneEdit : Bool) (after : Array TextDiagnostic) :=
    reuseViolation? minimalProfile threeParagraphs blocks third.startPos oneEdit before after
  let secondAgain :=
    #[blockTrace first "10:00", blockTrace second "10:01", blockTrace third "10:01"]
  result "the block right before the edit is a violation after one LSP edit" do
    assertTrue (check true secondAgain).isSome "a violation"
  result "the block right before the edit isn't a violation after more LSP edits" do
    -- An intermediate state can change the second paragraph.
    assertBEq none (check false secondAgain)
  result "a block further back is a violation after more LSP edits" do
    let firstAgain :=
      #[blockTrace first "10:01", blockTrace second "10:00", blockTrace third "10:01"]
    assertTrue (check false firstAgain).isSome "a violation"
  result "a block that is elaborated again with another range isn't a violation" do
    -- After the edit, the second and third paragraphs are one block.
    let joinedText := "First paragraph.\n\nSecond paragraph.\nThird paragraph.\n"
    let joined ← outline joinedText
    let after := #[blockTrace first "10:00", blockTrace joined[1]! "10:01"]
    assertBEq none (reuseViolation? minimalProfile joinedText blocks (threeParagraphs.firstDiffPos
        joinedText)
      true before after)
  result "a block without a range isn't a violation" do
    -- In a fuzz run of seed 1094, the fuzzer typed `* a* b`. The parser's error recovery gives a
    -- list block whose trace record has no range.
    let rangeless : BlockOutline := {
      kind := ``Lean.Doc.Parser.Block.ul, range? := none, size := 1, digest := "",
      hasMissing := true }
    let withRangeless := blocks.push rangeless
    let prev := before.push (blockTrace rangeless "10:00")
    let after := before.push (blockTrace rangeless "10:01")
    assertBEq none (reuseViolation? minimalProfile threeParagraphs withRangeless third.startPos
        false prev after)

/--
A message of `Elab.Verso.blocks` for a child of a list, a description list, a block quote, or an
item of a list or a description list, elaborated at {name}`time`.
-/
def childTrace (child : BlockOutline) (time : String) : TextDiagnostic :=
  { pos := ⟨0, 0⟩, severity := "info", text := Verso.Doc.Concrete.ReuseMeasure.tracePrefix ++
    (toJson ({ elaborated := time, nested := true, blocks := #[child] } :
      Verso.Doc.Concrete.BlockElabOutline)).pretty }

/--
The trace records of the children of {name}`container` after an edit. A child in {name}`before` and
not in {name}`again` has its record from 10:00, and the other children have new records.
-/
def childTraces (container : BlockOutline) (before again : Array BlockOutline) :
    Array TextDiagnostic :=
  container.children.flatMap (·.flatten) |>.map fun c =>
    childTrace c (if before.contains c && !again.contains c then "10:00" else "10:01")

/--
A message of `Elab.Verso.blocks` for a top-level block with the flags {name}`hasMissing` and
{name}`recovered`, elaborated at {name}`time`.
-/
def partialTrace (block : BlockOutline) (hasMissing recovered : Bool) (time : String) :
    TextDiagnostic :=
  { pos := ⟨0, 0⟩, severity := "info", text := Verso.Doc.Concrete.ReuseMeasure.tracePrefix ++
    (toJson ({ elaborated := time, hasMissing, recovered, blocks := #[block] } :
      Verso.Doc.Concrete.BlockElabOutline)).pretty }

structure ListItems where
  blocks : Array BlockOutline
  list : BlockOutline
  first : BlockOutline
  second : BlockOutline
  third : BlockOutline

def ListItems.of (text : String) : TestM ListItems := do
  let blocks ← outline text
  let some list := blocks[0]? | failHere "no list"
  let some (first, second, third) :=
      do pure (← list.children[0]?, ← list.children[1]?, ← list.children[2]?)
    | failHere "the list has fewer than three items"
  return { blocks, list, first, second, third }

def nestedItems : String := "* Oaks grow.\n\n* Moss spreads.\n\n* Leaves fall:\n\n  * in October.\n"

/--
Tests that the reuse oracle requires the first two items of a list and the paragraph of its third
item to be reused after one LSP edit changes a list inside the third item. Elaborating one of them
again is a violation, and so is elaborating the items without snapshots. After an edit sequence of
more LSP edits that the fuzzer didn't wait between, the items may be elaborated again.
-/
@[test]
def reuseOracleChildren : Test := do
  let text := nestedItems
  let ⟨blocks, list, first, second, third⟩ ← ListItems.of text
  let some para := third.children[0]? | failHere "the third item has no paragraph"
  let editPos := (text.find "October").offset
  let unchanged := #[first, second, para]
  let children := list.children.flatMap (·.flatten)
  let prev := #[blockTrace list "10:00"] ++ childTraces list children #[]
  let check (oneEdit : Bool) (after : Array TextDiagnostic) :=
    reuseViolation? minimalProfile text blocks editPos oneEdit prev (#[blockTrace list "10:01"] ++
        after)
  result "reused children before the edit aren't a violation after one LSP edit" do
    assertBEq none (check true (childTraces list unchanged #[]))
  result "an item before the edited item is a violation after one LSP edit" do
    assertTrue (check true (childTraces list unchanged #[first])).isSome "a violation"
  result "a paragraph before the edited list in an item is a violation after one LSP edit" do
    assertTrue (check true (childTraces list unchanged #[para])).isSome "a violation"
  result "a list that elaborates its items without snapshots is a violation after one LSP edit" do
    assertTrue (check true #[]).isSome "a violation"
  result "an item before the edited item isn't a violation after more LSP edits" do
    assertBEq none (check false (childTraces list unchanged #[first]))

/--
Tests that the children before the edit must be reused at the end of an edit sequence of more LSP
edits when the fuzzer waited for the diagnostics after each of them. The last top-level block that
starts before the edit may still be elaborated again, and so may a child that differs in one of the
intermediate states.
-/
@[test]
def reuseOracleWaitedSequence : Test := do
  let text := nestedItems
  let ⟨blocks, list, first, second, third⟩ ← ListItems.of text
  let some para := third.children[0]? | failHere "the third item has no paragraph"
  let editPos := (text.find "October").offset
  let unchanged := #[first, second, para]
  let prev := #[blockTrace list "10:00"] ++ childTraces list (list.children.flatMap (·.flatten)) #[]
  let check (after : Array TextDiagnostic) :=
    reuseViolation? minimalProfile text blocks editPos false prev (#[blockTrace list "10:01"] ++
        after)
      (waited := true)
  result "reused children before the edit aren't a violation" do
    assertBEq none (check (childTraces list unchanged #[]))
  result "an item before the edited item is a violation" do
    assertTrue (check (childTraces list unchanged #[first])).isSome "a violation"
  result "a paragraph before the edited list in an item is a violation" do
    assertTrue (check (childTraces list unchanged #[para])).isSome "a violation"
  result "an item that differs in an intermediate state isn't a violation" do
    let changed := { list with children := #[{ first with digest := "changed" }, second, third] }
    assertBEq none (reuseViolation? minimalProfile text blocks editPos false prev
      (#[blockTrace list "10:01"] ++ childTraces list unchanged #[first]) (waited := true)
      (intermediate := #[#[blockTrace changed "10:00"]]))
  result "the top-level block right before the edit isn't a violation" do
    let paragraphs ← outline threeParagraphs
    let some (first, second, third) :=
        do pure (← paragraphs[0]?, ← paragraphs[1]?, ← paragraphs[2]?)
      | failHere "fewer than three paragraphs"
    let before := paragraphs.map (blockTrace · "10:00")
    let after := #[blockTrace first "10:00", blockTrace second "10:01", blockTrace third "10:01"]
    assertBEq none (reuseViolation? minimalProfile threeParagraphs paragraphs third.startPos false
        before after
      (waited := true))

/--
Tests that the items before the edited item must be reused when one LSP edit adds a parse error to
their list. The last item of recovered syntax, which ends at the parse error, may be elaborated
again.
-/
@[test]
def reuseOracleChildrenParseError : Test := do
  let text := nestedItems
  let ⟨blocks, list, first, second, third⟩ ← ListItems.of text
  let some para := third.children[0]? | failHere "the third item has no paragraph"
  let editPos := (text.find "October").offset
  let unchanged := #[first, second, para]
  let children := list.children.flatMap (·.flatten)
  let prev := #[blockTrace list "10:00"] ++ childTraces list children #[]
  result "an item before the edited item is a violation when the list becomes partial syntax" do
    assertTrue (reuseViolation? minimalProfile text blocks editPos true prev
      (#[partialTrace list true false "10:01"] ++ childTraces list unchanged #[first])).isSome
      "a violation"
  -- Recovered syntax that ends with the second item, so that the item ends at the parse error.
  let range? := do
    let r ← list.range?
    let s ← second.range?
    pure { r with stop := s.stop, stopPosition := s.stopPosition }
  let recovered :=
    partialTrace { list with children := #[first, second], range? } true true "10:01"
  result "the last item of recovered syntax, which ends at a parse error, isn't a violation" do
    assertBEq none (reuseViolation? minimalProfile text blocks editPos true prev
      (#[recovered] ++ childTraces list unchanged #[second]))
  result "an item before it in that syntax is a violation" do
    assertTrue (reuseViolation? minimalProfile text blocks editPos true prev
      (#[recovered] ++ childTraces list unchanged #[first])).isSome "a violation"

/--
Tests that an item may be elaborated again when one LSP edit adds a paragraph to it.
-/
@[test]
def reuseOracleAddedParagraph : Test := do
  let oldText := "* Oaks grow.\n\n* Moss spreads.\n"
  let newText := "* Oaks grow.\n\n  Leaves fall.\n\n* Moss spreads.\n"
  let some oldList := (← outline oldText)[0]? | failHere "no list"
  let some newList := (← outline newText)[0]? | failHere "no list after the edit"
  let prev := #[blockTrace oldList "10:00"] ++ childTraces oldList #[] #[]
  let after := #[blockTrace newList "10:01"] ++ childTraces newList #[] #[]
  assertBEq none (reuseViolation? minimalProfile newText #[oldList] (oldText.firstDiffPos newText)
      true prev after)

/--
Tests that a changed list may be elaborated again with the range of a required item.
-/
@[test]
def reuseOracleListWithItemRange : Test := do
  -- The edit removes the second item of a list in a block quote, and the list is elaborated again
  -- with the first item's range.
  let oldText := "> * Placerat\n\n  * dictum\n"
  let newText := "> * Placerat\n"
  let some quote := (← outline oldText)[0]? | failHere "no block quote"
  let some newQuote := (← outline newText)[0]? | failHere "no block quote after the edit"
  let some (item, list) :=
      do pure ((← (← quote.children[0]?).children[0]?), ← newQuote.children[0]?)
    | failHere "no list"
  let prev := #[blockTrace quote "10:00", childTrace item "10:00"]
  let after := #[blockTrace newQuote "10:01", childTrace list "10:01", childTrace item "10:00"]
  assertBEq none (reuseViolation? minimalProfile newText #[quote] (oldText.firstDiffPos newText)
      true prev after)

/--
Tests that a required list that is elaborated again is a violation, even when the unchanged record
of its only item has the same range.
-/
@[test]
def reuseOracleOneItemList : Test := do
  -- A list with one item has the item's range, so the item's unchanged record doesn't show that the
  -- list was reused.
  let text := "* Oaks grow.\n\n* Moss:\n\n  * Ferns uncurl.\n\n  Lichens spread in October.\n"
  let blocks ← outline text
  let some list := blocks[0]? | failHere "no list"
  let some inner := (list.children[1]?.bind (·.children[1]?)) | failHere "no list in an item"
  let children := list.children.flatMap (·.flatten)
  let prev := #[blockTrace list "10:00"] ++ childTraces list children #[]
  let after := #[blockTrace list "10:01"] ++ childTraces list children #[inner]
  assertTrue (reuseViolation? minimalProfile text blocks (text.find "October").offset true prev
      after).isSome
    "a violation"

def threeItems : String := "* Oaks grow.\n\n* Moss spreads.\n\n* Leaves fall in October.\n"

/--
Tests that the items before the edited item must be reused when the reuse oracle checks one LSP edit
of a longer edit sequence. They must be reused whether or not error recovery gives the list as a
null node, before the edit or after it.
-/
@[test]
def reuseOracleLspEdit : Test := do
  let text := threeItems
  let ⟨blocks, list, first, second, _⟩ ← ListItems.of text
  let prev (recovered : Bool) :=
    #[partialTrace list recovered recovered "10:00"] ++
      childTraces list (list.children.flatMap (·.flatten)) #[]
  let check (before after : Bool) (again : BlockOutline) :=
    reuseViolation? minimalProfile text blocks (text.find "October").offset false (prev before)
      (#[partialTrace list after after "10:01"] ++ childTraces list #[first, second] #[again])
      (lspEdit := true)
  result "an item before the edited item is a violation in recovered syntax" do
    assertTrue (check true true first).isSome "a violation"
  result "an item before the edited item is a violation without a parse error" do
    assertTrue (check false false first).isSome "a violation"
  result "an item before the edited item is a violation when the parse error appears" do
    assertTrue (check false true first).isSome "a violation"
  result "an item before the edited item is a violation when the parse error disappears" do
    assertTrue (check true false first).isSome "a violation"

/--
Tests that the last item that starts before one LSP edit of a longer edit sequence must be reused
when its syntax is unchanged. Inserting a blank line before the third item leaves the second item
unchanged. Turning the third item's marker into spaces moves its paragraph into the second item,
which may then be elaborated again.
-/
@[test]
def reuseOracleLastItem : Test := do
  let text := threeItems
  let ⟨blocks, list, first, second, _⟩ ← ListItems.of text
  let prev :=
    #[partialTrace list false false "10:00"] ++
      childTraces list (list.children.flatMap (·.flatten)) #[]
  result "the last item that starts before the edit isn't a violation when it changed" do
    let newText := "* Oaks grow.\n\n* Moss spreads.\n\n  Leaves fall in October.\n"
    let some newList := (← outline newText)[0]? | failHere "no list after the edit"
    let some newSecond := newList.children[1]? | failHere "no second item after the edit"
    assertTrue (newSecond.stopPos > second.stopPos) "the second item didn't grow"
    let after := #[partialTrace newList false false "10:01"] ++ childTraces newList #[first] #[]
    assertBEq none (reuseViolation? minimalProfile newText blocks (text.firstDiffPos newText) false
        prev after
      (lspEdit := true))
  result "the last item that starts before the edit is a violation when it is unchanged" do
    let newText := "* Oaks grow.\n\n* Moss spreads.\n\n\n* Leaves fall in October.\n"
    let some newList := (← outline newText)[0]? | failHere "no list after the edit"
    assertBEq (some second) newList.children[1]?
    assertBEq 3 newList.children.size
    let after := #[partialTrace newList false false "10:01"] ++ childTraces newList #[first] #[]
    assertTrue (reuseViolation? minimalProfile newText blocks (text.firstDiffPos newText) false
        prev after
      (lspEdit := true)).isSome "a violation"

/--
Tests that the reuse oracle requires the children before the edit up to the first changed item. The
paragraph of the edited item is required only when no item before it changed.
-/
@[test]
def requiredChildrenPrefix : Test := do
  let text := "* Oaks grow.\n\n* Moss spreads.\n\n* Leaves fall:\n\n  Late in October.\n"
  let ⟨blocks, list, first, second, third⟩ ← ListItems.of text
  let some para := third.children[0]? | failHere "the third item has no paragraph"
  let editPos := (text.find "October").offset
  let starts (after : BlockOutline) :=
    (requiredReusedChildren minimalProfile blocks #[after] editPos).map (·.startPos)
  result "every child before the edit is required when none changed" do
    assertBEq #[first.startPos, second.startPos, para.startPos] (starts list)
  result "no child after a changed child is required, nor below it" do
    let changed := { first with digest := "changed" }
    let after := { list with children := #[changed, second, third] }
    assertBEq #[] (starts after)
  result "the children of the edited item aren't required after a changed item before it" do
    let changed := { second with digest := "changed" }
    let after := { list with children := #[first, changed, third] }
    assertBEq #[first.startPos] (starts after)

/-- Tests that the reuse oracle requires a directive's children before the edit, at every depth. -/
@[test]
def requiredChildrenDirective : Test := do
  let text := ":::note\nOaks grow.\n\n* Moss spreads.\n\n* Leaves fall in October.\n:::\n"
  let blocks ← outline text
  let some directive := blocks[0]? | failHere "no directive"
  let some para := directive.children[0]? | failHere "the directive has no paragraph"
  let some item := directive.children[1]?.bind (·.children[0]?)
    | failHere "the directive has no list with an item"
  assertBEq #[para.startPos, item.startPos]
    ((requiredReusedChildren minimalProfile blocks blocks (text.find "October").offset).map
        (·.startPos))

/--
Tests that the reuse oracle requires the items of a list to be reused after an edit that appends an
item to the list. The edit starts after the blank line that follows the list, so only the list after
the edit contains the edit's first changed position. Elaborating every item again is a violation.
-/
@[test]
def requiredChildrenAppendedItem : Test := do
  let text := "* Oaks grow.\n\n* Moss spreads.\n\n"
  let newText := text ++ "* Leaves fall.\n"
  let blocks ← outline text
  let some list := blocks[0]? | failHere "no list"
  let some newList := (← outline newText)[0]? | failHere "no list after the edit"
  let editPos := text.firstDiffPos newText
  assertTrue (list.stopPos < editPos) "the list before the edit ends before the edit"
  result "the items before the edit are required" do
    assertBEq (list.children.map (·.startPos))
      ((requiredReusedChildren minimalProfile blocks #[newList] editPos).map (·.startPos))
  result "elaborating every item again is a violation" do
    let prev := #[partialTrace list false false "10:00"] ++
      childTraces list (list.children.flatMap (·.flatten)) #[]
    let after := #[partialTrace newList false false "10:01"] ++ childTraces newList #[] #[]
    assertTrue (reuseViolation? minimalProfile newText blocks editPos true prev after).isSome
        "a violation"

/--
The reuse oracle's check after an edit sequence of several LSP edits that the fuzzer didn't wait
between, whose states have the texts {name}`texts`, first the text before the sequence. The edit
position is {name}`editPos`, and {name}`prev` are the diagnostics before the sequence. The
diagnostics after it are a new trace record of the list {name}`list` and those of
{name}`childTraces` for the list's children, with {name}`again` elaborated again.
-/
def checkUnwaited (texts : Array String) (editPos : String.Pos.Raw) (prev : Array TextDiagnostic)
    (list : BlockOutline) (again : Array BlockOutline) (withStates := true) :
    IO (Option String) := do
  let states ← texts.mapM (parseTopLevelBlocks · 0)
  let some text := texts.back? | return none
  let some newList := (← outline text)[0]? | return none
  let before := (blockOutlines prev)
  let after := #[blockTrace newList "10:01"] ++
    childTraces newList (list.children.flatMap (·.flatten)) again
  return reuseViolation? minimalProfile text before editPos false prev after
    (states := if withStates then states else #[])

/--
Tests that the items before the edited item must be reused after an edit sequence of several LSP
edits that the fuzzer didn't wait between. Every state keeps the list and the edited item outside
their children.
-/
@[test]
def reuseOracleUnwaitedSequence : Test := do
  let text := threeItems
  let ⟨_, list, first, second, _⟩ ← ListItems.of text
  let editPos := (text.find "October").offset + "October"
  let typed (s : String) := text.replace "October" s!"October{s}"
  let texts := #[text, typed "x", typed "xy"]
  let prev := #[blockTrace list "10:00"] ++ childTraces list (list.children.flatMap (·.flatten)) #[]
  result "reused items before the edit aren't a violation" do
    assertBEq none (← checkUnwaited texts editPos prev list #[])
  result "an item before the edited item that is elaborated again is a violation" do
    assertTrue (← checkUnwaited texts editPos prev list #[first]).isSome "a violation"
    assertTrue (← checkUnwaited texts editPos prev list #[second]).isSome "a violation"
  result "without the states, no item is required" do
    assertBEq none (← checkUnwaited texts editPos prev list #[first] (withStates := false))
  result "an item without a trace record before the sequence isn't required" do
    let withoutFirst := prev.filter fun d =>
      !(Verso.Doc.Concrete.ReuseMeasure.parseBlockChildTrace d.text).contains first
    assertBEq none (← checkUnwaited texts editPos withoutFirst list #[first])

/--
Tests the exceptions of the reuse oracle's rule for edit sequences that the fuzzer didn't wait
between. No item is required when error recovery gives the list as a null node in an intermediate
state, or when the list starts elsewhere in one. The children of an item whose syntax outside its
children differs in an intermediate state aren't required, and those of the blocks around it are.
-/
@[test]
def reuseOracleUnwaitedExceptions : Test := do
  let text := threeItems
  let ⟨_, list, first, _, _⟩ ← ListItems.of text
  let editPos := (text.find "October").offset + "October"
  let prev := #[blockTrace list "10:00"] ++ childTraces list (list.children.flatMap (·.flatten)) #[]
  result "error recovery in an intermediate state" do
    let recovered := text.replace "in October." "{note}"
    let some top := (← parseTopLevelBlocks recovered 0)[0]? | failHere "no block"
    assertTrue (top.isOfKind nullKind) "error recovery doesn't give a null node"
    assertBEq none (← checkUnwaited #[text, recovered, text] editPos prev list #[first])
  result "the list starts elsewhere in an intermediate state" do
    assertBEq none
      (← checkUnwaited #[text, "Moss.\n\n" ++ text, text] editPos prev list #[first])
  let text := ": Elm\n\n  It sheds.\n\n: Oak\n\n  It grows.\n\n  It sheds in October.\n"
  let some dl := (← outline text)[0]? | failHere "no description list"
  let some grows := (dl.children[1]?.bind (·.children[0]?)) | failHere "no paragraph"
  let some elm := dl.children[0]? | failHere "no first item"
  let editPos := (text.find "October").offset + "October"
  let prev := #[blockTrace dl "10:00"] ++ childTraces dl (dl.children.flatMap (·.flatten)) #[]
  let typed := text.replace "October" "Octobers"
  result "an item whose term differs in an intermediate state" do
    let renamed := typed.replace ": Oak" ": Ash"
    assertBEq none (← checkUnwaited #[text, renamed, typed] editPos prev dl #[grows])
    assertTrue (← checkUnwaited #[text, renamed, typed] editPos prev dl #[elm]).isSome
      "a violation"
  result "an item whose term is the same in every state" do
    assertTrue (← checkUnwaited #[text, typed, typed] editPos prev dl #[grows]).isSome
      "a violation"
  -- A space typed before the third item's marker makes the item a list in the second item.
  let text := "* Oaks grow.\n\n  * Moss spreads.\n\n  * Leaves fall.\n"
  let some list := (← outline text)[0]? | failHere "no list"
  let some moss := (list.children[0]?.bind (·.children[1]?)).bind (·.children[0]?)
    | failHere "no inner list"
  let editPos := (text.find "  * Leaves").offset
  let prev := #[blockTrace list "10:00"] ++ childTraces list (list.children.flatMap (·.flatten)) #[]
  let added := text.replace "  * Leaves" "  * Ferns uncurl.\n\n  * Leaves"
  result "an item that takes in the text after it in an intermediate state" do
    let indented := text.replace "  * Leaves" "   * Leaves"
    assertBEq none (← checkUnwaited #[text, indented, added] editPos prev list #[moss])
    assertTrue (← checkUnwaited #[text, added] editPos prev list #[moss]).isSome "a violation"

/--
Tests that the reuse oracle's rule for edit sequences that the fuzzer didn't wait between finds an
item only inside its list in each state. When the edited item is a top-level block of its own in a
state, the paragraph before the edit in it isn't required. When the item before it is, that item
isn't required.
-/
@[test]
def reuseOracleUnwaitedParentPath : Test := do
  let text := "* Oaks grow.\n\n* Elms grow.\n\n* Moss spreads.\n\n  Ferns uncurl in October.\n"
  let some list := (← outline text)[0]? | failHere "no list"
  let (some middle, some last) := (list.children[1]?, list.children[2]?) | failHere "no items"
  let some moss := last.children[0]? | failHere "no paragraph"
  let editPos := (text.find "October").offset + "October"
  let children := list.children.flatMap (·.flatten)
  let prev := #[blockTrace list "10:00"] ++ childTraces list children #[]
  let blocks ← parseTopLevelBlocks text 0
  let some top := blocks[0]? | failHere "no block"
  -- The list without one of its items, whose place is taken by an item node without a position,
  -- and the item as a top-level block of its own.
  let apart (b : BlockOutline) : IO (Array Syntax) := do
    let some item := (nodesInside top).find? fun n => syntaxStart? n == some b.startPos
      | throw <| .userError "no syntax of the item"
    let shorter := Id.run <| top.replaceM fun s =>
      if s.getKind == item.getKind && s.getPos? == item.getPos? then
        some (mkNode item.getKind #[])
      else none
    return #[shorter, item]
  let check (again : BlockOutline) (states : Array (Array Syntax)) :=
    let after := #[blockTrace list "10:01"] ++ childTraces list children #[again]
    reuseViolation? minimalProfile text (blockOutlines prev) editPos false prev after (states :=
        states)
  result "the edited item is apart from the list in a state" do
    assertTrue (check moss #[blocks, blocks]).isSome "a violation"
    assertBEq none (check moss #[blocks, ← apart last, blocks])
  result "the item before it is apart from the list in a state" do
    assertTrue (check middle #[blocks, blocks]).isSome "a violation"
    assertBEq none (check middle #[blocks, ← apart middle, blocks])

/--
Tests that the reuse oracle's rule for edit sequences that the fuzzer didn't wait between requires
the children of a directive before the edited child, whose closing delimiter moves in every state.
It doesn't require them when the directive's arguments differ in an intermediate state.
-/
@[test]
def reuseOracleUnwaitedDirective : Test := do
  let text := ":::aside \"Ferns\"\nOaks grow.\n\nMoss spreads.\n\nLeaves fall in October.\n:::\n"
  let some directive := (← outline text)[0]? | failHere "no directive"
  let some oaks := directive.children[0]? | failHere "no paragraph"
  let editPos := (text.find "October").offset + "October"
  let typed (s : String) := text.replace "October" s!"October{s}"
  let prev := #[blockTrace directive "10:00"] ++
    childTraces directive (directive.children.flatMap (·.flatten)) #[]
  let texts := #[text, typed "x", typed "xy"]
  result "reused children before the edit aren't a violation" do
    assertBEq none (← checkUnwaited texts editPos prev directive #[])
  result "a child before the edited child that is elaborated again is a violation" do
    assertTrue (← checkUnwaited texts editPos prev directive #[oaks]).isSome "a violation"
  result "arguments that differ in an intermediate state" do
    -- The argument has the same length in every state.
    let renamed := (typed "x").replace "Ferns" "Herbs"
    assertBEq none
      (← checkUnwaited #[text, renamed, typed "xy"] editPos prev directive #[oaks])

/--
Tests that the reuse oracle's rule for edit sequences that the fuzzer didn't wait between follows
the order of elaboration of a directive with priorities. A child after the edited child in that
order isn't required, and neither is a child whose place differs in an intermediate state.
-/
@[test]
def reuseOracleUnwaitedPriority : Test := do
  -- The directive `exhibit` elaborates its code block `defines` first, then the paragraphs.
  let text := ":::exhibit\nOaks grow.\n\n```defines\noak\n```\n\nLeaves fall in October.\n:::\n"
  let some directive := (← outline text)[0]? | failHere "no directive"
  let some oaks := directive.children[0]? | failHere "no paragraph"
  let prev := #[blockTrace directive "10:00"] ++
    childTraces directive (directive.children.flatMap (·.flatten)) #[]
  let editPos := (text.find "October").offset + "October"
  let typed (s : String) := text.replace "October" s!"October{s}"
  result "a child before the edited child in the order of elaboration is required" do
    let violation ← checkUnwaited #[text, typed "x", typed "xy"] editPos prev directive #[oaks]
    assertTrue violation.isSome "a violation"
  result "a child after the edited child in the order of elaboration isn't required" do
    let inCode (s : String) := text.replace "oak\n" s!"oak{s}\n"
    let editPos := (text.find "oak\n").offset + "oak"
    assertBEq none (← checkUnwaited #[text, inCode "s", inCode "sy"] editPos prev directive #[oaks])
  result "a child whose place differs in an intermediate state isn't required" do
    -- The code block's name has the length of `defines`.
    let renamed := (typed "x").replace "```defines" "```defined"
    assertBEq none (← checkUnwaited #[text, renamed, typed "xy"] editPos prev directive #[oaks])

/--
Tests that the reuse oracle doesn't require the children of a directive whose priority function
throws on a child in an intermediate state of an edit sequence that the fuzzer didn't wait between.
-/
@[test]
def reuseOracleUnwaitedPriorityThrows : Test := do
  let text := ":::exhibit\nOaks grow.\n\nMoss spreads.\n\nLeaves fall in October.\n:::\n"
  let some directive := (← outline text)[0]? | failHere "no directive"
  let typed (s : String) := text.replace "October" s!"October{s}"
  let states ← #[text, typed "x", typed "y"].mapM (parseTopLevelBlocks · 0)
  result "a priority function that doesn't throw" do
    assertBEq directive.children (orderAcross (fun _ _ => some 0) states directive)
  result "a priority function that throws on a child of the intermediate state" do
    let throwsOnX (_ child : Syntax) := if (child.reprint.getD "").contains "Octoberx" then none
      else some 0
    assertBEq #[] (orderAcross throwsOnX states directive)

/-- A directive with extraction whose pieces are a code block and a role, before a paragraph. -/
def harvestText : String :=
  ":::harvest\nOaks {crop}`apple` grow.\n\n```sowing\nbirch\n```\n\nLeaves fall in October.\n:::\n"

/--
The messages of `Elab.Verso.extraction` for the pieces and steps of {name}`harvestText`, in the
order of elaboration: the code block, the first step, the role and the second step. A step's
record has the directive's range. Those whose places are in {name}`again` are elaborated at 10:01,
and the others at 10:00.
-/
def harvestRecords (again : List Nat) : Array TextDiagnostic :=
  let text := harvestText
  let rangeOf (part : String) : Nat × Nat :=
    let start := (text.find part).offset.byteIdx
    (start, start + part.utf8ByteSize)
  let pieces : Array (Option Nat × Lean.SyntaxNodeKind × Nat × Nat) := #[
    (none, ``Lean.Doc.Parser.Block.codeblock, rangeOf "```sowing\nbirch\n```"),
    (some 0, ``Lean.Doc.Parser.Block.directive, rangeOf (text.dropEnd 1).copy),
    (none, ``Lean.Doc.Parser.Inline.role, rangeOf "{crop}`apple`"),
    (some 1, ``Lean.Doc.Parser.Block.directive, rangeOf (text.dropEnd 1).copy)]
  pieces.mapIdx fun place (step?, kind, start, stop) =>
    let record : Verso.Doc.Elab.ExtractionRecord := {
      elaborated := if again.contains place then "10:01" else "10:00", place, step?, kind, start,
      stop }
    { pos := ⟨0, 0⟩, severity := "info",
      text := Verso.Doc.Elab.extractionTracePrefix ++ (toJson record).pretty }

/--
Tests that the reuse oracle requires the pieces of extracted syntax and the steps of a directive
with extraction along their order of elaboration up to the first piece or step that doesn't end
before the edit. A step's record has the directive's range, so an edit inside the directive stops
the required ones at the first step. The body's children are required only when every piece and
step was reused.
-/
@[test]
def reuseOracleExtraction : Test := do
  let text := harvestText
  let some directive := (← outline text)[0]? | failHere "no directive"
  let some oaks := directive.children[0]? | failHere "no paragraph"
  let prev := #[blockTrace directive "10:00"] ++
    childTraces directive (directive.children.flatMap (·.flatten)) #[] ++ harvestRecords []
  let after (records : List Nat) (children : Array BlockOutline) :=
    #[blockTrace directive "10:01"] ++
      childTraces directive (directive.children.flatMap (·.flatten)) children ++
      harvestRecords records
  let check (editPos : String.Pos.Raw) (records : List Nat) (children : Array BlockOutline) :=
    reuseViolation? minimalProfile text (blockOutlines prev) editPos true prev (after records children)
  let inBody := (text.find "October").offset
  let inCode := (text.find "birch").offset
  result "every piece and step and the body's children reused" do
    assertBEq none (check inBody [] #[])
  result "a piece before the edit elaborated again" do
    assertTrue (check inBody [0, 1, 2, 3] #[]).isSome "a violation"
  result "a step after the pieces elaborated again" do
    assertBEq none (check inBody [3] #[])
  result "a child of the body elaborated again after every piece and step was reused" do
    assertTrue (check inBody [] #[oaks]).isSome "a violation"
  result "an edit in the first piece" do
    assertBEq none (check inCode [0, 1, 2, 3] #[oaks])

/--
Tests that the reuse oracle requires the pieces and steps of a directive with extraction along their
order of elaboration up to the first one that contains a same-length edit, also when the earlier
ones come after the edit in source order. A step's record contains every edit inside the directive.
Each case gives the number of required pieces and steps, and a piece or step at a place among them
that is elaborated again is a violation.
-/
@[test]
def reuseOracleExtractionAfterChange : Test := do
  let text := harvestText
  let some directive := (← outline text)[0]? | failHere "no directive"
  let children := directive.children.flatMap (·.flatten)
  let prev := #[blockTrace directive "10:00"] ++ childTraces directive children #[] ++
    harvestRecords []
  let after (again : Nat) :=
    #[blockTrace directive "10:01"] ++ childTraces directive children #[] ++ harvestRecords [again]
  let cases := [("Oaks", "Elms", 1), ("apple", "pears", 1), ("October", "January", 1),
    ("birch", "beech", 0)]
  for (old, new, required) in cases do
    result s!"{old} to {new}" do
      let editPos := (text.find old).offset
      let changeEnd? := some (changeEnd text (text.replace old new))
      let violating := (List.range 4).filter fun again =>
        (reuseViolation? minimalProfile text (blockOutlines prev) editPos true prev (after again)
          (changeEnd? := changeEnd?)).isSome
      assertBEq (List.range required) violating

/--
Tests that the reuse oracle doesn't require a step that is first in the order of elaboration after
an edit at the end of the directive's opening line, which the step's record contains.
-/
@[test]
def reuseOracleExtractionStepAtOpeningLine : Test := do
  let text := harvestText
  let some directive := (← outline text)[0]? | failHere "no directive"
  let rangeOf (part : String) : Nat × Nat :=
    let start := (text.find part).offset.byteIdx
    (start, start + part.utf8ByteSize)
  let records (elaborated : String) : Array TextDiagnostic :=
    let items : Array (Option Nat × Lean.SyntaxNodeKind × Nat × Nat) := #[
      (some 0, ``Lean.Doc.Parser.Block.directive, rangeOf (text.dropEnd 1).copy),
      (none, ``Lean.Doc.Parser.Block.codeblock, rangeOf "```sowing\nbirch\n```")]
    items.mapIdx fun place (step?, kind, start, stop) =>
      let record : Verso.Doc.Elab.ExtractionRecord :=
        { elaborated, place, step?, kind, start, stop }
      { pos := ⟨0, 0⟩, severity := "info",
        text := Verso.Doc.Elab.extractionTracePrefix ++ (toJson record).pretty }
  let children := directive.children.flatMap (·.flatten)
  let prev := #[blockTrace directive "10:00"] ++ childTraces directive children #[] ++
    records "10:00"
  let after := #[blockTrace directive "10:01"] ++ childTraces directive children children ++
    records "10:01"
  let endOfOpeningLine := (rangeOf ":::harvest").2
  result "the step elaborated again after an edit at the end of the opening line" do
    assertBEq none
      (reuseViolation? minimalProfile text (blockOutlines prev) ⟨endOfOpeningLine⟩ true prev after)

/--
Tests that after an edit sequence that the fuzzer didn't wait between, the reuse oracle requires the
pieces and steps of a directive with extraction that keep their syntax and places in every state of
the sequence. It requires the body's children when it requires every piece and step. A piece or step
that loses its place in an intermediate state isn't required.
-/
@[test]
def reuseOracleExtractionUnwaited : Test := do
  let text := harvestText
  let some directive := (← outline text)[0]? | failHere "no directive"
  let children := directive.children.flatMap (·.flatten)
  let prev := #[blockTrace directive "10:00"] ++ childTraces directive children #[] ++
    harvestRecords []
  let editPos := (text.find "October").offset
  -- The pieces and steps at the places `again` are elaborated again, and the body's children too
  -- when `bodyAgain` is true.
  let check (words : Array String) (again : List Nat) (bodyAgain : Bool) := do
    let texts := #[text] ++ words.map (text.replace "October" ·)
    let states ← texts.mapM (parseTopLevelBlocks · 0)
    let changeEnd? := texts.extract 1 |>.map (changeEnd text ·) |>.max?
    let last := texts.back!
    let some edited := (← outline last)[0]? | failHere "no directive"
    let editedChildren := edited.children.flatMap (·.flatten)
    let after := #[blockTrace edited "10:01"] ++
      childTraces edited children (if bodyAgain then editedChildren else #[]) ++
      harvestRecords again
    return reuseViolation? minimalProfile last (blockOutlines prev) editPos false prev after
      (states := states) (changeEnd? := changeEnd?)
  let words := #["", "Jan", "January"]
  result "every piece, step and child of the body that can be reused is reused" do
    assertBEq none (← check words [] false)
  result "every piece, step and child of the body elaborated again" do
    let some violation ← check words [0, 1, 2, 3] true | failHere "no violation"
    assertTrue (violation.contains "pieces of extracted syntax") violation
  result "the children of the body elaborated again" do
    assertTrue (← check words [] true).isSome "a violation"
  let withCrop := #["{crop}`x`", "January"]
  result "a step after a piece of an intermediate state elaborated again" do
    assertBEq none (← check withCrop [3] true)
  result "the first piece elaborated again" do
    assertTrue (← check withCrop [0] true).isSome "a violation"

/--
The starts of the children that the reuse oracle requires after an edit at {lit}`October` in a
document of the genre profile {name}`profile`.
-/
def requiredInDirective (text : String) (profile := minimalProfile) :
    TestM (Array String.Pos.Raw) := do
  let some directive ← recoveredOutline text | failHere "no directive"
  let editPos := (text.find "October").offset
  return (requiredReusedChildren profile #[directive] #[directive] editPos).map (·.startPos)

/-- A directive with the opening line {name}`opener` and two paragraphs. -/
def twoParagraphsIn (opener : String) : String :=
  s!"{opener}\nOaks grow.\n\nLeaves fall in October.\n:::\n"

/-- Tests which children of partial directives the reuse oracle requires. -/
@[test]
def requiredChildrenPartialDirective : Test := do
  let oaks (text : String) := #[(text.find "Oaks").offset]
  result "closing delimiter missing" do
    let text := ":::note\nOaks grow.\n\nLeaves fall in October.\n"
    assertBEq (oaks text) (← requiredInDirective text)
  -- The `{` after the name is an error on the opening line, which loses the name.
  result "name missing" do
    let text := twoParagraphsIn ":::note {oak"
    assertBEq (oaks text) (← requiredInDirective text)
  result "note with a named argument without a value" do
    let text := twoParagraphsIn ":::note (tree := "
    assertBEq (oaks text) (← requiredInDirective text)
  result "aside with a title and a flag without a name" do
    let text := twoParagraphsIn ":::aside \"Ferns\" +"
    assertBEq (oaks text) (← requiredInDirective text)
  result "aside with a named argument without a value instead of a title" do
    assertBEq #[] (← requiredInDirective (twoParagraphsIn ":::aside (title := "))

/--
Tests that the reuse oracle requires children only of directives of the document's genre profile
that accept their arguments.
-/
@[test]
def requiredChildrenDirectiveArguments : Test := do
  result "aside with a title" do
    let text := twoParagraphsIn ":::aside \"Ferns\""
    assertBEq #[(text.find "Oaks").offset] (← requiredInDirective text)
  result "note with a title" do
    assertBEq #[] (← requiredInDirective (twoParagraphsIn ":::note \"Ferns\""))
  result "aside without a title" do
    assertBEq #[] (← requiredInDirective (twoParagraphsIn ":::aside"))
  result "a name that isn't a directive of a genre profile" do
    assertBEq #[] (← requiredInDirective (twoParagraphsIn ":::grove"))
  result "a directive of the manual genre profile in a document of that profile" do
    let text := twoParagraphsIn ":::paragraph"
    assertBEq #[(text.find "Oaks").offset] (← requiredInDirective text manualProfile)
  result "a directive of the manual genre profile in a document of the minimal profile" do
    assertBEq #[] (← requiredInDirective (twoParagraphsIn ":::paragraph"))

/--
A message of `Elab.Verso.blocks` for a child at the place {name}`place` in the order of elaboration,
elaborated at {name}`time`.
-/
def placedChildTrace (child : BlockOutline) (place : Nat) (time : String) : TextDiagnostic :=
  { pos := ⟨0, 0⟩, severity := "info", text := Verso.Doc.Concrete.ReuseMeasure.tracePrefix ++
    (toJson ({ elaborated := time, nested := true, place? := some place, blocks := #[child] } :
      Verso.Doc.Concrete.BlockElabOutline)).pretty }

/--
Tests that the reuse oracle requires the children of a directive along the order of elaboration
given by their trace records, up to the first child whose place changes. The directive's code block
is elaborated before its paragraphs.
-/
@[test]
def requiredChildrenOrder : Test := do
  let text := ":::exhibit\nOaks grow.\n\n```defines\nelm\n```\n\nLeaves fall in October.\n:::\n"
  let blocks ← outline text
  let some directive := blocks[0]? | failHere "no directive"
  let #[para, code, last] := directive.children | failHere "the directive hasn't three children"
  let prev := #[blockTrace directive "10:00", placedChildTrace code 0 "10:00",
    placedChildTrace para 1 "10:00", placedChildTrace last 2 "10:00"]
  -- The children of the edited directive, and the check of the reuse oracle after the edit.
  let edited (newText : String) : TestM (Array BlockOutline × (Array TextDiagnostic → Bool)) := do
    let some newDirective := (← outline newText)[0]? | failHere "no directive after the edit"
    let violation (after : Array TextDiagnostic) := (reuseViolation? minimalProfile newText blocks
      (text.firstDiffPos newText) true prev (#[blockTrace newDirective "10:01"] ++ after)).isSome
    return (newDirective.children, violation)
  result "a child before the edit that is elaborated after the edited child isn't required" do
    let (children, violation) ← edited (text.replace "elm" "ash")
    let some newCode := children[1]? | failHere "no code block after the edit"
    assertBEq false (violation #[placedChildTrace newCode 0 "10:01",
      placedChildTrace para 1 "10:01", placedChildTrace last 2 "10:01"])
  result "a child before the edit that keeps its place is required" do
    let (children, violation) ← edited (text.replace "October" "the fall")
    let some newLast := children[2]? | failHere "no last paragraph after the edit"
    assertBEq true (violation #[placedChildTrace code 0 "10:00",
      placedChildTrace para 1 "10:01", placedChildTrace newLast 2 "10:01"])
  result "a child before the edit whose place changes isn't required" do
    let (children, violation) ← edited (text.replace "Leaves fall in October." "```defines\nyew\n```")
    let some newCode := children[2]? | failHere "no second code block after the edit"
    assertBEq false (violation #[placedChildTrace code 0 "10:00",
      placedChildTrace newCode 1 "10:01", placedChildTrace para 2 "10:01"])

/--
Tests that the reuse oracle doesn't require the children of a directive that contains the edit when
the edit adds a sibling of the directive that is elaborated before it. The directive's range changes
with the edit, and its place in the order of elaboration changes from 0 to 1.
-/
@[test]
def requiredChildrenNewEarlierSibling : Test := do
  let text := ":::::exhibit\n:::note\nOaks grow.\n\nLeaves fall in October.\n:::\n:::::\n"
  let newText := text.replace "October.\n:::\n" "May.\n:::\n\n```defines\nelm\n```\n"
  let some outer := (← outline text)[0]? | failHere "no directive"
  let some newOuter := (← outline newText)[0]? | failHere "no directive after the edit"
  let #[note] := outer.children | failHere "the directive hasn't one child"
  let #[newNote, newCode] := newOuter.children | failHere "the edited directive hasn't two children"
  let #[oaks, leaves] := note.children | failHere "the inner directive hasn't two children"
  let some newLeaves := newNote.children[1]? | failHere "no second paragraph after the edit"
  let prev := #[blockTrace outer "10:00", placedChildTrace note 0 "10:00",
    placedChildTrace oaks 0 "10:00", placedChildTrace leaves 1 "10:00"]
  let after := #[blockTrace newOuter "10:01", placedChildTrace newCode 0 "10:01",
    placedChildTrace newNote 1 "10:01", placedChildTrace oaks 0 "10:01",
    placedChildTrace newLeaves 1 "10:01"]
  assertBEq none
    (reuseViolation? minimalProfile newText #[outer] (text.firstDiffPos newText) true prev after)

/--
Whether the reuse oracle finds a violation when every child of the directive in {name}`text` is
elaborated again after an edit sequence that replaces {name}`old` by each of {name}`replacements` in
turn. The children are elaborated in the order of their indices {name}`order`, before the edit and
after it. With {name}`oneLspEdit`, the sequence is one LSP edit to the last replacement. Otherwise it
has one LSP edit for each replacement, and the fuzzer doesn't wait between them.
-/
def violationWhenChildrenRunAgain (text : String) (order : Array Nat) (oneLspEdit : Bool)
    (old : String := "stones") (replacements : Array String := #["rockes", "rocksy"]) :
    TestM Bool := do
  let texts := #[text] ++ replacements.map (text.replace old ·)
  let newText := texts.back!
  let blocks ← outline text
  let some directive := blocks[0]? | failHere "no directive"
  let some newDirective := (← outline newText)[0]? | failHere "no directive after the edit"
  let traces (d : BlockOutline) (time : String) := #[blockTrace d time] ++
    order.zipIdx.filterMap fun (i, place) => d.children[i]?.map (placedChildTrace · place time)
  let states ← if oneLspEdit then pure #[] else texts.mapM (parseTopLevelBlocks · 0)
  let violation? := reuseViolation? minimalProfile newText blocks (text.firstDiffPos newText)
    oneLspEdit (traces directive "10:00") (traces newDirective "10:01") (states := states)
    (changeEnd? := some (changeEnd text newText))
  return violation?.isSome

/--
Tests that the reuse oracle requires the children of a directive that are elaborated before the
edited child, also when they start after the change, after one LSP edit and after a sequence of two
that the fuzzer didn't wait between. The directive's code block is elaborated first. Nothing in a
directive is required after an edit to its opening line.
-/
@[test]
def requiredChildrenAfterChange : Test := do
  for oneLspEdit in [true, false] do
    result s!"a child that starts after the change is required, one LSP edit: {oneLspEdit}" do
      let text := ":::exhibit\nOaks grow.\n\nMoss covers stones.\n\n```defines\nelm\n```\n:::\n"
      assertTrue (← violationWhenChildrenRunAgain text #[2, 0, 1] oneLspEdit) "a violation"
    result s!"a child that ends before the change is required, one LSP edit: {oneLspEdit}" do
      let text := ":::exhibit\n```defines\nelm\n```\n\nOaks grow.\n\nMoss covers stones.\n:::\n"
      assertTrue (← violationWhenChildrenRunAgain text #[0, 1, 2] oneLspEdit) "a violation"
    result s!"an edit to the opening line requires no child, one LSP edit: {oneLspEdit}" do
      let text := ":::aside \"Oaks\"\nMoss covers stones.\n\nLeaves fall.\n:::\n"
      assertBEq false (← violationWhenChildrenRunAgain text #[0, 1] oneLspEdit (old := "Oaks")
        (replacements := #["Eaks", "Elms"]))

/-! ## Lean Code -/

/--
A message of `Elab.Verso.leanCode` with the command records {name}`commands`, elaborated at
{name}`time`.
-/
def leanCodeTrace (commands : Array CommandRecord) (time : String) : TextDiagnostic :=
  { pos := ⟨0, 0⟩, severity := "info", text := leanCodeTracePrefix ++
    (toJson ({ elaborated := time, commands } : LeanCodeRecord)).pretty }

/-- A command record from {name}`start` to {name}`stop`. -/
def command (start stop : String.Pos.Raw) (reused : Bool) (tactics : Array TacticRecord := #[]) :
    CommandRecord :=
  { start := start.byteIdx, stop := stop.byteIdx, reused, tactics }

/-- The record of the tactic of kind {name}`kind` that is the first occurrence of {name}`tactic`. -/
def tacticIn (text tactic : String) (kind : SyntaxNodeKind) (reused : Bool) : TacticRecord :=
  let start := (text.find tactic).offset
  { kind, start := start.byteIdx, stop := (start + tactic).byteIdx, reused }

/-- A top-level {lit}`lean` block of three definitions. -/
def threeDefinitions : String := "```lean\ndef oak := 1\n\ndef elm := 2\n\ndef ash := 3\n```\n"

/--
The command records of {name}`threeDefinitions`, with the terminal command at the end of the code,
each with its flag in {name}`reused`.
-/
def threeDefinitionRecords (reused : Bool × Bool × Bool × Bool) : Array CommandRecord :=
  let text := threeDefinitions
  let at_ (s : String) := (text.find s).offset
  let codeEnd := at_ "3\n" + "3\n"
  let (a, b, c, d) := reused
  #[command ⟨8⟩ (at_ "def elm") a, command (at_ "def elm") (at_ "def ash") b,
    command (at_ "def ash") codeEnd c, command codeEnd codeEnd d]

/--
Tests that the reuse oracle requires the commands of a {lit}`lean` block that end before the edit,
trailing whitespace included. It requires them only when the code block is elaborated again and the
edit leaves its opening line unchanged. After a sequence of edits that the fuzzer waited between, it
also requires each intermediate state to have a record of the code block with the command's range.
-/
@[test]
def reuseOracleLeanCommands : Test := do
  let text := threeDefinitions
  let blocks ← outline text
  let some block := blocks[0]? | failHere "no code block"
  let prev := #[blockTrace block "10:00",
    leanCodeTrace (threeDefinitionRecords (false, false, false, false)) "10:00"]
  let check (editPos : String.Pos.Raw) (reused : Bool × Bool × Bool × Bool) :=
    reuseViolation? manualProfile text blocks editPos true prev
      #[blockTrace block "10:01", leanCodeTrace (threeDefinitionRecords reused) "10:01"]
  let inAsh := (text.find "3\n").offset
  result "reused commands before the edit aren't a violation" do
    assertBEq none (check inAsh (true, true, false, false))
  result "a command before the edit that is elaborated again is a violation" do
    assertTrue (check inAsh (false, true, false, false)).isSome "a violation"
    assertTrue (check inAsh (true, false, false, false)).isSome "a violation"
  result "a command whose trailing whitespace the edit changes isn't required" do
    let blankLine := (text.find "def ash").offset.unoffsetBy ⟨1⟩
    assertBEq none (check blankLine (true, false, false, false))
    assertTrue (check blankLine (false, false, false, false)).isSome "a violation"
  result "a code block that isn't elaborated again isn't a violation" do
    assertBEq none (reuseViolation? manualProfile text blocks inAsh true prev prev)
  result "an edit in the opening line requires no command" do
    assertBEq none (check ⟨3⟩ (false, false, false, false))
  result "a waited sequence requires commands when each intermediate state has a record" do
    let waited (intermediate : Array (Array TextDiagnostic)) :=
      reuseViolation? manualProfile text blocks inAsh false prev #[blockTrace block "10:01",
        leanCodeTrace (threeDefinitionRecords (false, true, false, false)) "10:01"]
        (waited := true) (intermediate := intermediate)
    assertTrue (waited #[prev]).isSome "a violation"
    assertBEq none (waited #[#[blockTrace block "10:00"]])
  result "a waited sequence requires a command only when each intermediate state has its range" do
    let waited (intermediate : Array CommandRecord) :=
      reuseViolation? manualProfile text blocks inAsh false prev #[blockTrace block "10:01",
        leanCodeTrace (threeDefinitionRecords (true, false, false, false)) "10:01"]
        (waited := true)
        (intermediate := #[#[blockTrace block "10:00", leanCodeTrace intermediate "10:00"]])
    let elmGrown := (threeDefinitionRecords (false, false, false, false)).modify 1 fun c =>
      { c with stop := c.stop + 1 }
    assertTrue (waited (threeDefinitionRecords (false, false, false, false))).isSome "a violation"
    assertBEq none (waited elmGrown)

/-- A {lit}`lean` block of a definition and a theorem with bullets and a {lit}`have`. -/
def bulletProof : String :=
  "```lean\ndef oak := 1\n\ntheorem elm : True ∧ True := by\n  constructor\n  \
    · have h : True := by\n      skip\n      exact True.intro\n    exact h\n  · trivial\n```\n"

/--
The command records of {name}`bulletProof`, with the theorem's tactics. The flags of the tactics are
in {name}`reused`, which marks the tactics after its end as not reused. The kind of the
{lit}`have` is {name}`haveKind`.
-/
def bulletProofRecords (reused : Array Bool)
    (haveKind : SyntaxNodeKind := ``Lean.Parser.Tactic.tacticHave__) : Array CommandRecord :=
  let text := bulletProof
  let at_ (s : String) := (text.find s).offset
  let tactics := #[("constructor", ``Lean.Parser.Tactic.constructor),
    ("· have h : True := by\n      skip\n      exact True.intro\n    exact h", `Lean.cdot),
    ("have h : True := by\n      skip\n      exact True.intro", haveKind),
    ("skip", ``Lean.Parser.Tactic.skip), ("exact True.intro", ``Lean.Parser.Tactic.exact),
    ("exact h", ``Lean.Parser.Tactic.exact), ("· trivial", `Lean.cdot),
    ("trivial", ``Lean.Parser.Tactic.tacticTrivial)]
  let records := tactics.zipIdx.map fun ((t, kind), i) => tacticIn text t kind (reused[i]?.any id)
  let codeEnd := at_ "trivial\n" + "trivial\n"
  #[command ⟨8⟩ (at_ "theorem") true, command (at_ "theorem") codeEnd false records,
    command codeEnd codeEnd false]

/--
Tests that the reuse oracle requires the tactics before the edit in the first command that Lean
elaborates again. Inside a tactic that contains the edit, it requires them only when that tactic is
a bullet or a {lit}`have`. Of these tactics, it requires only those that end before every error in
the command, and none after a sequence of edits that the fuzzer didn't wait between. After a sequence
that the fuzzer waited between, it requires only those that each intermediate state has with their
range.
-/
@[test]
def reuseOracleLeanTactics : Test := do
  let text := bulletProof
  let blocks ← outline text
  let some block := blocks[0]? | failHere "no code block"
  let prev := #[blockTrace block "10:00",
    leanCodeTrace (bulletProofRecords #[] |>.map ({ · with reused := false })) "10:00"]
  let editPos := (text.find "True.intro").offset
  let check (reused : Array Bool) (haveKind := ``Lean.Parser.Tactic.tacticHave__)
      (extra : Array TextDiagnostic := #[]) (oneEdit := true) :=
    reuseViolation? manualProfile text blocks editPos oneEdit prev (#[blockTrace block "10:01",
      leanCodeTrace (bulletProofRecords reused haveKind) "10:01"] ++ extra)
      (changeEnd? := some editPos)
  -- The tactics before the edit are `constructor` and `skip`.
  let reusedBefore := #[true, false, false, true]
  result "reused tactics before the edit aren't a violation" do
    assertBEq none (check reusedBefore)
  result "a tactic before the edit that is run again is a violation" do
    assertTrue (check #[false, false, false, true]).isSome "a violation"
    assertTrue (check #[true, false, false, false]).isSome "a violation"
  result "a tactic in another tactic that contains the edit isn't required" do
    assertBEq none
      (check #[true, false, false, false] (haveKind := ``Lean.Parser.Tactic.tacticRepeat_))
  result "tactics from an error on aren't required" do
    let pos := (FileMap.ofString text).utf8PosToLspPos (text.find "skip").offset
    let error := { pos, severity := "error", text := "failed" }
    assertBEq none (check #[true, false, false, false] (extra := #[error]))
    assertTrue (check #[false, false, false, false] (extra := #[error])).isSome "a violation"
  result "a tactic that ends where a parse error starts isn't required" do
    let skipEnd := (text.find "skip").offset + "skip"
    let pos := (FileMap.ofString text).utf8PosToLspPos skipEnd
    let error := { pos, severity := "error", text := "unexpected token" }
    assertBEq none (check #[true, false, false, false] (extra := #[error]))
    assertTrue (check #[false, false, false, false] (extra := #[error])).isSome "a violation"
  result "no tactic is required after a sequence that the fuzzer didn't wait between" do
    let states ← #[text, text].mapM (parseTopLevelBlocks · 0)
    assertBEq none (reuseViolation? manualProfile text blocks editPos false prev
      (#[blockTrace block "10:01", leanCodeTrace (bulletProofRecords #[false]) "10:01"])
      (states := states))
  result "a waited sequence requires a tactic only when each intermediate state has its range" do
    let waited (intermediate : Array CommandRecord) :=
      reuseViolation? manualProfile text blocks editPos false prev
        #[blockTrace block "10:01", leanCodeTrace (bulletProofRecords #[false, false, false, true])
          "10:01"]
        (waited := true)
        (intermediate := #[#[blockTrace block "10:00", leanCodeTrace intermediate "10:00"]])
        (changeEnd? := some editPos)
    let constructorGrown := bulletProofRecords #[] |>.map fun c =>
      { c with tactics := c.tactics.modify 0 fun t => { t with stop := t.stop + 1 } }
    assertTrue (waited (bulletProofRecords #[])).isSome "a violation"
    assertBEq none (waited constructorGrown)

/-- A {lit}`lean` block of a theorem that ends in a {lit}`have`, followed by another theorem. -/
def haveBeforeTheorem : String :=
  "```lean\ntheorem oak (x : Nat) : 1 < x + 2 := by\n  have h : 1 < x + 2 := by\n    skip\n    \
    omega\ntheorem elm : True := by\n  trivial\n```\n"

/--
The command records of a variant {name}`text` of {name}`haveBeforeTheorem`, in which the
{lit}`have` is {name}`haveText` and the second command starts at {name}`secondStart`. The flag of
the tactic {lit}`skip` is {name}`skipReused`.
-/
def haveBeforeTheoremRecords (text haveText secondStart : String) (skipReused : Bool) :
    Array CommandRecord :=
  let at_ (s : String) := (text.find s).offset
  let codeEnd := at_ "trivial\n" + "trivial\n"
  let tactics := #[tacticIn text haveText ``Lean.Parser.Tactic.tacticHave__ false,
    tacticIn text "skip" ``Lean.Parser.Tactic.skip skipReused,
    tacticIn text "omega" `Lean.Parser.Tactic.omega false]
  #[command ⟨8⟩ (at_ secondStart) false tactics, command (at_ secondStart) codeEnd false,
    command codeEnd codeEnd false]

/--
Tests that the reuse oracle requires the tactics before the edit inside a {lit}`have` only when the
{lit}`have` contains the change before and after the edit, and its end moves by the edit's length.
-/
@[test]
def reuseOracleTacticsInChangedHave : Test := do
  let text := haveBeforeTheorem
  let blocks ← outline text
  let some block := blocks[0]? | failHere "no code block"
  let have_ := "have h : 1 < x + 2 := by\n    skip\n    omega"
  let check (after : String) (old new : Array CommandRecord)
      (editPos changeEnd : String.Pos.Raw) :=
    reuseViolation? manualProfile after blocks editPos true
      #[blockTrace block "10:00", leanCodeTrace old "10:00"]
      #[blockTrace block "10:01", leanCodeTrace new "10:01"] (changeEnd? := some changeEnd)
  result "a have that reached past the change before the edit requires nothing inside it" do
    -- `omega\n*_theorem` parses as a product, so the `have` of the old text ends after `_theorem`.
    let old := text.replace "theorem elm" "*_theorem elm"
    let editPos := (text.find "theorem elm").offset
    let oldRecords := haveBeforeTheoremRecords old (have_ ++ "\n*_theorem") "elm" false
    let newRecords := haveBeforeTheoremRecords text have_ "theorem elm" false
    assertBEq none (check text oldRecords newRecords editPos (editPos + "*_"))
  result "a have that contains the change before and after the edit requires the tactics" do
    let new := text.replace "omega\n" "omega; done\n"
    let editPos := (text.find "omega").offset + "omega"
    let oldRecords := haveBeforeTheoremRecords text have_ "theorem elm" false
    let newRecords (skipReused : Bool) :=
      haveBeforeTheoremRecords new (have_ ++ "; done") "theorem elm" skipReused
    assertTrue (check new oldRecords (newRecords false) editPos editPos).isSome "a violation"
    assertBEq none (check new oldRecords (newRecords true) editPos editPos)

/--
Tests that the reuse oracle requires the commands of a {lit}`lean` block in a list item only when
the children before the code block are required too.
-/
@[test]
def reuseOracleLeanCodeInItem : Test := do
  let text := "* Oaks grow.\n\n* Moss:\n\n  ```lean\n  def oak := 1\n\n  def elm := 2\n  ```\n"
  let blocks ← outline text
  let some list := blocks[0]? | failHere "no list"
  let at_ (s : String) := (text.find s).offset
  let codeEnd := at_ "2\n" + "2\n"
  let records (reused : Bool) := #[command (at_ "def oak") (at_ "def elm") reused,
    command (at_ "def elm") codeEnd false, command codeEnd codeEnd false]
  let children := list.children.flatMap (·.flatten)
  let prev := #[blockTrace list "10:00", leanCodeTrace (records false) "10:00"] ++
    childTraces list children #[]
  let editPos := at_ "2\n"
  let check (newList : BlockOutline) (reused : Bool) :=
    reuseViolation? manualProfile text blocks editPos true prev (#[blockTrace newList "10:01",
      leanCodeTrace (records reused) "10:01"] ++ childTraces list children #[])
  result "a reused command before the edit isn't a violation" do
    assertBEq none (check list true)
  result "a command before the edit that is elaborated again is a violation" do
    assertTrue (check list false).isSome "a violation"
  result "no command is required when the paragraph before the code block differs" do
    let some moss := list.children[1]?.bind (·.children[0]?) | failHere "no paragraph"
    let changed := { list with children := list.children.map fun item =>
      { item with children := item.children.map fun c =>
        if c == moss then { c with digest := "changed" } else c } }
    assertBEq none (check changed false)

/--
Tests that the reuse oracle requires the commands of a {lit}`lean` block after an edit sequence that
the fuzzer didn't wait between when every state keeps the code block's opening line and its closing
fence.
-/
@[test]
def reuseOracleLeanCodeUnwaited : Test := do
  let text := threeDefinitions
  let blocks ← outline text
  let some block := blocks[0]? | failHere "no code block"
  let prev := #[blockTrace block "10:00",
    leanCodeTrace (threeDefinitionRecords (false, false, false, false)) "10:00"]
  let editPos := (text.find "3\n").offset
  let typed (s : String) := text.replace "3\n" s!"3{s}\n"
  let check (texts : Array String) (reused : Bool × Bool × Bool × Bool) : IO (Option String) := do
    let states ← texts.mapM (parseTopLevelBlocks · 0)
    return reuseViolation? manualProfile text blocks editPos false prev
      #[blockTrace block "10:01", leanCodeTrace (threeDefinitionRecords reused) "10:01"]
      (states := states)
  result "reused commands before the edit aren't a violation" do
    assertBEq none (← check #[text, typed "4", text] (true, true, false, false))
  result "a command before the edit that is elaborated again is a violation" do
    assertTrue (← check #[text, typed "4", text] (false, true, false, false)).isSome "a violation"
  result "no command is required when an intermediate state has no closing fence" do
    let unclosed := text.replace "3\n```\n" "3\n``\n"
    assertBEq none (← check #[text, unclosed, text] (false, true, false, false))
  result "no command is required when the arguments differ in an intermediate state" do
    assertBEq none
      (← check #[text, text.replace "lean\n" "lean -show\n", text] (false, true, false, false))

/-! # The Semantic Oracle -/

/-- Three paragraphs about a forest, the text of the semantic oracle's tests. -/
def forestText : String :=
  "Trees grow slowly.\n\nMycelium links their roots.\n\nLeaves fall in autumn.\n"

/-- The LSP position after {name}`before`, a prefix of {name}`forestText`. -/
def forestPos (before : String) : Lsp.Position :=
  (FileMap.ofString forestText).utf8PosToLspPos before.rawEndPos

def myceliumStart : Lsp.Position := forestPos "Trees grow slowly.\n\n"

def myceliumEnd : Lsp.Position := forestPos "Trees grow slowly.\n\nMycelium"

def leavesStart : Lsp.Position := forestPos "Trees grow slowly.\n\nMycelium links their roots.\n\n"

def leavesEnd : Lsp.Position :=
  forestPos "Trees grow slowly.\n\nMycelium links their roots.\n\nLeaves"

def linksStart : Lsp.Position := forestPos "Trees grow slowly.\n\nMycelium "

def fallStart : Lsp.Position :=
  forestPos "Trees grow slowly.\n\nMycelium links their roots.\n\nLeaves "

def diagnosticAt (severity : String) (pos endPos : Lsp.Position) (text : String) : TextDiagnostic :=
  { pos, endPos, severity, text }

def errorAt (pos endPos : Lsp.Position) (text : String) : TextDiagnostic :=
  diagnosticAt "error" pos endPos text

/--
A response to {lit}`textDocument/semanticTokens/full` with tokens for the second words of the second
and third paragraphs. The second token's type is {name}`fallType`, and its modifiers are the bits of
{name}`fallModifiers`.
-/
def tokensJson (fallType : Nat) (fallModifiers : Nat := 0) : Json :=
  let data := #[linksStart.line, linksStart.character, "links".length, 0, 0,
    fallStart.line - linksStart.line, fallStart.character, "fall".length, fallType, fallModifiers]
  Json.mkObj [("data", toJson data)]

def hoverJson (contents : String) : Json :=
  Json.mkObj [("contents", Json.mkObj [("kind", "markdown"), ("value", contents)])]

/-- A proof state, a response to {lit}`$/lean/plainGoal`, with the goals {name}`goals`. -/
def proofStateJson (goals : Array String) : Json :=
  Json.mkObj [("goals", toJson goals), ("rendered", "")]

/-- A proof state with one goal, which has one hypothesis and a target. -/
def forestProofState (hyp := "h : Leaves") (target := "⊢ fall") : Json :=
  proofStateJson #[s!"{hyp}\n{target}"]

def symbolJson (name : String) (range : Lsp.Range) : Json :=
  Json.mkObj [("name", name), ("range", toJson range)]

/-- Document symbols with one symbol, whose range is the first word of the second paragraph. -/
def symbolsJson (name : String) : Json := .arr #[symbolJson name ⟨myceliumStart, myceliumEnd⟩]

/-- Folding ranges with one range, from the second paragraph to the line {name}`endLine`. -/
def foldingJson (endLine : Nat) : Json :=
  .arr #[Json.mkObj [("startLine", toJson myceliumStart.line), ("endLine", toJson endLine)]]

/-- A response to go to definition or highlighting with one range in the document. -/
def rangesJson (range : Lsp.Range) : Json :=
  .arr #[Json.mkObj [("uri", "file:///forest.lean"), ("range", toJson range)]]

/-- The responses at a use of a link at the second word of the second paragraph. -/
def atLinksUse : AtUse := {
  position := linksStart, definition := rangesJson ⟨leavesStart, leavesStart⟩
  highlight := rangesJson ⟨linksStart, linksStart⟩
}

/-- An observation of {name}`forestText`. -/
def forestObservation : Observation := {
  text := forestText
  diagnostics := #[errorAt myceliumStart myceliumEnd "unknown identifier 'Mycelium'",
    errorAt leavesStart leavesStart "unexpected token"]
  symbols := symbolsJson "Mycelium", folding := foldingJson leavesStart.line
  hovers := #[(myceliumStart, hoverJson "Mycelium links trees")], uses := #[atLinksUse]
  tokens := tokensJson 0, proofStates := #[(leavesStart, forestProofState)]
}

/-- {name}`forestObservation` with a change in the LSP feature {name}`feature` only. -/
def mutated (feature : LspFeature) : Observation :=
  let o := forestObservation
  match feature with
  | .diagnostics =>
    let d := errorAt myceliumStart myceliumEnd "unknown identifier 'mycelium'"
    { o with diagnostics := o.diagnostics.set! 0 d }
  | .published =>
    let d := errorAt myceliumStart myceliumEnd "unknown identifier 'Mycelium'"
    { o with rendered := #[{ diagnostic := d, published := #[d.text] }] }
  | .symbols => { o with symbols := symbolsJson "Leaves" }
  | .folding => { o with folding := foldingJson (leavesStart.line + 1) }
  | .hovers => { o with hovers := #[(myceliumStart, hoverJson "Mycelium links leaves")] }
  | .proofStates => { o with proofStates := #[(leavesStart, forestProofState (target := "⊢ grow"))] }
  | .definitions => { o with uses := #[{ atLinksUse with definition := .arr #[] }] }
  | .highlights =>
    { o with uses := #[{ atLinksUse with highlight := rangesJson ⟨linksStart, fallStart⟩ }] }
  | .tokens => { o with tokens := tokensJson 1 }

/-- A document with a paragraph and a {lit}`lean` block with a parse error after {lit}`True`. -/
def colonText : String :=
  "Trees grow.\n\n```lean\nexample : True :theorem t : True := trivial\n```\n"

/-- The position on the line of the code of {name}`colonText` at the character {name}`c`. -/
def codeAt (c : Nat) : Lsp.Position := ⟨3, c⟩

/--
An observation of {name}`colonText` with the error {name}`error`, a trace record of its {lit}`lean`
block, the message with the digest {name}`digest` of the document's value, and the editor showing
the error.
-/
def colonObservation (error : TextDiagnostic) (digest := "5da76c8950f9f3e1") : Observation :=
  let codeStart := "Trees grow.\n\n```lean\n".utf8ByteSize
  let codeStop := codeStart + "example : True :theorem t : True := trivial\n".utf8ByteSize
  let command : CommandRecord := { start := codeStart, stop := codeStop, reused := false }
  let record : TextDiagnostic := {
    pos := ⟨2, 0⟩, severity := "info", text := leanCodeTracePrefix ++
      (toJson ({ elaborated := "", commands := #[command] } : LeanCodeRecord)).pretty }
  let digest : TextDiagnostic :=
    { pos := ⟨4, 0⟩, severity := "info", text := s!"value digest of the document\n{digest}" }
  { text := colonText, diagnostics := #[record, error, digest], symbols := .null, folding := .null,
    hovers := #[], shown := #[error],
    rendered := #[{ diagnostic := error, published := #[error.text] }] }

/--
Tests that the semantic oracle compares a parse error that starts in the code of a {lit}`lean` block
by its start and severity only, and every other diagnostic in full, also the digest of the
document's value.
-/
@[test]
def leanParseErrorsComparedByStart : Test := do
  let stale := errorAt (codeAt 14) (codeAt 22) "unexpected token 'theorem'; expected ':=' or '|'"
  let fresh := errorAt (codeAt 14) (codeAt 16) "unexpected token ':'; expected ':=' or '|'"
  result "another message and end of a parse error in Lean code" do
    assertBEq 0 ((colonObservation stale).changes (colonObservation fresh)).size
  result "another document digest and another message of a parse error in Lean code" do
    assertBEq #[LspFeature.diagnostics]
      (((colonObservation stale).changes (colonObservation fresh "c43884b6dadfa350")).map
        (·.feature))
  result "another start of a parse error in Lean code" do
    let later := errorAt (codeAt 15) (codeAt 16) "unexpected token ':'; expected ':=' or '|'"
    assertBEq #[LspFeature.diagnostics, .diagnostics, .published, .published]
      (((colonObservation stale).changes (colonObservation later)).map (·.feature))
  result "another message of an elaboration error in Lean code" do
    let inc := errorAt (codeAt 10) (codeAt 14) "type mismatch"
    let cold := errorAt (codeAt 10) (codeAt 14) "unknown constant"
    assertBEq #[LspFeature.diagnostics, .published, .published]
      (((colonObservation inc).changes (colonObservation cold)).map (·.feature))
  result "another message of a parse error outside Lean code" do
    let inc := errorAt ⟨0, 6⟩ ⟨0, 10⟩ "unexpected token 'grow'; expected ':='"
    let cold := errorAt ⟨0, 6⟩ ⟨0, 10⟩ "unexpected token 'grew'; expected ':='"
    assertBEq #[LspFeature.diagnostics, .published, .published]
      (((colonObservation inc).changes (colonObservation cold)).map (·.feature))

/-- The LSP features in the order in which the semantic oracle compares them. -/
def allFeatures : Array LspFeature :=
  #[.diagnostics, .published, .symbols, .folding, .hovers, .proofStates, .definitions,
    .highlights, .tokens]

/--
Tests that the semantic oracle finds a change of each LSP feature, and nothing else, with its range
in the document. Further cases check the differing spans, JSON paths, decoded tokens and the pairing
of diagnostics.
-/
@[test]
def semanticOracle : Test := do
  let o := forestObservation
  let point (p : Lsp.Position) : Lsp.Range := ⟨p, p⟩
  let fallEnd := { fallStart with character := fallStart.character + "fall".length }
  let ranges : Array Lsp.Range := #[⟨myceliumStart, myceliumEnd⟩, ⟨myceliumStart, myceliumEnd⟩,
    point myceliumStart, point ⟨leavesStart.line, 0⟩, point myceliumStart, point leavesStart,
    point linksStart, point linksStart, ⟨fallStart, fallEnd⟩]
  for feature in allFeatures, range in ranges do
    result feature.describe do
      let changes := o.changes (mutated feature)
      assertBEq #[feature] (changes.map (·.feature))
      assertBEq #[some range] (changes.map (·.location?.map (·.1)))
  result "the differing span of a diagnostic's message" do
    let start := "unknown identifier '".utf8ByteSize
    match o.changes (mutated .diagnostics) with
    | #[.diagnostic _ _ s] =>
      assertBEq { start, incStop := start + 'M'.utf8Size, coldStop := start + 'm'.utf8Size } s
    | _ => failHere "one pair of diagnostics"
  result "the path to a differing symbol's name" do
    match o.changes (mutated .symbols) with
    | #[.symbols d] => assertBEq #[.index 0, .key "name"] d.path
    | _ => failHere "one change in the document symbols"
  result "the differing span of a hover's contents" do
    let start := "Mycelium links ".utf8ByteSize
    match o.changes (mutated .hovers) with
    | #[.hover _ _ s] =>
      let incStop := start + "tre".utf8ByteSize
      assertBEq { start, incStop, coldStop := start + "leav".utf8ByteSize } s
    | _ => failHere "one change in the hovers"
  result "the differing span of a goal's hypothesis" do
    let start := "h : ".utf8ByteSize
    match o.changes { o with proofStates := #[(leavesStart, forestProofState (hyp := "h : Bark"))] } with
    | #[.proofState _ _ s] =>
      let incStop := start + "Leaves".utf8ByteSize
      assertBEq { start, incStop, coldStop := start + "Bark".utf8ByteSize } s
    | _ => failHere "one change in the proof states"
  result "the differing span of a goal's target" do
    let start := "h : Leaves\n⊢ ".utf8ByteSize
    match o.changes (mutated .proofStates) with
    | #[.proofState _ _ s] =>
      let incStop := start + "fall".utf8ByteSize
      assertBEq { start, incStop, coldStop := start + "grow".utf8ByteSize } s
    | _ => failHere "one change in the proof states"
  result "a proof state only in the re-elaborating server" do
    match o.changes { o with proofStates := #[(leavesStart, .null)] } with
    | #[.proofState _ d _] => assertTrue (d.coldResponse == .null) d.coldResponse.compress
    | _ => failHere "one change in the proof states"
  result "a differing token's type and modifiers" do
    match o.changes { o with tokens := tokensJson 1 5 } with
    | #[.tokens _ index (some inc) (some cold)] =>
      assertBEq (1, "keyword", #[]) (index, inc.tokenType, inc.modifiers)
      assertBEq ("variable", #["declaration", "readonly"]) (cold.tokenType, cold.modifiers)
    | _ => failHere "one change in the semantic tokens"
  result "a token only in the cold server" do
    let inStart := forestPos "Trees grow slowly.\n\nMycelium links their roots.\n\nLeaves fall "
    let inEnd := { inStart with character := inStart.character + "in".length }
    let extra := #[0, inStart.character - fallStart.character, "in".length, 0, 0]
    let data := ((tokensJson 0).getObjValAs? (Array Nat) "data").toOption.getD #[]
    let tokens := Json.mkObj [("data", toJson (data ++ extra))]
    assertBEq #[some (⟨inStart, inEnd⟩, ServerRole.cold)]
      ((o.changes { o with tokens }).map (·.location?))
  let d := o.diagnostics[0]!
  result "a repeated character" do
    let start := "unknown identifier 'My".utf8ByteSize
    let repeated := { d with text := "unknown identifier 'Myycelium'" }
    match o.changes { o with diagnostics := o.diagnostics.set! 0 repeated } with
    | #[.diagnostic _ _ s] =>
      assertBEq { start, incStop := start, coldStop := start + 'y'.utf8Size } s
    | _ => failHere "one pair of diagnostics"
  result "a pairing prefers the same severity" do
    let warning := diagnosticAt "warning" myceliumStart myceliumEnd "unknown leaf"
    let error := { d with text := "unknown tree" }
    match o.changes { o with diagnostics := #[warning, error, o.diagnostics[1]!] } with
    | #[.diagnostic _ c _, .onlyDiagnostic .cold w] =>
      assertBEq ("error", "warning") (c.severity, w.severity)
    | _ => failHere "a pair and a diagnostic only in the cold server"
  result "a diagnostic that is silent in one server" do
    let silent := { d with silent := true }
    match o.changes { o with diagnostics := o.diagnostics.set! 0 silent } with
    | #[.diagnostic inc cold s] =>
      assertBEq (false, true) (inc.silent, cold.silent)
      let n := d.text.utf8ByteSize
      assertBEq { start := n, incStop := n, coldStop := n } s
    | _ => failHere "one pair of diagnostics"
  result "a symbol's range ends elsewhere" do
    let symbols := .arr #[symbolJson "Mycelium" ⟨myceliumStart, leavesStart⟩]
    let changes := o.changes { o with symbols }
    assertBEq #[some (point myceliumEnd, ServerRole.reElaborating)] (changes.map (·.location?))
  result "a symbol only in one server" do
    let symbols := .arr #[symbolJson "Mycelium" ⟨myceliumStart, myceliumEnd⟩,
      symbolJson "Leaves" ⟨leavesStart, leavesEnd⟩]
    match o.changes { o with symbols } with
    | #[c@(.symbols diff)] =>
      assertBEq #[.index 1] diff.path
      assertBEq (some (point leavesStart, ServerRole.cold)) c.location?
    | _ => failHere "one change in the document symbols"
  -- Document symbols with one symbol for the second and third paragraphs, with `children`.
  let parent (children : Array Json) : Json := .arr #[Json.mkObj [("name", "Forest"),
    ("range", toJson (⟨myceliumStart, leavesEnd⟩ : Lsp.Range)), ("children", .arr children)]]
  let mycelium := symbolJson "Mycelium" ⟨myceliumStart, myceliumEnd⟩
  result "a child symbol only in one server" do
    let leaves := symbolJson "Leaves" ⟨leavesStart, leavesEnd⟩
    match (JsonDifference.of? (parent #[mycelium]) (parent #[mycelium, leaves])).map Change.symbols
      with
    | some c@(.symbols diff) =>
      assertBEq #[.index 0, .key "children", .index 1] diff.path
      assertBEq (some (point leavesStart, ServerRole.cold)) c.location?
    | _ => failHere "one change in the document symbols"
  result "a child symbol's name in both servers" do
    let leaves (name : String) := symbolJson name ⟨leavesStart, leavesEnd⟩
    let change := JsonDifference.of? (parent #[mycelium, leaves "Leaves"])
      (parent #[mycelium, leaves "Lichen"])
    assertBEq (some (some (point leavesStart, ServerRole.reElaborating)))
      (change.map (Change.symbols · |>.location?))

/-- A publication of diagnostics for version {name}`version` of the forest's document. -/
def publication (version : Nat) (incremental : Bool) (diagnostics : Array Lsp.Diagnostic) :
    PublishDiagnosticsParams :=
  { uri := "file:///forest.lean", version? := some version, isIncremental? := some incremental,
    diagnostics }

/-- An error as the server publishes it. -/
def publishedError (pos endPos : Lsp.Position) (message : String) : Lsp.Diagnostic :=
  { range := ⟨pos, endPos⟩, severity? := some .error, message }

/-- A published error as an editor shows it. -/
def shownText (d : Lsp.Diagnostic) : TextDiagnostic :=
  { errorAt d.range.start d.range.end d.message with silent := d.isSilent? == some true }

/-- An interactive diagnostic without goals, whose published text is its text. -/
def plainRendered (d : TextDiagnostic) : RenderedDiagnostic :=
  { diagnostic := d, published := #[d.text] }

/-- Checks that two arrays of changes are equal, showing them as JSON. -/
def assertChanges (expected actual : Array Change) : TestM Unit :=
  assertTrue (expected == actual)
    s!"expected {(toJson expected).compress}\nactual {(toJson actual).compress}"

/--
Tests that the diagnostics that an editor shows follow the publications: an incremental publication
appends, and any other replaces. The shown diagnostics are compared with the interactive ones, so
that a stale, doubled or missing diagnostic is a change.
-/
@[test]
def shownDiagnostics : Test := do
  let mycelium := publishedError myceliumStart myceliumEnd "unknown identifier 'Mycelium'"
  let leaves := publishedError leavesStart leavesStart "unexpected token"
  -- The changes after the publications `ps` when the interactive diagnostics are `interactive`
  let changes (ps : List PublishDiagnosticsParams) (interactive : Array Lsp.Diagnostic) :=
    publishedChanges .reElaborating ((ps.foldl shownAfter #[]).map shownText)
      (interactive.map (plainRendered ∘ shownText))
  let only (mismatch : ShownMismatch) (d : Lsp.Diagnostic) :=
    Change.shown .reElaborating mismatch (shownText d)
  result "a replacement" do
    assertChanges #[] (changes [publication 1 false #[mycelium], publication 2 false #[leaves]]
      #[leaves])
  result "an incremental publication" do
    assertChanges #[] (changes [publication 1 false #[mycelium], publication 1 true #[leaves]]
      #[mycelium, leaves])
  result "a stale diagnostic that is never cleared" do
    assertChanges #[only .notInteractive mycelium]
      (changes [publication 1 false #[mycelium], publication 2 true #[]] #[])
  result "a doubled diagnostic" do
    assertChanges #[only .notInteractive mycelium]
      (changes [publication 1 false #[mycelium], publication 1 true #[mycelium]] #[mycelium])
  result "a diagnostic that isn't published" do
    assertChanges #[only .notShown leaves]
      (changes [publication 1 false #[mycelium]] #[mycelium, leaves])
  result "a diagnostic that is published as silent" do
    let silent := { mycelium with isSilent? := some true }
    assertChanges #[only .notInteractive silent, only .notShown mycelium]
      (changes [publication 1 false #[silent]] #[mycelium])
  result "a silent diagnostic" do
    let silent := { mycelium with isSilent? := some true }
    assertChanges #[] (changes [publication 1 false #[silent]] #[silent])

/--
Tests that the published text of an interactive message has its traces as {lit}`(trace)` and is cut
at its goals, and that any text stands for a goal when a shown message is compared with it.
-/
@[test]
def publishedText : Test := do
  let g : InteractiveGoal := { hyps := #[], type := .text "True", ctx := ⟨0⟩, userName? := none
                               goalPrefix := "⊢ ", mvarId := ⟨`m⟩ }
  let trace : MsgEmbed := .trace 0 `Elab (.text "roots") false (.strict #[])
  let msg : Widget.TaggedText MsgEmbed := .append #[.text "unsolved goals\n",
    .tag (.goal g) (.text ""), .text "\n", .tag trace (.text "")]
  let pieces := publishedPieces msg
  assertBEq #["unsolved goals\n", "\n(trace)"] pieces
  let rendered : RenderedDiagnostic :=
    { diagnostic := errorAt myceliumStart myceliumEnd "unsolved goals\n⊢ True\n[Elab] roots",
      published := pieces }
  let shown (text : String) := errorAt myceliumStart myceliumEnd text
  result "a goal" do
    assertChanges #[] (publishedChanges .cold #[shown "unsolved goals\nx : Nat\n⊢ True\n(trace)"]
      #[rendered])
  result "another text" do
    let other := shown "unsolved goals\n⊢ True"
    assertChanges #[.shown .cold .notInteractive other, .shown .cold .notShown rendered.diagnostic]
      (publishedChanges .cold #[other] #[rendered])
  result "a goal that fits two texts, in both orders" do
    let goalOnly : RenderedDiagnostic :=
      { diagnostic := errorAt myceliumStart myceliumEnd "error: ⊢ True",
        published := #["error: ", ""] }
    let details : RenderedDiagnostic :=
      { diagnostic := errorAt myceliumStart myceliumEnd "error: details ⊢ True",
        published := #["error: details ", ""] }
    let texts := #[shown "error: details x : Nat\n⊢ True", shown "error: x : Nat\n⊢ True"]
    assertChanges #[] (publishedChanges .cold texts #[goalOnly, details])
    assertChanges #[] (publishedChanges .cold texts.reverse #[goalOnly, details])
    assertChanges #[] (publishedChanges .cold texts #[details, goalOnly])
  result "two goals" do
    assertTrue (matchesPublished #["a", "", "b"] "axyb") "a match"
    assertTrue (!matchesPublished #["a", "c", "b"] "axyb") "no match"

/-- Tests that a diagnostic that only one server's editor shows is a change. -/
@[test]
def shownBetweenServers : Test := do
  let o := forestObservation
  let d := errorAt leavesStart leavesStart "unexpected token"
  let inc := { o with shown := #[d], rendered := #[plainRendered d] }
  assertChanges #[.shown .reElaborating .otherServer d]
    ((inc.changes o).filter (·.feature == .published))

/--
Tests that a position before a replacement stays, that one after it moves by the change in length,
and that one in it or at its ends is left out.
-/
@[test]
def positionsAfterReplacement : Test := do
  let after := posAfterReplacement ⟨4⟩ ⟨6⟩ "oak"
  assertBEq (some ⟨3⟩) (after ⟨3⟩)
  assertBEq (some ⟨8⟩) (after ⟨7⟩)
  assertBEq [none, none, none] ([4, 5, 6].map fun i => after ⟨i⟩)

/-- The lines of a document's header before the blocks of {name}`forestText`. -/
def forestHeader : String := "import VersoManual\n\n#doc (Manual) \"Forest\" =>\n\n"

/--
Tests that the top-level blocks of a document's outline end before the end of its text, the
hypothesis of the theorem {name}`blockContext_of_forall_stopPos_lt`.
-/
@[test]
def blockContexts : Test := do
  let text := forestHeader ++ forestText
  let blocks := (← outline text forestHeader.rawEndPos).filter (·.range?.isSome)
  assertTrue (!blocks.isEmpty) "top-level blocks with ranges"
  for b in blocks, i in 0...blocks.size do
    assertTrue (b.startPos ≤ b.stopPos && b.stopPos < text.rawEndPos)
      s!"block {i} ends before the end of the text"

/--
Tests that the block context of a diagnostic of the re-elaborating server names only blocks that the
two servers' texts have in common, those that end at or before the first position where the texts
differ.
-/
@[test]
def contextOfCommonBlocks : Test := do
  let inc := forestHeader ++ forestText
  let leaves := (FileMap.ofString inc).utf8PosToLspPos
    (forestHeader ++ "Trees grow slowly.\n\nMycelium links their roots.\n\n").rawEndPos
  let change := Change.onlyDiagnostic .reElaborating (errorAt leaves leaves "unexpected token")
  let cold := forestHeader ++ "Moss covers the stones.\n\n" ++ forestText
  let blocks ← outline cold forestHeader.rawEndPos
  let c := (Difference.of inc cold blocks change).context?
  assertTrue (c matches some (.outside none none)) (toString (toJson c))

/-- Renders a change in the text {name}`text`, whose top-level blocks start at {name}`start`. -/
def renderIn (text : String) (change : Change) (start : String.Pos.Raw := 0) : IO String := do
  let blocks ← outline text start
  return (Difference.of text text blocks change).render text "state-1-2.lean"

/--
Tests that the rendered form of a difference shows the lines, carets, columns, file name and block
notes that locate the difference.
-/
@[test]
def renderDifference : Test := do
  let notes := "  = top-level block: Lean.Doc.Parser.Block.para at 3:0-3:27
  = block before: Lean.Doc.Parser.Block.para at 1:0-1:18
  = block after: Lean.Doc.Parser.Block.para at 5:0-5:22"
  result "a diagnostic's text" do
    let some change := (forestObservation.changes (mutated .diagnostics))[0]?
      | failHere "a change in the diagnostics"
    assertBEq (" --> state-1-2.lean:3:0
  |
1 | Trees grow slowly.
2 |
3 | Mycelium links their roots.
  | ^^^^^^^^ the error messages differ: unknown identifier 'Mycelium'
  |   re-elaborating server: unknown identifier 'Mycelium'
  |                                              ^
  |   cold server: unknown identifier 'mycelium'
  |                                    ^
4 |
5 | Leaves fall in autumn.
  |
" ++ notes) (← renderIn forestText change)
  result "a range over several lines" do
    let change := .onlyDiagnostic .reElaborating (errorAt myceliumStart leavesEnd "no leaves")
    assertBEq (" --> state-1-2.lean:3:0
  |
1 | Trees grow slowly.
2 |
3 | Mycelium links their roots.
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^
4 |
5 | Leaves fall in autumn.
  | ^^^^^^ error only in the re-elaborating server:
  |   no leaves
  |
" ++ notes) (← renderIn forestText change)
  result "a hover that one server lacks" do
    let some change := hoverChange? myceliumStart (hoverJson "Mycelium links trees") .null
      | failHere "a change in the hovers"
    assertBEq (" --> state-1-2.lean:3:0
  |
1 | Trees grow slowly.
2 |
3 | Mycelium links their roots.
  | ^ the hover is only in the re-elaborating server
  |   re-elaborating server: Mycelium links trees
  |   cold server: no hover
4 |
5 | Leaves fall in autumn.
  |
" ++ notes) (← renderIn forestText change)
  result "proof states with different targets" do
    let some change :=
        proofStateChange? leavesStart forestProofState (forestProofState (target := "⊢ grow"))
      | failHere "a change in the proof states"
    assertBEq " --> state-1-2.lean:5:0
  |
3 | Mycelium links their roots.
4 |
5 | Leaves fall in autumn.
  | ^ the proof states differ
  |   re-elaborating server: h : Leaves↵⊢ fall
  |                                       ^^^^
  |   cold server: h : Leaves↵⊢ grow
  |                             ^^^^
  |
  = top-level block: Lean.Doc.Parser.Block.para at 5:0-5:22
  = block before: Lean.Doc.Parser.Block.para at 3:0-3:27
  = block after: none" (← renderIn forestText change)
  result "outside the blocks" do
    let text := forestHeader ++ forestText
    let fileMap := FileMap.ofString text
    let docStart := fileMap.utf8PosToLspPos "import VersoManual\n\n".rawEndPos
    let docEnd := fileMap.utf8PosToLspPos "import VersoManual\n\n#doc".rawEndPos
    let change := .onlyDiagnostic .cold (errorAt docStart docEnd "unknown genre")
    assertBEq " --> state-1-2.lean:3:0
  |
1 | import VersoManual
2 |
3 | #doc (Manual) \"Forest\" =>
  | ^^^^ error only in the cold server:
  |   unknown genre
4 |
5 | Trees grow slowly.
  |
  = top-level block: none, the range isn't in a top-level block
  = block before: none
  = block after: Lean.Doc.Parser.Block.para at 5:0-5:18"
      (← renderIn text change forestHeader.rawEndPos)
  result "columns in code points with tabs expanded, in the first block" do
    -- Each Fraktur letter is one code point, two UTF-16 code units and four bytes.
    let text := "𝔄𝔲𝔱𝔲𝔪𝔫:\tleaves fall.\n"
    let fileMap := FileMap.ofString text
    let start := fileMap.utf8PosToLspPos "𝔄𝔲𝔱𝔲𝔪𝔫:\t".rawEndPos
    let stop := fileMap.utf8PosToLspPos "𝔄𝔲𝔱𝔲𝔪𝔫:\tleaves".rawEndPos
    let change := .onlyDiagnostic .reElaborating (errorAt start stop "unknown leaves")
    assertBEq " --> state-1-2.lean:1:8
  |
1 | 𝔄𝔲𝔱𝔲𝔪𝔫:    leaves fall.
  |            ^^^^^^ error only in the re-elaborating server:
  |   unknown leaves
  |
  = top-level block: Lean.Doc.Parser.Block.para at 1:0-1:20
  = block before: none
  = block after: none" (← renderIn text change)
  result "a range that ends at the start of a line" do
    let change := .onlyDiagnostic .reElaborating (errorAt ⟨0, 0⟩ myceliumStart "no roots")
    assertBEq " --> state-1-2.lean:1:0
  |
1 | Trees grow slowly.
  | ^^^^^^^^^^^^^^^^^^
2 |
  | error only in the re-elaborating server:
  |   no roots
3 | Mycelium links their roots.
  |
  = top-level block: Lean.Doc.Parser.Block.para at 1:0-1:18
  = block before: none
  = block after: Lean.Doc.Parser.Block.para at 3:0-3:27" (← renderIn forestText change)
  result "the two values of a symbol difference" do
    let some change := (forestObservation.changes (mutated .symbols))[0]?
      | failHere "a change in the document symbols"
    assertBEq (" --> state-1-2.lean:3:0
  |
1 | Trees grow slowly.
2 |
3 | Mycelium links their roots.
  | ^ the document symbols differ at [0].name
  |   re-elaborating server: \"Mycelium\"
  |   cold server: \"Leaves\"
4 |
5 | Leaves fall in autumn.
  |
" ++ notes) (← renderIn forestText change)
  result "a difference in the cold server's text" do
    let coldText := forestText ++ "\nMycelium spreads.\n"
    let coldMap := FileMap.ofString coldText
    let spreadsStart := coldMap.utf8PosToLspPos (forestText ++ "\n").rawEndPos
    let spreadsEnd := coldMap.utf8PosToLspPos (forestText ++ "\nMycelium").rawEndPos
    let changes : Array Change := #[
      .onlyDiagnostic .cold (errorAt spreadsStart spreadsEnd "unexpected mycelium"),
      .onlyDiagnostic .reElaborating (errorAt leavesStart leavesEnd "unknown leaves")]
    let blocks ← outline coldText
    let failure := Failure.semantic 1 2 false forestText (some coldText) #[]
      (changes.map (Difference.of forestText coldText blocks))
    assertBEq "semantic failure in diagnostics, in an intermediate state, after LSP edit 2 of edit \
sequence 1

 --> state-1-2-cold.lean:7:0
  |
5 | Leaves fall in autumn.
6 |
7 | Mycelium spreads.
  | ^^^^^^^^ error only in the cold server:
  |   unexpected mycelium
  |
  = top-level block: Lean.Doc.Parser.Block.para at 7:0-7:17
  = block before: Lean.Doc.Parser.Block.para at 5:0-5:22
  = block after: none

 --> state-1-2.lean:5:0
  |
3 | Mycelium links their roots.
4 |
5 | Leaves fall in autumn.
  | ^^^^^^ error only in the re-elaborating server:
  |   unknown leaves
  |
  = top-level block: Lean.Doc.Parser.Block.para at 5:0-5:22
  = block before: Lean.Doc.Parser.Block.para at 3:0-3:27
  = block after: none" failure.describe

/--
Tests that the line that says that two messages differ doesn't end with a colon when the messages
differ after an empty first line.
-/
@[test]
def emptyFirstLineLabel : Test := do
  let message (text : String) := errorAt myceliumStart myceliumEnd s!"\n{text}"
  let change := Change.diagnostic (message "unknown roots") (message "unknown leaves") default
  let out ← renderIn forestText change
  assertTrue (out.contains "the error messages differ\n") out

/--
Tests that the JSON form of a semantic failure, with a change of each kind and the cold server's
text, decodes to the same failure. A JSON value of {lit}`null` at a path stays distinct from a
missing value.
-/
@[test]
def failureJson : Test := do
  let blocks ← outline forestText
  let changes := allFeatures.flatMap fun f => forestObservation.changes (mutated f)
  let changes := changes.push (.onlyDiagnostic .cold forestObservation.diagnostics[0]!)
  let detail := Json.mkObj [("detail", .null)]
  let changes := changes.push (.symbols {
    path := #[.key "detail"], inc? := some .null, cold? := none, incResponse := detail,
    coldResponse := Json.mkObj [] })
  let edit : Lsp.TextEdit := { range := ⟨myceliumStart, myceliumEnd⟩, newText := "Trees" }
  let coldText := forestText ++ "Leaves fall.\n"
  let differences := changes.map (Difference.of forestText coldText blocks)
  let failure := Failure.semantic 1 2 false forestText (some coldText) #[edit] differences
  match (fromJson? (toJson failure) : Except String Failure) with
  | .ok (.semantic sequence state atEnd text coldText? edits ds) =>
    assertBEq (1, 2, false, forestText, some coldText) (sequence, state, atEnd, text, coldText?)
    assertBEq (toJson #[edit]).compress (toJson edits).compress
    assertTrue (ds == differences) "the same differences"
  | .ok _ => failHere "a semantic failure"
  | .error e => failHere s!"the JSON form doesn't decode: {e}"

/--
Tests that the shrinker treats two semantic failures as the same when their first changes have the
same kind, server, severity and first line of the message, whatever their positions and later
changes. A failure in an intermediate state isn't the same as one at the end of an edit sequence.
-/
@[test]
def sameSemanticFailure : Test := do
  let difference (change : Change) : Difference := { change, range? := none, context? := none }
  let hover := difference (.hover ⟨0, 0⟩ default default)
  let tokens := difference (.tokens default 0 none none)
  let only (server : ServerRole) (d : TextDiagnostic) := difference (.onlyDiagnostic server d)
  let semantic (atEnd : Bool) (differences : Array Difference) : Failure :=
    .semantic 1 2 atEnd "" none #[] differences
  let same (f g : Failure) : Bool := (sameFailure (m := Id) f (fun _ => some g) default).isSome
  let error (pos : Lsp.Position) (text : String) := only .reElaborating (errorAt pos pos text)
  result "the same first change, and other later changes" do
    assertTrue (same (semantic true #[hover]) (semantic true #[hover, tokens])) "the same"
  result "an intermediate state" do
    assertTrue (!same (semantic true #[hover]) (semantic false #[hover])) "not the same"
  result "the same message in the other server" do
    let cold := only .cold (errorAt leavesStart leavesStart "unexpected ']'")
    assertTrue (!same (semantic true #[error leavesStart "unexpected ']'"]) (semantic true #[cold]))
      "not the same"
  result "the same message with another severity" do
    let info := only .reElaborating (diagnosticAt "info" leavesStart leavesStart "unexpected ']'")
    assertTrue (!same (semantic true #[error leavesStart "unexpected ']'"]) (semantic true #[info]))
      "not the same"
  result "the same kind with other first lines" do
    assertTrue (!same (semantic true #[error leavesStart "unexpected ']'\nexpected text"])
      (semantic true #[error leavesStart "unknown identifier 'Leaves'\nexpected text"]))
      "not the same"
  result "the same first line at other positions" do
    assertTrue (same (semantic true #[error leavesStart "unexpected ']'\nexpected text"])
      (semantic true #[error myceliumStart "unexpected ']'\nexpected a term"])) "the same"
  result "messages that differ in the cold server's message" do
    let paired (cold : String) := difference (.diagnostic
      (errorAt leavesStart leavesStart "unexpected ']'") (errorAt leavesStart leavesStart cold)
      default)
    assertTrue (!same (semantic true #[paired "unexpected token"])
      (semantic true #[paired "unknown identifier 'Leaves'"])) "not the same"

/--
Tests that the shrinker treats two crashes that each name a server as the same only when they name
the same server and both file workers exited before the server reported the document's header as
processed, or both after. A crash that names a server isn't the same as a crash without one.
-/
@[test]
def sameServerCrash : Test := do
  let crash (headerProcessed : Bool) : Failure :=
    .crash 1 "" (some { role := .cold, headerProcessed, exit := "exited with code 1" })
  let same (f g : Failure) : Bool := (sameFailure (m := Id) f (fun _ => some g) default).isSome
  let other (role : ServerRole) : Failure := .crash 2 "the server's file worker stopped"
    (some { role, headerProcessed := true, exit := "exited" })
  result "both after the header" do
    assertTrue (same (crash true) (other .cold)) "the same"
  result "crashes of the two servers" do
    assertTrue (!same (crash true) (other .reElaborating)) "not the same"
  result "before and after the header" do
    assertTrue (!same (crash false) (crash true)) "not the same"
  result "a crash without a server" do
    assertTrue (!same (crash true) (.crash 1 "" none)) "not the same"

/--
Tests that the shrinker treats two liveness failures as the same only when the watchdog stopped the
execution at steps of the same kind, with the same server, whatever their edit sequences and LSP
edits.
-/
@[test]
def sameLivenessFailure : Test := do
  let liveness (step : Step) : Failure := .liveness step.sequence step #[] #[]
  let same (f g : Failure) : Bool := (sameFailure (m := Id) f (fun _ => some g) default).isSome
  result "waiting after other LSP edits" do
    assertTrue (same (liveness (.waiting 1 1 3)) (liveness (.waiting 2 2 4))) "the same"
  result "waiting and observing" do
    assertTrue (!same (liveness (.waiting 1 1 3)) (liveness (.observing 1 1 .cold))) "not the same"
  result "observing the two servers" do
    assertTrue (!same (liveness (.observing 1 1 .reElaborating)) (liveness (.observing 1 1 .cold)))
      "not the same"

/--
Tests that the shrinker treats two stall failures as the same when both are at the end of an edit
sequence or both in an intermediate state, and two early request failures as the same when their
requests have the same method.
-/
@[test]
def sameStallAndEarlyFailure : Test := do
  let same (f g : Failure) : Bool := (sameFailure (m := Id) f (fun _ => some g) default).isSome
  let stall (atEnd : Bool) (incMs : Nat) : Failure := .stall 1 2 atEnd 3 incMs 10 900 #[]
  let early (method : String) : Failure := .early 1 method ""
  result "stalls at the ends of edit sequences" do
    assertTrue (same (stall true 4000) (stall true 9000)) "the same"
  result "a stall at an end and one in an intermediate state" do
    assertTrue (!same (stall true 4000) (stall false 4000)) "not the same"
  result "early responses of the same method" do
    assertTrue (same (early "textDocument/hover") (early "textDocument/hover")) "the same"
  result "early responses of other methods" do
    assertTrue (!same (early "textDocument/hover") (early "$/lean/plainGoal")) "not the same"

/--
Tests that the processing ranges in a stall failure's report are those of the last progress report
of the state's version before each sample's time, and that there are no samples before the first
report.
-/
@[test]
def stallProgressSamples : Test := do
  let range (line : Nat) : Lsp.Range := ⟨⟨line, 0⟩, ⟨line + 1, 0⟩⟩
  let ms (n : Nat) : Nat := n * 1000000
  let timeline : Array ProgressReport := #[
    { time := ms 100, version := some 2, ranges := #[range 9] },
    { time := ms 300, version := some 3, ranges := #[range 4] },
    { time := ms 600, version := some 3, ranges := #[range 7] },
    { time := ms 2400, version := some 3, ranges := #[] }]
  let samples := progressSamples timeline 3 0 2500
  -- The first report of version 3 arrives at 300 ms, after the first sample's time.
  assertBEq [500, 750, 1000, 1250, 1500, 1750, 2000, 2250, 2500] (samples.toList.map (·.ms))
  assertBEq [[4], [7], [7]] ((samples.toList.take 3).map (·.ranges.toList.map (·.start.line)))
  assertBEq [] ((samples.back?.map (·.ranges.toList)).getD [range 0])

/--
Tests that a cold elaboration's rest starts with a report that has a processing range from the
edited line on, and that it is unknown when the processing ends before such a report or before the
cold server's suspension ends. The suspended time within the rest doesn't count.
-/
@[test]
def stallColdRest : Test := do
  let range (line : Nat) : Lsp.Range := ⟨⟨line, 0⟩, ⟨line + 1, 0⟩⟩
  let ms (n : Nat) : Nat := n * 1000000
  let report (t : Nat) (lines : List Nat) : ProgressReport :=
    { time := ms t, version := some 3, ranges := lines.toArray.map range }
  -- Line 2 belongs to an earlier block's proof, and lines 5 and 8 are at or after the edited line 5.
  let timeline := #[report 100 [2, 3], report 200 [2], report 300 [2, 5], report 400 [8],
    report 1000 []]
  result "the rest starts with the first report from the edited line on" do
    assertBEq (some 700) (coldRestMs? timeline 3 5 none)
  result "the suspension within the rest doesn't count" do
    assertBEq (some 500) (coldRestMs? timeline 3 5 (some (ms 250, ms 500)))
  result "the done report doesn't start a rest" do
    assertBEq none (coldRestMs? #[report 100 [2], report 1000 []] 3 5 none)
  result "processing that ends before the suspension ends has no rest" do
    assertBEq none (coldRestMs? timeline 3 5 (some (ms 350, ms 1000)))

/--
Tests that the fuzzer's servers run with every option of the servers whose reuse is measured except
{option}`trace.Elab.reuse`, so that the reuse oracle reads the same trace records, and with the
option of the value digests.
-/
@[test]
def serverOptionsIncludeReuseTraceOptions : Test := do
  for option in reuseTraceOptions do
    if option == "-Dtrace.Elab.reuse=true" then
      assertTrue (!serverOptions.contains option) s!"{option} is left out"
    else
      assertTrue (serverOptions.contains option) s!"{option} is among the fuzzer's servers' options"
  assertTrue (serverOptions.contains "-Dverso.valueDigest=true") "the value digests are on"

/--
Tests that the line from which a cold elaboration's rest is measured is the line after the
document's header when no top-level block starts before the edit, so that the rest doesn't include
the imports. An edit in the header gives line 0.
-/
@[test]
def stallLineAfterHeader : Test := do
  let header := "-- Roots\nimport Verso\n"
  let text := header ++ "\n#doc (.none) \"T\" =>\n\nOne.\n"
  let headerEnd ← findHeaderEnd text
  let line (before : String) : Nat := blockLine text headerEnd #[] before.rawEndPos
  result "an edit at the first block's start" do
    assertBEq 2 (line (header ++ "\n#doc (.none) \"T\" =>\n\n"))
  result "an edit in the document's title" do
    assertBEq 2 (line (header ++ "\n#doc (.none) \""))
  result "an edit in the header" do
    assertBEq 0 (line "-- Roots\nimport Ver")

/--
Tests that the stall oracle's rule allows the re-elaborating server the factor of the cold
elaboration's rest plus the floor, and no more.
-/
@[test]
def stallRule : Test := do
  let allowed (rest : Nat) : Nat := (stallFactorPercent * rest + stallFloorMs * 100) / 100
  for rest in [0, 40, 1000, 20000] do
    assertTrue (!isStall (allowed rest) rest) s!"{allowed rest} ms after a rest of {rest} ms"
    assertTrue (isStall (allowed rest + 1) rest) s!"{allowed rest + 1} ms after a rest of {rest} ms"

/--
Tests that a response sent right after an edit sequence agrees with the settled one when it equals
it or is an error for a modified content or a cancelled request, and for semantic tokens when its
data is a prefix of the settled data.
-/
@[test]
def earlyResponsesAgree : Test := do
  let hover (text : String) : Json := Json.mkObj [("contents", text)]
  let error (code : Int) : Json := Json.mkObj [("error", Json.mkObj [("code", code)])]
  let tokens (data : List Nat) : Json := Json.mkObj [("data", toJson data)]
  let obs (h t : Json) : Observation :=
    { text := "", diagnostics := #[], symbols := .arr #[], folding := .arr #[],
      hovers := #[(⟨1, 2⟩, h)], tokens := t }
  let settled := obs (hover "oak") (tokens [0, 1, 4, 2, 0, 1, 3, 4, 1, 0])
  let methods (early : Observation) := (early.earlyDisagreements settled).toList.map (·.1)
  result "equal responses" do assertBEq [] (methods settled)
  result "a modified content and a cancelled request" do
    assertBEq [] (methods (obs (error (-32801)) (error (-32800))))
  result "the tokens of a prefix" do
    assertBEq [] (methods (obs (hover "oak") (tokens [0, 1, 4, 2, 0])))
  result "another error" do
    assertBEq ["textDocument/hover"] (methods (obs (error (-32603)) settled.tokens))
  result "another hover and tokens that aren't a prefix" do
    assertBEq ["textDocument/hover", "textDocument/semanticTokens/full"]
      (methods (obs (hover "elm") (tokens [0, 2])))

/--
Tests that an early highlight at a link or footnote agrees with the settled one when its highlights
are among the settled ones, and that an early go to definition there agrees when it is empty or
equal to the settled one.
-/
@[test]
def earlyResponsesAtUses : Test := do
  let highlight (line : Nat) : Json := Json.mkObj [("range", Json.mkObj [("line", line)])]
  let error : Json := Json.mkObj [("error", Json.mkObj [("code", (-32603 : Int))])]
  let obs (d h : Json) : Observation :=
    { text := "", diagnostics := #[], symbols := .arr #[], folding := .arr #[], hovers := #[],
      uses := #[{ position := ⟨3, 4⟩, definition := d, highlight := h }] }
  let settled := obs (.arr #[highlight 9]) (.arr #[highlight 3, highlight 7])
  let methods (early : Observation) := (early.earlyDisagreements settled).toList.map (·.1)
  result "highlights of the finished blocks" do
    assertBEq [] (methods (obs (.arr #[]) (.arr #[highlight 3])))
  result "no definition yet" do assertBEq [] (methods (obs .null .null))
  result "another definition" do
    assertBEq ["textDocument/definition"] (methods (obs (.arr #[highlight 1]) .null))
  result "a highlight that the settled response lacks" do
    assertBEq ["textDocument/documentHighlight"]
      (methods (obs (.arr #[]) (.arr #[highlight 3, highlight 5])))
  result "an error" do
    assertBEq ["textDocument/definition"] (methods (obs error (.arr #[])))

/--
Tests that the summary and the report of a crash say whether the file worker exited before the
server reported the document's header as processed.
-/
@[test]
def crashBeforeHeaderReported : Test := do
  let crash (headerProcessed : Bool) : Failure := .crash 1 "waiting for diagnostics failed"
    (some { role := .cold, headerProcessed, exit := "exited with code 1" })
  result "the summary" do
    let (before, after) := ((crash false).summary, (crash true).summary)
    assertTrue (before.contains "before" && !after.contains "before") before
  result "the report" do
    let (before, after) := ((crash false).describe, (crash true).describe)
    assertTrue (before.contains "before" && !after.contains "before") before

/--
Tests that only an error response with one of the two codes for an exited worker and a
{lit}`$/lean/fileProgress` notification with a fatal error report a file worker's exit.
-/
@[test]
def workerExitOfMessage : Test := do
  let progress (kind : LeanFileProgressKind) : JsonRpc.Message :=
    (⟨"$/lean/fileProgress", {
      textDocument := { uri := "file:///forest.lean", version? := some 1 }
      processing := #[{ range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, kind }] }⟩
      : JsonRpc.Notification LeanFileProgressParams)
  let error (code : JsonRpc.ErrorCode) : JsonRpc.Message :=
    ({ id := .num 7, code, message := "Server process for file:///forest.lean crashed" }
      : JsonRpc.ResponseError Unit)
  result "an exit with code 1" do
    assertTrue (WorkerExit.ofMessage? (error .workerExited) matches some .code1) "code 1"
  result "an exit with another code" do
    assertTrue (WorkerExit.ofMessage? (error .workerCrashed) matches some .otherCode) "other code"
  result "a fatal error" do
    assertTrue (WorkerExit.ofMessage? (progress .fatalError) matches some .fatalError) "fatal error"
  result "progress" do
    assertTrue (WorkerExit.ofMessage? (progress .processing) matches none) "no exit"
  result "another error" do
    assertTrue (WorkerExit.ofMessage? (error .contentModified) matches none) "no exit"

/--
Tests that a {lit}`$/lean/fileProgress` notification shows the document's header as processed when
it has processing ranges and none of them starts before the header's end.
-/
@[test]
def headerProcessedByProgress : Test := do
  let text := forestHeader ++ forestText
  let fileMap := FileMap.ofString text
  let firstCommand := fileMap.utf8PosToLspPos "import VersoManual\n\n".rawEndPos
  let docEnd := fileMap.utf8PosToLspPos text.rawEndPos
  let headerEnd ← findHeaderEnd text
  let processedBy (headerEnd : Lsp.Position) (ranges : Array Lsp.Range) : Bool :=
    headerProcessedBy headerEnd {
      textDocument := { uri := "file:///forest.lean" }
      processing := ranges.map fun range => { range, kind := .processing } }
  result "a range from the document's start" do
    assertTrue (!processedBy headerEnd #[⟨⟨0, 0⟩, docEnd⟩]) "not processed"
  result "a range from the first command" do
    assertTrue (processedBy headerEnd #[⟨firstCommand, docEnd⟩]) "processed"
  result "done" do
    assertTrue (!processedBy headerEnd #[]) "not processed"
  result "a document without imports" do
    assertTrue (processedBy (← findHeaderEnd forestText) #[⟨⟨0, 0⟩, docEnd⟩]) "processed"

/--
Tests that the document's header counts as processed after the response to the wait for
diagnostics, or after a {lit}`$/lean/fileProgress` notification about the current version that
shows it, but not after one about an earlier version. The messages that the server sends when
{lit}`lake setup-file` fails don't show it. Opening a document makes it count as not processed
again.
-/
@[test]
def headerProcessedByMessages : Test := do
  let text := forestHeader ++ forestText
  let fileMap := FileMap.ofString text
  let firstCommand := fileMap.utf8PosToLspPos "import VersoManual\n\n".rawEndPos
  let docEnd := fileMap.utf8PosToLspPos text.rawEndPos
  let uri := "file:///forest.lean"
  let id : JsonRpc.RequestID := .num 3
  let progress (version : Nat) (processing : Array LeanFileProgressProcessingInfo) :
      JsonRpc.Message :=
    (⟨"$/lean/fileProgress", { textDocument := { uri, version? := some version }, processing }⟩
      : JsonRpc.Notification LeanFileProgressParams)
  let afterHeader (version : Nat) : JsonRpc.Message :=
    progress version #[{ range := ⟨firstCommand, docEnd⟩, kind := .processing }]
  let seen ← Seen.new
  result "progress of an earlier version" do
    seen.opened text 2
    seen.record (afterHeader 1)
    assertTrue (!(← seen.headerProcessed.get)) "not processed"
  result "progress of the current version" do
    seen.opened text 2
    seen.record (afterHeader 2)
    assertTrue (← seen.headerProcessed.get) "processed"
  result "progress after an LSP edit" do
    seen.opened text 1
    seen.changed { range := ⟨⟨5, 0⟩, ⟨5, 0⟩⟩, newText := "Moss" } (text ++ "Moss")
    seen.record (afterHeader 2)
    assertTrue (← seen.headerProcessed.get) "processed"
  -- The worker reports the header's error, the end of processing and a fatal error.
  result "lake setup-file fails" do
    seen.opened text 2
    seen.record (progress 2 #[])
    seen.record (progress 2 #[{ range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, kind := .fatalError }])
    assertTrue (!(← seen.headerProcessed.get)) "not processed"
  result "the response" do
    seen.opened text 2
    assertTrue (← seen.waitEnds id (.response id .null)) "the wait ends"
    assertTrue (← seen.headerProcessed.get) "processed"
  result "opening a document" do
    seen.headerProcessed.set true
    seen.opened text 2
    assertTrue (!(← seen.headerProcessed.get)) "not processed"

/--
Tests that an LSP edit at the start of the header, inside it or at its end makes the header count as
not processed and records the header's new end, and that an edit after the header doesn't.
-/
@[test]
def headerFollowsEdits : Test := do
  let text := forestHeader ++ forestText
  let docEnd := (FileMap.ofString text).utf8PosToLspPos text.rawEndPos
  -- The header is `import VersoManual`.
  let headerEnd : Lsp.Position := ⟨0, "import VersoManual".length⟩
  let seen ← Seen.new
  result "an edit after the header" do
    seen.opened text 1
    seen.headerProcessed.set true
    let added := "Moss grows on the north side.\n"
    seen.changed { range := ⟨docEnd, docEnd⟩, newText := added } (text ++ added)
    assertTrue (← seen.headerProcessed.get) "processed"
  let changesHeader (edit : Lsp.TextEdit) (edited : String) (newEnd : Lsp.Position) :
      TestM Unit := do
    seen.opened text 1
    assertBEq headerEnd (← seen.headerEnd.get)
    seen.headerProcessed.set true
    seen.changed edit edited
    assertTrue (!(← seen.headerProcessed.get)) "not processed"
    assertBEq newEnd (← seen.headerEnd.get)
  result "an edit at the header's start" do
    let added := "import Verso\n"
    changesHeader { range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, newText := added } (added ++ text)
      (← findHeaderEnd (added ++ text))
  result "an edit inside the header that keeps its end" do
    let edited := text.replace "VersoManual" "VersoForest"
    let range : Lsp.Range := ⟨⟨0, "import ".length⟩, headerEnd⟩
    changesHeader { range, newText := "VersoForest" } edited headerEnd
  result "an edit at the header's end that extends it" do
    let edited := text.replace "VersoManual" "VersoManual.Basic"
    changesHeader { range := ⟨headerEnd, headerEnd⟩, newText := ".Basic" } edited
      { headerEnd with character := "import VersoManual.Basic".length }

/--
Tests that the semantic oracle ignores the times at which blocks were elaborated, but not a change
in a block's text. In the trace records of a {lit}`lean` block, it ignores the times, the tactics
and what was reused, but not the commands' ranges.
-/
@[test]
def observedTraces : Test := do
  let blocks ← outline threeParagraphs
  let at10 := comparableDiagnostics (blocks.map (blockTrace · "10:00"))
  let at11 := comparableDiagnostics (blocks.map (blockTrace · "11:00"))
  assertTrue (at10 == at11) "the times are left out"
  let changed ← outline "First paragraph.\n\nSecond paragraph.\n\nThird sentence.\n"
  assertTrue (at10 != comparableDiagnostics (changed.map (blockTrace · "10:00"))) "digests differ"
  let fresh := comparableDiagnostics #[leanCodeTrace (bulletProofRecords #[]) "10:00"]
  let reused := (bulletProofRecords #[true, true]).map fun c => { c with reused := true }
  assertTrue (fresh == comparableDiagnostics #[leanCodeTrace reused "11:00"])
    "times, tactics and reuse are left out"
  let moved := (bulletProofRecords #[]).map fun c => { c with stop := c.stop + 1 }
  assertTrue (fresh != comparableDiagnostics #[leanCodeTrace moved "10:00"]) "ranges differ"

/--
Tests that the text of a goal in a diagnostic changes with a hypothesis's name, type or value, the
case name or the target, and stays the same when only the IDs of a session change.
-/
@[test]
def goalsRendered : Test := do
  let hyp (names : Array String) (type : String) (val? : Option String := none) (fvar := `x) :
      Hyp :=
    { names, type := .text type, fvarIds := #[⟨fvar⟩], val? := val?.map .text,
      isInserted? := none, isRemoved? := none }
  let goal (hyps : Array Hyp) (target : String) (userName? : Option String := none)
      (ref : USize := 0) (mvar := `m) : InteractiveGoal :=
    { hyps, type := .text target, ctx := ⟨ref⟩, userName?, goalPrefix := "⊢ ", mvarId := ⟨mvar⟩ }
  let trees := hyp #["oak", "elm"] "Tree"
  let base := goal #[trees, hyp #["h"] "oak = elm"] "oak.height = elm.height"
  let text := goalText base
  assertTrue (text.contains "oak elm : Tree" && text.contains "⊢ oak.height = elm.height") text
  let others := [
    ("a hypothesis's name", goal #[trees, hyp #["h'"] "oak = elm"] "oak.height = elm.height"),
    ("a hypothesis's type", goal #[trees, hyp #["h"] "elm = oak"] "oak.height = elm.height"),
    ("a hypothesis's value",
      goal #[trees, hyp #["h"] "oak = elm" (some "rfl")] "oak.height = elm.height"),
    ("the case name", goal #[trees, hyp #["h"] "oak = elm"] "oak.height = elm.height" "roots"),
    ("the target", goal #[trees, hyp #["h"] "oak = elm"] "oak.age = elm.age")]
  for (name, other) in others do
    result name do assertTrue (goalText other != text) (goalText other)
  result "the IDs of a session" do
    let other := goal #[hyp #["oak", "elm"] "Tree" (fvar := `y), hyp #["h"] "oak = elm" (fvar := `z)]
      "oak.height = elm.height" (ref := 7) (mvar := `n)
    assertBEq text (goalText other)

/--
Tests that the positions at which hovers are compared are determined by the seed, and that each is
at the start of a word.
-/
@[test]
def hoverSample : Test := do
  let text := "Lorem ipsum dolor\nsit amet,\n\n  consectetur adipiscing elit\n"
  let ps := hoverPositions text 3 20
  assertBEq ps (hoverPositions text 3 20)
  assertTrue (ps.size > 1) "several positions"
  let fileMap := FileMap.ofString text
  for p in ps do
    let pos := fileMap.lspPosToUtf8Pos p
    assertTrue (pos.get text != ' ') s!"{p.line}:{p.character} is in a word"
    let before := fileMap.lspPosToUtf8Pos ⟨p.line, p.character - 1⟩
    assertTrue (p.character == 0 || before.get text == ' ') s!"{p.line}:{p.character} starts a word"
  assertBEq #[] (hoverPositions "" 3 20)
