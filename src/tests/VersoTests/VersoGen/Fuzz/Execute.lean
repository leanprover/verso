/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoGen.Fuzz
import all VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Execute
import all VersoGen.Server.Basic
import VersoTests.VersoGen.Helpers

set_option doc.verso true

/-!
Tests that execute fuzz runs in language servers: the fuzz runs of fixed seeds are approved by every
oracle, and each oracle fails with its injected fault. When the fuzz run of a fixed seed fails,
Verso's incremental elaboration or the fuzzer has a fault. When an injected fault doesn't fail its
oracle, the oracle doesn't detect that kind of fault.
-/

open Lean Lean.Lsp Errata VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Doc.SurfaceDoc.Unidentified
  VersoGen.Genre VersoGen.Edit VersoGen.Server VersoGen.TextEdit VersoGen.Fuzz

open Verso.Tests.VersoGen (para skipped)

namespace Verso.Tests.VersoGen.Fuzz.Execute

/--
The small size with the ranges {name}`blocks` of top-level blocks and {name}`edits` of edits, and
with zero or one part, as the only size that the generator chooses.
-/
def smallOnly (blocks edits : Std.Rcc Nat) : List (SizeEntry × Nat) :=
  [({ SizeEntry.small with topLevelBlocks := blocks, parts := 0...=1, edits }, 1)]

/-- Small documents with at most two edits. -/
def testGenConfig : GenConfig :=
  { sizes := smallOnly (2...=4) (1...=2), sizes_weighted := by simp [smallOnly, SizeEntry.weighted],
    proofWeight := 0...=5 }

/--
The configuration of the tests' fuzz runs: fewer hovers than by default, and a shorter time limit.
-/
def testRunConfig : Run.Config := { hovers := 4, timeLimit := 60000 }

/--
The configuration of the execution of a test's fuzz runs. The document's file name comes from
{name}`name`.
-/
def testConfig (name : String) : Config :=
  { docPath := scratchDir "." "fuzz-execute" / s!"{name}.lean" }

/--
Writes the Lean program {name}`program` to the file {name}`name` in the tests' scratch directory and
gives the file's absolute path.
-/
def programFile (name program : String) : IO System.FilePath := do
  let dir := scratchDir "." "fuzz-programs"
  IO.FS.createDirAll dir
  let file := (← IO.FS.realPath dir) / s!"{name}.lean"
  IO.FS.writeFile file program
  return file

/--
Starts the Lean program {name}`program` with {lit}`lean --run` and the arguments {name}`args`, with
its standard streams piped as a server's are. The program is written to the file {name}`name`.
-/
def startProgram (name program : String) (args : Array String := #[]) (setsid := false) :
    IO (IO.Process.Child serverStdio) := do
  let file ← programFile name program
  IO.Process.spawn {
    cmd := "lean", args := #["--run", file.toString] ++ args, setsid, toStdioConfig := serverStdio }

/-- An LSP message with the JSON text {name}`body`, as a server writes it. -/
def lspMessage (body : String) : String := s!"Content-Length: {body.utf8ByteSize}\r\n\r\n{body}"

/--
A Lean program that writes {name}`output` to its standard output and then reads its standard input
to its end.
-/
def answerProgram (output : String) : String :=
  s!"def main : IO Unit := do\n  let out ← IO.getStdout\n  out.putStr {output.quote}\n  \
    out.flush\n  let stdin ← IO.getStdin\n  repeat\n    if (← stdin.read 4096).isEmpty then break\n"

/--
Executes the fuzz run of a seed and fails with the fuzzer's report if an oracle fails, or if the
files with the servers' standard error remain.
-/
def passes (name : String) (genConfig : GenConfig) (seed : Nat) : TestM Unit := do
  let (run, _) ← IO.ofExcept (Run.ofSeed genConfig seed testRunConfig)
  let cfg := testConfig name
  if let some f ← execute cfg run then
    fail s!"seed {seed} fails: {run.describe}" (detail? := some f.describe)
  for role in [ServerRole.reElaborating, .cold] do
    assertTrue (!(← (cfg.stderrFile role).pathExists))
      s!"the {role.describe} server's file is removed"

/--
Tests that the fuzz runs of three fixed seeds are approved by every oracle.

In the manual genre profile's fuzz run, the delay between LSP edits is zero, and the edit position
follows two top-level blocks that must be reused. In the minimal genre profile's fuzz runs, the
fuzzer waits for the diagnostics after each LSP edit, so the intermediate states are compared too.
-/
@[test]
def fixedSeeds : Test := do
  if ← skipped then return
  -- The fuzz run of seed 6 has six LSP edits, and its edit position follows the second top-level
  -- block.
  let overlapping := { testGenConfig with
    profiles := ["manual"], profiles_ne_nil := by simp, sizes := smallOnly (3...=4) (1...=2),
    sizes_weighted := by simp [smallOnly, SizeEntry.weighted],
    delays := [.ms 0], delays_ne_nil := by simp,
    strategies := [{ strategies := [.typing] }, { strategies := [.garbage] }],
    strategies_ne_nil := by simp }
  result "manual, overlapping edits after reusable blocks" do
    passes "manual-overlap" overlapping 6
  let waiting := { testGenConfig with
    profiles := ["minimal"], profiles_ne_nil := by simp, delays := [.waitForDiagnostics],
    delays_ne_nil := by simp, strategies := [{ strategies := [.garbage] }],
    strategies_ne_nil := by simp, sizes := smallOnly (2...=4) (1...=1),
    sizes_weighted := by simp [smallOnly, SizeEntry.weighted] }
  result "minimal, intermediate states" do passes "minimal-intermediate" waiting 3
  -- The fuzz run of seed 204 adds a paragraph to the first item of a list in a directive in a list
  -- item, after the item's code block, which must be reused.
  result "minimal, an edit in a list in a list item" do passes "minimal-nested" waiting 204

/--
The fuzz run of seed 2 in the minimal genre profile, with four top-level blocks and one edit. The
two paragraphs before the edit must be reused.
-/
def oneEditRun : TestM Run := do
  let r := { testGenConfig with
    profiles := ["minimal"], profiles_ne_nil := by simp, sizes := smallOnly (4...=4) (1...=1),
    sizes_weighted := by simp [smallOnly, SizeEntry.weighted] }
  (·.1) <$> IO.ofExcept (Run.ofSeed r 2 testRunConfig)

/--
Tests that the semantic oracle fails when the cold server's texts differ from the re-elaborating
server's. In the second case, the fuzzer waits for the diagnostics after each LSP edit, and the
failure is in an intermediate state.
-/
@[test]
def semanticFailure : Test := do
  if ← skipped then return
  let fault := InjectedFault.semantic InjectedFault.defaultText
  result "one edit" do
    let cfg := { testConfig "semantic" with injectedFault := some fault }
    match ← execute cfg (← oneEditRun) with
    | some (.semantic ..) => pure ()
    | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"
  result "in an intermediate state" do
    let r := { testGenConfig with
      profiles := ["minimal"], profiles_ne_nil := by simp, delays := [.waitForDiagnostics],
      delays_ne_nil := by simp, strategies := [{ strategies := [.garbage] }],
      strategies_ne_nil := by simp, sizes := smallOnly (2...=4) (1...=1),
      sizes_weighted := by simp [smallOnly, SizeEntry.weighted] }
    let cfg := { testConfig "semantic-intermediate" with injectedFault := some fault }
    match ← execute cfg (← IO.ofExcept (Run.ofSeed r 3 testRunConfig)).1 with
    | some (.semantic (atEnd := false) ..) => pure ()
    | f => failHere s!"expected a semantic failure in an intermediate state, got \
        {(f.map (·.describe)).getD "none"}"

/--
Tests that the semantic oracle fails at a top-level block whose value differs from a cold
elaboration's while every other diagnostic agrees. The last paragraph uses the role
{lit}`elaborationCount`, which the edit of the first paragraph makes the re-elaborating server
elaborate a second time.
-/
@[test]
def valueFailure : Test := do
  if ← skipped then return
  let base : Part := .mk "Trees" (blocks := #[para "Oaks grow slowly.", para "Birches grow fast.",
    .para #[.text "Elms counted:", .role "highlight" "" #[.text "none"], .text "times."]])
  let script ← IO.ofExcept <|
    pathScript minimalProfile base [(.mk [0] (.editText 0 0 1 "Pines"), .wholeHunks)]
  -- The genre profile doesn't have the role, so the role replaces `highlight` after the edit is
  -- recorded.
  let count : SurfaceDoc.Inline NodeId → SurfaceDoc.Inline NodeId
    | .role id _ args content => .role id "elaborationCount" args content
    | i => i
  let script := { script with base.blocks := script.base.blocks.modify 2 fun
    | .para id content => .para id (content.map count)
    | b => b }
  let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config := testRunConfig, script }
  match ← execute (testConfig "value") run with
  | some f@(.semantic ..) =>
    let report := f.describe
    assertTrue (report.contains "value digest of the top-level block")
      s!"the report names the block's value digest: {report}"
    assertTrue (report.contains "Elms counted") s!"the report shows the last paragraph: {report}"
  | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"

/--
Tests that the reuse oracle passes a fuzz run that inserts a {lit}`sowing` code block, which the
directive extracts as a piece, between the two paragraphs of a {lit}`harvest` directive. The oracle
requires the first paragraph to be reused and reads its reuse in the trace records of the
extraction.
-/
@[test]
def pieceInsertedInHarvestPassesReuseOracle : Test := do
  if ← skipped then return
  let base : Part := .mk "Lorem" (blocks := #[.directive "harvest" "" #[para "Commodo", para "In"]])
  let piece : Block := .code "sowing" "" #[Line.mk "lacinia praesent nam tristique faucibus"]
  let script ← IO.ofExcept <|
    pathScript minimalProfile base [(.mk [0] (.contents (.insert 1 (.block piece))), .wholeHunks)]
  let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config := testRunConfig, script }
  if let some f ← execute (testConfig "harvest-piece") run then
    failHere s!"the fuzz run fails: {f.describe}"

/--
Tests that the sends of requests at positions are at least the interval apart, counted from send to
send, so that a slow response doesn't add to the interval.
-/
@[test]
def requestSchedule : Test := do
  -- The send times of requests that are each ready when the previous response arrives, `answer`
  -- milliseconds after its send.
  let schedule (interval answer : Nat) : Array Nat := Id.run do
    let mut sends := #[]
    for _ in 0...4 do
      sends := sends.push (sendTime interval sends.back? ((sends.back?.map (· + answer)).getD 0))
    return sends
  result "quick responses" do assertBEq #[0, 100, 200, 300] (schedule 100 5)
  result "slow responses" do assertBEq #[0, 250, 500, 750] (schedule 100 250)
  result "no interval" do assertBEq #[0, 5, 10, 15] (schedule 0 5)
  result "the interval of a document" do
    assertBEq 98 (requestInterval 200 491335)
    assertBEq 2 (requestInterval 200 10000)

/--
Tests that the semantic oracle compares the state with a typo even when the delay is fixed, and that
the shrink candidate that waits for diagnostics fails in the same way.
-/
@[test]
def typoStateCompared : Test := do
  if ← skipped then return
  let r := { testGenConfig with
    profiles := ["minimal"], profiles_ne_nil := by simp, delays := [.ms 0],
    delays_ne_nil := by simp, strategies := [{ strategies := [.typo] }],
    strategies_ne_nil := by simp, sizes := smallOnly (2...=4) (1...=1),
    sizes_weighted := by simp [smallOnly, SizeEntry.weighted], reorderChance := 0 }
  let fault := InjectedFault.semantic InjectedFault.defaultText
  let cfg := { testConfig "semantic-typo" with injectedFault := some fault }
  let (run, _) ← IO.ofExcept (Run.ofSeed r 3 testRunConfig)
  let failure ← IO.mkRef none
  result "the fuzz run" do
    match ← execute cfg run with
    | some f@(.semantic _ state false _ _ edits _) =>
      assertBEq 1 state
      assertTrue (edits.all ((typoRole :: typoPieces).contains ·.newText))
        "the LSP edit makes a typo"
      failure.set (some f)
    | f => failHere s!"expected a semantic failure in an intermediate state, got \
        {(f.map (·.describe)).getD "none"}"
  result "the shrink candidate that waits for diagnostics" do
    let some f ← failure.get | failHere "the fuzz run fails"
    let some p := profile? run.script.profile | failHere "the genre profile is known"
    let a ← IO.ofExcept (TargetedScript.ofScript p run.script)
    let #[c] := waitAfterEachEdit a run.delay { number := f.sequence }
      | failHere "one candidate"
    let g ← execute cfg (c.toRun p run)
    assertTrue (sameFailure (m := Id) f (fun _ => g) default).isSome
      s!"the same failure, got {(g.map (·.describe)).getD "none"}"

/--
Tests that the reuse oracle fails when a top-level block that must be reused is elaborated again.
With the reuse fault, the fuzzer inserts and removes a character at the start of the last such
block.
-/
@[test]
def reuseFailureOneBlockBefore : Test := do
  if ← skipped then return
  let cfg := { testConfig "reuse-one-block" with injectedFault := some .reuse }
  match ← execute cfg (← oneEditRun) with
  | some (.reuse ..) => pure ()
  | f => failHere s!"expected a reuse failure, got {(f.map (·.describe)).getD "none"}"

/--
Tests that a reuse violation from the reuse fault is reported after the LSP edit at which the fault
is sent, with the delay {name}`Delay.waitForDiagnostics`. In the second case, only the check of the
last LSP edit can find the violation, since no block ends before the whole sequence's first change.
-/
@[test]
def reuseFailureAfterLaterLspEdit : Test := do
  if ← skipped then return
  let base : Part := .mk "Trees" (blocks := #[para "Oaks grow slowly.", para "Birches grow fast.",
    para "Maples turn red.", para "Pines stay green.", para "Elms stand tall."])
  -- In the fuzz run, a link is inserted into the paragraph at the path and the link's definition at
  -- the end of the document, as two LSP edits.
  let failure (path : List Nat) (name : String) : TestM (Option Failure) := do
    let link : Unidentified.Edit := .reference (.mk 1 (.link #[.text "acorns"] (.ref "acorns"))
      (.linkDef "acorns" "https://example.com/acorns") .documentEnd)
    let script ← IO.ofExcept <| pathScript manualProfile base [(.mk path link, .wholeHunks)]
    let config :=
      { testRunConfig with languageServerChecks := false, intermediateStates := .none, hovers := 0 }
    let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config, script }
    execute { testConfig name with injectedFault := some .reuse } run
  let expect (edit : String) (f : Option Failure) : TestM Unit := match f with
    | some (.reuse _ detail) =>
      assertTrue (detail.startsWith s!"after LSP edit {edit}") s!"reported elsewhere: {detail}"
    | f => failHere s!"expected a reuse failure, got {(f.map (·.describe)).getD "none"}"
  result "a violation after an LSP edit that isn't the last" do
    -- With the link in the third paragraph, the first two paragraphs end before the first LSP edit.
    expect "1 of 2" (← failure [2] "reuse-first-lsp-edit")
  result "a violation after the last LSP edit, which follows a change before it" do
    -- After the first LSP edit, in the first paragraph, the oracle requires no block to be reused,
    -- since no block ends before that edit. After the second, at the end of the document, it
    -- requires the first four paragraphs to be reused.
    expect "2 of 2" (← failure [0] "reuse-last-lsp-edit")

/--
A fuzz run of seed 1066, shrunk, whose edit wraps a part's code block in a blockquote and is sent
with the {lit}`garbage` splitting strategy. The fuzzer waits for the diagnostics after each LSP
edit, and the language server checks, the comparison of intermediate states and hovers are off.
-/
def unclosedCodeRun : Except String Run := do
  fromJson? <| ← Json.parse r#"{
    "hoverSeed": 717580911, "delay": "waitForDiagnostics",
    "config": {"timeLimit": 60000, "languageServerChecks": false, "intermediateStates": "none",
      "hovers": 0, "proofStates": 0},
    "script": {"provenance": "byPath", "profile": "manual",
      "edits": [{"steps": 2, "splitSeed": 423281781, "split": "garbage",
        "edit": {"sibling": {"edit": {"wrap":
          {"stop": 1, "start": 0, "container": {"blockquote": {"id": 99}}}}}}}],
      "base": {"title": "Lorem", "metadata": [], "id": 0, "blocks": [],
        "subParts": [{"title": "Nisi", "subParts": [], "metadata": [], "id": 17,
          "blocks": [{"code": {"name": "lean", "id": 42, "args": "",
            "lines": [{"text": "def suspendisse_9c222b2f : Nat := 47", "id": 43}]}}]}]}}}"#

/--
Tests that the reuse oracle accepts an LSP edit that extends the last top-level block before it, so
that the server elaborates that block again. The fuzz run of {name}`unclosedCodeRun` is approved by
every oracle, while {name}`reuseViolation?` with {lit}`oneEdit` true reports a violation after one
of its LSP edits.
-/
@[test]
def reuseAllowsExtendedBlock : Test := do
  if ← skipped then return
  let run ← IO.ofExcept unclosedCodeRun
  let replayed ← IO.ofExcept run.script.replay
  let path := scratchDir "." "fuzz-execute" / "reuse-extended-block-replay.lean"
  let strict ← withServer "." reuseTraceOptions fun server => do
    let doc ← server.openDoc path replayed.texts[0]!
    let mut prev ← doc.diagnostics
    let mut text := replayed.texts[0]!
    let mut strict := false
    for e in replayed.sequences.flatten do
      let last := text
      text := applyTextEdit text e
      doc.change e
      let diags ← doc.diagnostics
      let editPos := last.firstDiffPos text
      strict := strict ||
        (reuseViolation? manualProfile text (blockOutlines prev) editPos
          (oneEdit := true) prev diags).isSome
      prev := diags
    return strict
  try IO.FS.removeFile path catch _ => pure ()
  assertTrue strict "the rule for one LSP edit reports no LSP edit of the run"
  if let some f ← execute (testConfig "reuse-extended-block") run then
    failHere s!"the fuzz run fails: {f.describe}"

/--
Tests that the language server oracle fails when the responses to LSP requests disagree with the
surface document. With the language server fault, the fuzzer adds a sub-part to the surface
document, so the document symbols lack it.
-/
@[test]
def languageServerFailure : Test := do
  if ← skipped then return
  let cfg := { testConfig "language-server" with injectedFault := some .languageServer }
  match ← execute cfg (← oneEditRun) with
  | some (.languageServer ..) => pure ()
  | f => failHere s!"expected a language server failure, got {(f.map (·.describe)).getD "none"}"

/--
Tests that the semantic oracle fails when the diagnostics that the re-elaborating server's editor
shows disagree with its interactive diagnostics: with a diagnostic that only its publications have,
and with its publications dropped.
-/
@[test]
def publishedFailure : Test := do
  if ← skipped then return
  let cases := [("a diagnostic only in the publications", InjectedFault.publishedOnly,
    ShownMismatch.notInteractive), ("dropped publications", .unpublished, .notShown)]
  for (name, fault, mismatch) in cases do
    result name do
      let cfg := { testConfig "published" with injectedFault := some fault }
      match ← execute cfg (← oneEditRun) with
      | some f@(.semantic (differences := ds) ..) =>
        match ds[0]?.map Difference.change with
        | some (.shown .reElaborating m _) => assertTrue (m == mismatch) f.describe
        | _ => failHere s!"expected a published diagnostic of the re-elaborating server first, \
            got {f.describe}"
      | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"

/--
Tests that a file worker's exit is reported as a crash with the server, the header processed, the
class of the exit code, and the server's standard error.
-/
@[test]
def workerExitRecorded : Test := do
  if ← skipped then return
  let message := "Mycelium spreads under the leaves."
  let echo ← programFile "worker-exit-echo" s!"def main : IO Unit := IO.eprintln {message.quote}\n"
  -- `#eval` captures the output of `IO.eprintln`, but not that of a child process.
  let exits : Block := .code "lean" "" (#[
    "#eval show IO Unit from do",
    "  let echo ← IO.Process.spawn",
    s!"    \{ cmd := \"lean\", args := #[\"--run\", {echo.toString.quote}] }",
    "  discard echo.wait",
    "  IO.Process.exit 3"].map Line.mk)
  let base : Part := .mk "Roots" (blocks := #[para "The file worker exits below.", exits])
  let script ← IO.ofExcept <| pathScript manualProfile base []
  let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config := testRunConfig, script }
  let cfg := testConfig "worker-exit"
  match ← execute cfg run with
  | some (.crash _ detail (some c)) =>
    assertTrue (detail.startsWith "error while ") detail
    assertTrue (c.role == .reElaborating) "the re-elaborating server crashed"
    assertTrue c.headerProcessed "the server reported the header as processed"
    assertBEq (describeExit .otherCode true) c.exit
    let stderr ← IO.FS.readFile (cfg.stderrFile .reElaborating)
    assertTrue (stderr.contains message) stderr
  | f => failHere s!"expected a crash of the server, got {(f.map (·.describe)).getD "none"}"

/--
The lines of a Lean code block that makes the file worker exit {name}`ms` milliseconds after the
block is elaborated.
-/
def exitLines (ms : Nat) : Array String := #[
  "#eval show IO Unit from do",
  "  let _ ← IO.asTask (α := Unit) do",
  s!"    IO.sleep {ms}",
  "    IO.Process.exit 3",
  "  pure ()"]

/--
A fuzz run in the manual genre profile whose base document has a paragraph followed by
{name}`blocks`, with one edit that types a sentence into the paragraph in place of its word
{name}`word`, counted from 0, split into about 30 LSP edits.
-/
def typingRun (blocks : Array Block) (delay : Delay) (word : Nat := 0) : TestM Run := do
  let base : Part := .mk "Roots" (blocks := #[para "The file worker exits later."] ++ blocks)
  let typed := "Moss grows on the north side of the old oak trees at the edge of the forest"
  let script ← IO.ofExcept <|
    pathScript manualProfile base [(.mk [0] (.editText 0 word 1 typed), .typing)]
  return { delay, hoverSeed := 0, config := testRunConfig, script }

/--
Tests that a file worker of the re-elaborating server that exits at once or between LSP edits is
reported as a crash of that server after the header, and that the shrinker treats the two crashes as
the same.
-/
@[test]
def reElaboratingWorkerExit : Test := do
  if ← skipped then return
  let failures ← IO.mkRef #[]
  -- After 1500 ms, the base document has been opened, and the LSP edits are 100 ms apart.
  let cases :=
    [("at once", 0, 0, WorkerExit.otherCode), ("between LSP edits", 1500, 1, .fatalError)]
  for (name, ms, sequence, exit) in cases do
    result name do
      let exits : Block := .code "lean" "" ((exitLines ms).map Line.mk)
      match ← execute (testConfig s!"worker-exit-{ms}") (← typingRun #[exits] (.ms 100)) with
      | some f@(.crash _ _ (some c)) =>
        failures.modify (·.push f)
        assertTrue (c.role == .reElaborating && c.headerProcessed) (toString (repr c.role))
        assertBEq sequence f.sequence
        assertBEq (describeExit exit true) c.exit
      | f => failHere s!"expected a crash of the re-elaborating server, got \
          {(f.map (·.describe)).getD "none"}"
  result "the same failure for the shrinker" do
    let #[f, g] ← failures.get | failHere "two crashes of the re-elaborating server"
    assertTrue (sameFailure (m := Id) f (fun _ => some g) default).isSome "the same"

/--
Tests that a file worker of the cold server that exits while the fuzzer waits for its diagnostics
is reported as a crash of the cold server after the header, with the worker's exit code. The edit
is in the middle of the first block, so the cold server is suspended once it reaches that block.
The Lean code block at the end of the cold server's text sleeps for 3 seconds and then exits, so
the cold elaboration doesn't finish.
-/
@[test]
def coldWorkerExit : Test := do
  if ← skipped then return
  let exits := "\n```lean\n#eval show IO Unit from do\n  IO.sleep 3000\n  IO.Process.exit 3\n```\n"
  let cfg := { testConfig "cold-worker-exit" with injectedFault := some (.semantic exits) }
  match ← execute cfg (← typingRun #[] (.ms 0) (word := 2)) with
  | some (.crash _ _ (some c)) =>
    assertTrue (c.role == .cold && c.headerProcessed) (toString (repr c.role))
    assertBEq (describeExit .otherCode true) c.exit
  | f => failHere s!"expected a crash of the cold server, got {(f.map (·.describe)).getD "none"}"

/--
Tests that the liveness oracle fails for a fuzz run whose document has a proof that lasts far longer
than the time limit. The failure's report has a processing range that contains the slow proof.
-/
@[test]
def livenessReport : Test := do
  if ← skipped then return
  let slow : Block := .code "lean" ""
    (#["theorem slow : 1 + 1 = 2 := by", "  sleep 600000", "  rfl"].map Line.mk)
  let base : Part := .mk "Proofs" (blocks := #[para "A slow proof follows.", slow])
  let script ← IO.ofExcept <| pathScript manualProfile base []
  let config := { testRunConfig with timeLimit := 5000 }
  let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config, script }
  let text := (← IO.ofExcept script.replay).texts[0]!
  let some sleepLine := (text.split '\n').toArray.findIdx? (·.contains "sleep")
    | failHere "the document has no proof that sleeps"
  match ← execute (testConfig "liveness") run with
  | some (.liveness _ _ processing _) =>
    assertTrue (processing.any fun r => r.start.line ≤ sleepLine && sleepLine ≤ r.end.line)
      s!"a processing range contains line {sleepLine}: {repr processing}"
  | f => failHere s!"expected a liveness failure, got {(f.map (·.describe)).getD "none"}"

/--
Tests that a server that doesn't answer the shutdown request fails the liveness oracle at the step
that stops the servers, once the fuzz run's time limit has passed. The time limit is 20 seconds.
-/
@[test]
def hangingShutdown : Test := do
  if ← skipped then return
  -- The time when the execution reached the step that stops the servers
  let stopping ← IO.mkRef 0
  let printLine (line : String) : IO Unit := do
    if line.contains "stopping the servers" then stopping.set (← IO.monoMsNow)
  let cfg := { testConfig "hanging-shutdown" with
    injectedFault := some .hangingShutdown, verbose := true, printLine }
  let limit := 20000
  let run := { (← oneEditRun) with config.timeLimit := limit }
  match ← execute cfg run with
  | some (.liveness _ (.stopping _) _ _) =>
    let elapsed := (← IO.monoMsNow) - (← stopping.get)
    assertTrue (elapsed ≥ limit) s!"the shutdown is given the time limit, it took {elapsed} ms"
  | f => failHere s!"expected a liveness failure while stopping the servers, got \
      {(f.map (·.describe)).getD "none"}"

/--
Tests that the stall oracle fails when the re-elaborating server is suspended for 10 seconds after
the LSP edit, while the cold elaboration runs. The failure names the state and has a duration of at
least 10 seconds for the re-elaborating server. The edit is at the start of the first block, so the
cold elaboration's rest starts after the document's header and doesn't include the imports. A Lean
code block after the edited paragraph sleeps for a second, so that the rest is about a second and
the cold elaboration reports progress after the header.
-/
@[test]
def stallFailure : Test := do
  if ← skipped then return
  let cfg := { testConfig "stall" with injectedFault := some (.stall 10000) }
  let base : Part := .mk "Roots" (blocks := #[para "Moss grows on the north side.",
    .code "lean" "" #[Line.mk "#eval IO.sleep 1000"]])
  let script ← IO.ofExcept <|
    pathScript manualProfile base [(.mk [0] (.editText 0 0 1 "Lichen"), .wholeHunks)]
  -- The language server checks expect a symbol name that the code block doesn't have.
  let config := { testRunConfig with languageServerChecks := false }
  let run : Run := { delay := .waitForDiagnostics, hoverSeed := 0, config, script }
  match ← execute cfg run with
  | some (.stall sequence state true editLine incMs _ _ _) =>
    assertBEq 1 sequence
    assertTrue (state ≥ 1) s!"the state follows an LSP edit, got {state}"
    assertTrue (editLine > 0) "the rest starts after the document's header"
    assertTrue (incMs ≥ 10000) s!"the re-elaborating server took {incMs} ms"
  | f => failHere s!"expected a stall failure at the end of the edit sequence, got \
      {(f.map (·.describe)).getD "none"}"

/--
Tests that the fuzzer writes the durations of the compared states when it is asked to: a fuzz run
that the stall oracle approves gives lines with both servers' durations.
-/
@[test]
def durationsWritten : Test := do
  if ← skipped then return
  let file := scratchDir "." "fuzz-execute" / "durations.jsonl"
  IO.FS.createDirAll (scratchDir "." "fuzz-execute")
  IO.FS.writeFile file ""
  let cfg := { testConfig "durations" with durations? := some file }
  if let some f ← execute cfg (← oneEditRun) then
    failHere s!"the fuzz run fails: {f.describe}"
  let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (!·.isEmpty)
  assertTrue (!lines.isEmpty) "a line is written"
  for line in lines do
    let json ← IO.ofExcept (Json.parse line)
    for field in ["incMs", "coldMs"] do
      assertTrue (json.getObjValAs? Nat field).toBool s!"{field} in {line}"

/--
Tests that the early request oracle fails when a response to a request sent right after the last LSP
edit disagrees with the response once the state is processed. With the early request fault, the
fuzzer replaces the early response to the request for document symbols.
-/
@[test]
def earlyFailure : Test := do
  if ← skipped then return
  let run ← oneEditRun
  -- A hover seed that chooses the fuzz run's only edit sequence for early requests
  let some hoverSeed := (List.range 20).find? ({ run with hoverSeed := · }.sendsEarly 1)
    | failHere "a hover seed among the first 20 chooses the edit sequence"
  let cfg := { testConfig "early" with injectedFault := some .early }
  match ← execute cfg { run with hoverSeed } with
  | some (.early 1 "textDocument/documentSymbol" _) => pure ()
  | f => failHere s!"expected an early request failure for the document symbols, got \
      {(f.map (·.describe)).getD "none"}"

/-- Whether the process {name}`pid` is gone within five seconds. -/
def goneWithin5s (pid : UInt32) : IO Bool := do
  for _ in 0...50 do
    let probe ← IO.Process.output { cmd := "kill", args := #["-0", toString pid] }
    unless probe.exitCode == 0 do return true
    IO.sleep 100
  return false

/--
Tests that stopping a server kills a file worker that is in a session of its own and doesn't exit
with the server. The processes stand in for {lit}`lake serve`, {lit}`lean --server` and a file
worker.
-/
@[test]
def stopKillsWorker : Test := do
  if ← skipped then return
  -- With the argument `serve`, the program starts itself as the server, which starts itself as the
  -- file worker in a session of its own. The file worker sleeps for ten minutes.
  let program := "def main : List String → IO Unit\n  \
    | [file, \"serve\"] => start file \"server\" false\n  \
    | [file, \"server\"] => start file \"worker\" true\n  \
    | _ => IO.sleep 600000\n\
    where\n  \
    start (file role : String) (setsid : Bool) : IO Unit := do\n    \
      let args := #[\"--run\", file, file, role]\n    \
      discard (← IO.Process.spawn { cmd := \"lean\", args, setsid }).wait\n"
  let file ← programFile "stop-kills-worker" program
  let process ← IO.Process.spawn {
    cmd := "lean", args := #["--run", file.toString, file.toString, "serve"], setsid := true,
    toStdioConfig := serverStdio }
  let mut workers := #[]
  for _ in 0...100 do
    for leanServer in ← childProcesses process.pid do
      workers := workers ++ (← childProcesses leanServer)
    unless workers.isEmpty do break
    IO.sleep 100
  stopProcessGroup process
  assertTrue (!workers.isEmpty) "the stand-in for the file worker started"
  for w in workers do
    let gone ← goneWithin5s w
    unless gone do
      discard <| IO.Process.output { cmd := "kill", args := #["-KILL", toString w] }
    assertTrue gone s!"the file worker {w} is killed"

/--
Tests that the fuzzer replaces the files of a seed's directory as a set: a shrunk fuzz run left in
the directory by an earlier invocation is removed when the seed fails again without shrinking.
-/
@[test]
def seedDirReplaced : Test := do
  if ← skipped then return
  let out := scratchDir "." "fuzz-seed-dir"
  let stale := out / "seed-1" / "shrunk.json"
  IO.FS.createDirAll (out / "seed-1")
  IO.FS.writeFile stale "{}"
  let result ← IO.Process.output {
    cmd := "lake",
    args := #["--quiet", "exe", "verso-internal-fuzz", "run", "--seeds", "1..1", "--profiles",
      "minimal", "--sizes", "small:1", "--blocks", "2..3", "--parts", "0..0", "--edits", "1..1",
      "--no-shrink", "--inject-fault", "semantic", "--out", out.toString] }
  assertBEq 1 result.exitCode
  assertTrue (← (out / "seed-1" / "run.json").pathExists) "the failing fuzz run is written"
  assertTrue (!(← stale.pathExists)) "the earlier shrunk fuzz run is removed"

/--
Tests that the fuzzer replaces a seed's directory that is a symbolic link with a directory, and that
the files in the directory that the link points to stay.
-/
@[test]
def seedDirLinkRemoved : Test := do
  if ← skipped then return
  let out := scratchDir "." "fuzz-seed-link"
  let target := scratchDir "." "fuzz-seed-link-target"
  let kept := target / "roots.txt"
  let link := out / "seed-1"
  IO.FS.createDirAll out
  IO.FS.createDirAll target
  IO.FS.writeFile kept "The roots stay."
  -- An earlier run of the test leaves the seed's directory or the link.
  match ← link.symlinkMetadata.toBaseIO with
  | .ok { type := .dir, .. } => IO.FS.removeDirAll link
  | .ok _ => IO.FS.removeFile link
  | .error _ => pure ()
  -- Lean has no function that creates a symbolic link. Where `ln` can't create one, the test is
  -- skipped.
  let ln ← (IO.Process.output
    { cmd := "ln", args := #["-s", (← IO.FS.realPath target).toString, link.toString] }).toBaseIO
  let lnError? := match ln with
    | .ok out => if out.exitCode == 0 then none else some out.stderr.trimAscii.copy
    | .error e => some (toString e)
  if let some e := lnError? then
    IO.println s!"Skipped: a symbolic link can't be created with ln: {e}"
    return
  let result ← IO.Process.output {
    cmd := "lake",
    args := #["--quiet", "exe", "verso-internal-fuzz", "run", "--seeds", "1..1", "--profiles",
      "minimal", "--sizes", "small:1", "--blocks", "2..3", "--parts", "0..0", "--edits", "1..1",
      "--no-shrink", "--inject-fault", "semantic", "--out", out.toString] }
  assertBEq 1 result.exitCode
  assertTrue (← kept.pathExists) s!"the linked directory's file stays\n{result.stdout}"
  assertTrue ((← link.symlinkMetadata).type == .dir) "the seed's directory is a directory"
  assertTrue (← (link / "run.json").pathExists) "the failing fuzz run is written"

/--
A fuzz run in the manual genre profile whose base document starts with a Lean code block that runs
{name}`lines` and is followed by a paragraph. Its one edit replaces the paragraph's word
{name}`word`, counted from 0, with the splitting strategy {name}`split`.
-/
def blockThenEditRun (lines : Array String) (config : Run.Config := testRunConfig)
    (split : SplitStrategy := .wholeHunks) (word : Nat := 0) : TestM Run := do
  let base : Part := .mk "Roots" (blocks := #[.code "lean" "" (lines.map Line.mk),
    para "Moss grows on the north side."])
  let script ← IO.ofExcept <|
    pathScript manualProfile base [(.mk [1] (.editText 0 word 1 "Lichen"), split)]
  return { delay := .waitForDiagnostics, hoverSeed := 0, config, script }

/--
The file {name}`name` in the tests' scratch directory, as an absolute path. The file doesn't exist.
-/
def freshMarker (name : String) : IO System.FilePath := do
  let dir := scratchDir "." "fuzz-markers"
  IO.FS.createDirAll dir
  let marker := (← IO.FS.realPath dir) / name
  if ← marker.pathExists then IO.FS.removeFile marker
  return marker

/--
A fuzz run that fails the semantic oracle only in its first execution. Its Lean code block reports
another text once the file {name}`marker` exists, which the first elaboration creates.
-/
def onceFailingRun (marker : System.FilePath) : TestM Run :=
  blockThenEditRun #[
    "#eval show IO String from do",
    s!"  let marker : System.FilePath := {marker.toString.quote}",
    "  if ← marker.pathExists then return \"Leaves fall.\"",
    "  IO.FS.writeFile marker \"\"",
    "  return \"Leaves grow.\""]

/--
A Lean program that stands for a server's processes. Run with the arguments {lit}`<program> 3
<marker>`, it starts itself as {lit}`lean --server`, which starts itself as a file worker in a
session of its own, which starts a child. The child writes the file {lit}`<marker>` after ten
seconds.
-/
def processTree : String := "def main (args : List String) : IO Unit := do
  match args with
  | [_, \"0\", marker] =>
    IO.sleep 10000
    IO.FS.writeFile marker \"\"
  | [program, depth, marker] =>
    let some n := depth.toNat? | return
    let args := #[\"--run\", program, program, toString (n - 1), marker]
    let setsid := n == 2
    let child ← IO.Process.spawn
      { cmd := \"lean\", args, setsid, stdin := .null, stdout := .null, stderr := .null }
    discard child.wait
  | _ => pure ()
"

/--
Tests that stopping a server kills the descendants of its file workers: the child of a stand-in for
a file worker doesn't write its file after the stop.
-/
@[test]
def stopKillsDescendants : Test := do
  if ← skipped then return
  let dir := scratchDir "." "fuzz-execute"
  IO.FS.createDirAll dir
  let program := (← IO.FS.realPath dir) / "process-tree.lean"
  IO.FS.writeFile program processTree
  let marker ← freshMarker "worker-child"
  let process ← IO.Process.spawn {
    cmd := "lean", args := #["--run", program.toString, program.toString, "3", marker.toString],
    setsid := true, toStdioConfig := serverStdio }
  -- The stand-ins for `lean --server`, the file worker and its child
  let mut started := false
  for _ in 0...600 do
    if (← descendants process.pid).size ≥ 3 then
      started := true
      break
    IO.sleep 100
  stopProcessGroup process
  assertTrue started "the stand-in for the file worker's child started"
  IO.sleep 15000
  assertTrue (!(← marker.pathExists)) "the file worker's child is killed"

/--
Tests that the semantic oracle fails when a reused unsolved goal differs from the cold server's. The
goal's hypothesis and target depend on whether the file {lit}`marker` exists, which the first
elaboration creates.
-/
@[test]
def staleGoalFails : Test := do
  if ← skipped then return
  let marker ← freshMarker "stale-goal"
  -- Without hovers, only the diagnostics show the numbers. The language server checks expect a
  -- symbol name that the code block doesn't have.
  let config := { testRunConfig with hovers := 0, languageServerChecks := false }
  let run ← blockThenEditRun (config := config) #[
    "run_cmd do",
    s!"  let marker : System.FilePath := {marker.toString.quote}",
    "  let n := Lean.quote (if ← marker.pathExists then 1 else 2 : Nat)",
    "  IO.FS.writeFile marker \"\"",
    "  Lean.Elab.Command.elabCommand",
    "    (← `(theorem roots (h : $n = $n) : $n = 0 := by skip))"]
  match ← execute (testConfig "stale-goal") run with
  | some (.semantic (differences := ds) ..) =>
    assertTrue (ds.any (·.feature matches .diagnostics)) "the diagnostics differ"
  | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"

/-- Whether a difference is in a message with the digest of a value. -/
def isValueDigest (d : Difference) : Bool :=
  match d.change with
  | .diagnostic inc _ _ => inc.text.startsWith "value digest"
  | .onlyDiagnostic _ diag | .shown _ _ diag => diag.text.startsWith "value digest"
  | _ => false

/--
Tests that the semantic oracle fails in the proof states when a reused proof state differs from the
cold server's, at the end of an edit sequence and in an intermediate state. The value digests also
see the stale code block, so the oracle fails without compared proof states too. Besides the proof
states, only the value digests show the difference, since the code block's value has its highlighted
proof states. A theorem's goal shows the types of numerals once the file {lit}`marker` exists,
which the first elaboration creates.
-/
@[test]
def staleProofStateFails : Test := do
  if ← skipped then return
  let execute' (name : String) (proofStates : Nat) (split := SplitStrategy.wholeHunks) :
      TestM (Option Failure) := do
    let marker ← freshMarker name
    -- The language server checks expect a symbol name that the code block doesn't have.
    let config := { testRunConfig with hovers := 0, proofStates, languageServerChecks := false }
    -- Deleting the paragraph's first word puts the space after it into the trailing whitespace of
    -- the code block, which is then elaborated again. The typed word is therefore a later one.
    let word := if split matches .typing then 4 else 0
    let run ← blockThenEditRun (config := config) (split := split) (word := word) #[
      "run_cmd do",
      s!"  let marker : System.FilePath := {marker.toString.quote}",
      "  if ← marker.pathExists then",
      "    Lean.Elab.Command.elabCommand (← `(set_option pp.numericTypes true))",
      "  IO.FS.writeFile marker \"\"",
      "",
      "theorem oak_1 : 1 + 2 = 3 := by",
      "  decide"]
    execute (testConfig name) run
  let proofStatesOrDigests (ds : Array Difference) : Bool :=
    ds.any (·.feature matches .proofStates) &&
      ds.all fun d => d.feature matches .proofStates || isValueDigest d
  result "without proof states" do
    match ← execute' "stale-proof-state-0" 0 with
    | some (.semantic (differences := ds) ..) =>
      assertTrue (ds.all isValueDigest) "only the value digests differ"
    | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"
  result "with proof states" do
    match ← execute' "stale-proof-state" 8 with
    | some (.semantic (atEnd := true) (differences := ds) ..) =>
      assertTrue (proofStatesOrDigests ds) "the proof states differ, and else only value digests"
    | f => failHere s!"expected a semantic failure, got {(f.map (·.describe)).getD "none"}"
  result "in an intermediate state" do
    match ← execute' "stale-proof-state-typing" 8 .typing with
    | some (.semantic (atEnd := false) (differences := ds) ..) =>
      assertTrue (proofStatesOrDigests ds) "the proof states differ, and else only value digests"
    | f => failHere s!"expected a semantic failure in an intermediate state, got \
        {(f.map (·.describe)).getD "none"}"

/--
Tests that the {lit}`shrink` command keeps its input file when the file is in the directory that the
shrink writes, also when the fuzz run's failure doesn't reproduce.
-/
@[test]
def shrinkKeepsInput : Test := do
  if ← skipped then return
  let out := scratchDir "." "fuzz-shrink-input"
  let input := out / "shrunk" / "shrunk.json"
  let run ← onceFailingRun (← freshMarker "shrink-input")
  saveJson run input
  let saved ← IO.FS.readFile input
  let result ← IO.Process.output {
    cmd := "lake",
    args := #["--quiet", "exe", "verso-internal-fuzz", "shrink", input.toString, "--out",
      out.toString] }
  assertTrue (← input.pathExists) s!"the input is kept\n{result.stdout}\n{result.stderr}"
  assertBEq saved (← IO.FS.readFile input)

/--
A fuzz run that fails the semantic oracle in its first {name}`failures` comparisons of an edited
text, which its Lean code block counts in the file {name}`counter`. In such a comparison, the cold
server's message gives the count, and its file worker writes the count to its standard error. The
fuzz run sends its LSP edits without a delay.
-/
def countedFailuresRun (counter : System.FilePath) (failures : Nat) : TestM Run := do
  -- The edit inserts the word "Lichen", which the code block doesn't contain. A missing file named
  -- after the count makes `lean` write the name to standard error.
  let run ← blockThenEditRun (config := { testRunConfig with hovers := 0 }) #[
    "#eval show Lean.Elab.Command.CommandElabM Unit from do " ++
    "let edited := ((← Lean.getFileMap).source.splitOn (\"Lich\" ++ \"en\")).length > 1; " ++
    s!"let counter : System.FilePath := {counter.toString.quote}; " ++
    "let n := (← IO.FS.readFile counter).length; " ++
    s!"if edited && n < {failures} then (do " ++
    "IO.FS.writeFile counter (\"\".pushn 'x' (n + 1)); " ++
    "let lean ← IO.Process.spawn { cmd := \"lean\", args := #[s!\"leaves-{n}.lean\"], " ++
    "stdin := .null, stdout := .null, stderr := .inherit }; " ++
    "discard lean.wait; Lean.logInfo m!\"Leaves\\n{n}\") " ++
    "else Lean.logInfo \"Leaves\\nstay\""]
  return { run with delay := .ms 0 }

/--
Tests that shrinking writes the failure and the servers' standard error of the last kept candidate,
and says that the shrunk fuzz run didn't reproduce its failure when it was executed again. The fuzz
run fails in the shrink command's first execution, when it is reproduced, and in the first
candidate, which waits for diagnostics after each LSP edit.
-/
@[test]
def shrinkKeepsEvidence : Test := do
  if ← skipped then return
  let out := scratchDir "." "fuzz-shrink-evidence"
  let input := out / "run.json"
  let counter ← freshMarker "shrink-evidence"
  IO.FS.writeFile counter ""
  saveJson (← countedFailuresRun counter 3) input
  let result ← IO.Process.output {
    cmd := "lake",
    args := #["--quiet", "exe", "verso-internal-fuzz", "shrink", input.toString, "--out",
      out.toString, "--shrink-attempts", "2"] }
  let output := s!"{result.stdout}\n{result.stderr}"
  let contains (text part : String) : Bool := (text.splitOn part).length > 1
  let dir := out / "shrunk"
  assertTrue (← (dir / "shrunk-failure.json").pathExists) output
  let failure ← IO.FS.readFile (dir / "shrunk-failure.json")
  assertTrue (contains failure "Leaves\\n2") failure
  let stderr ← IO.FS.readFile (dir / "shrunk-stderr-cold.txt")
  assertTrue (contains stderr "leaves-2.lean") stderr
  let replay := "the shrunk fuzz run did not reproduce the failure"
  assertTrue (contains (← IO.FS.readFile (dir / "shrunk.txt")) replay) output
  assertTrue (contains result.stdout replay) output

/--
A Lean program that sends a notification when it has started and then answers each request after
30 ms with an empty result, as a language server's client sees it.
-/
def slowServer : String :=
  "import Lean.Data.Lsp\n\
  open Lean Lean.JsonRpc\n\
  def main : IO Unit := do\n  \
    let stdin ← IO.getStdin\n  \
    let stdout ← IO.getStdout\n  \
    stdout.writeLspMessage (.notification \"$/started\" none)\n  \
    repeat\n    \
      if let .request id .. ← stdin.readLspMessage then\n      \
        IO.sleep 30\n      \
        stdout.writeLspMessage (.response id .null)\n"

/--
Tests that the watchdog's limit applies to each request of an observation: an observation with ten
hovers from a server that answers each request in 30 ms finishes under a limit of 150 ms.
-/
@[test]
def limitForEachRequest : Test := do
  if ← skipped then return
  let process ← startProgram "slow-server" slowServer
  let client ← Client.start process (← IO.mkRef none)
  let server : Server := { nextId := ← IO.mkRef 1, stop := pure () }
  let doc : OpenDoc := { server, uri := "file:///forest.lean", version := ← IO.mkRef 1 }
  let seen ← Seen.new
  let status ← IO.mkRef (.running .opening)
  let w : Watchdog := { limit := 150, status, stops := ← IO.mkRef #[], seen := fun _ => seen }
  let positions := (Array.range 10).map fun i => ⟨i, 0⟩
  try
    -- The limit applies once the program has started.
    discard <| readMessage.run client
    let obs ← w.observe client doc "" #[] positions #[] #[]
    assertBEq 10 obs.hovers.size
  finally
    process.kill
    discard process.wait

/--
The failure of an execution whose watchdog stops it while it waits after an LSP edit. When
{name}`exitBefore` is true, the re-elaborating server's file worker has exited before the limit
passes. Stopping the servers records an exit too, as a server's client does when its file worker is
killed.
-/
def stoppedFailure (exitBefore : Bool) : IO Failure := do
  let seen ← Seen.new
  if exitBefore then seen.workerExit.set (some .code1)
  let status ← IO.mkRef (.running (.waiting 1 2 3))
  let stops ← IO.mkRef #[seen.workerExit.modify (·.or (some .otherCode))]
  let w : Watchdog := { limit := 50, status, stops, seen := fun _ => seen }
  -- The client's process isn't used by the action, which waits until the promise is resolved.
  let process ← IO.Process.spawn
    { cmd := "lean", args := #["--version"], toStdioConfig := serverStdio }
  let hang ← IO.Promise.new (α := Unit)
  try
    let client ← Client.start process seen.workerExit
    w.guard client (discard <| IO.wait hang.result?)
    throw <| IO.userError "the action ends"
  catch e => failureOfError w e
  finally
    hang.resolve ()
    discard process.wait

/--
Tests that the watchdog fixes the cause of a stop when its limit passes: a file worker that has
exited by then makes the failure a crash of its server. An exit seen while the watchdog stops the
servers leaves it a liveness failure.
-/
@[test]
def stopKeepsCause : Test := do
  result "an exit after the limit" do
    match ← stoppedFailure false with
    | .liveness _ (.waiting ..) .. => pure ()
    | f => failHere s!"expected a liveness failure, got {f.describe}"
  result "an exit before the limit" do
    match ← stoppedFailure true with
    | .crash _ _ (some c) => assertBEq (describeExit .code1 false) c.exit
    | f => failHere s!"expected a crash of the server, got {f.describe}"

/--
Tests that a wait for a server's progress ends after its time limit passes: the wait for a version
that never reaches its line ends within two seconds after a limit of 50 ms.
-/
@[test]
def progressWaitEndsAtLimit : Test := do
  let seen ← Seen.new
  let ended ← IO.mkRef false
  let wait := try waitReached seen 1 0 finally ended.set true
  assertTrue (← finishesWithin 50 wait).isNone "the progress doesn't reach the line"
  let start ← IO.monoMsNow
  while !(← ended.get) && (← IO.monoMsNow) - start < 2000 do IO.sleep 10
  let endedInTime ← ended.get
  -- A report that the version reached the line ends a wait that doesn't end otherwise.
  seen.timeline.set #[{ time := 0, version := some 1, ranges := #[] }]
  assertTrue endedInTime "the wait's task ends"

/--
A Lean program that stands for a language server. It answers each request with {lit}`null`, and
after the first message it receives, it writes a notification of 256 KiB.
-/
def chattyServer : String := "import Lean.Data.Lsp.Communication
open Lean Lean.JsonRpc
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut first := true
  repeat
    let message ← stdin.readLspMessage
    if first then
      first := false
      let param := Json.mkObj [(\"message\", \"\".pushn 'x' 262144)]
      stdout.writeLspNotification { method := \"window/logMessage\", param }
    if let .request id .. := message then
      stdout.writeLspResponse { id, result := Json.null }
"

/--
Tests that the client takes a server's output off the pipe while it sends LSP edits: a server that
writes a notification of 256 KiB after the first of 2,155 LSP edits answers a request after them.
The notification waits in the client's inbox, and the times of arrival don't decrease.
-/
@[test]
def outputReadWhileWriting : Test := do
  if ← skipped then return
  let dir := scratchDir "." "fuzz-execute"
  IO.FS.createDirAll dir
  let program := dir / "chatty-server.lean"
  IO.FS.writeFile program chattyServer
  let process ← IO.Process.spawn
    { cmd := "lean", args := #["--run", program.toString], toStdioConfig := serverStdio }
  let client ← Client.start process (← IO.mkRef none)
  let server : Server := { nextId := ← IO.mkRef 1, stop := pure () }
  let doc : OpenDoc := { server, uri := "file:///forest.lean", version := ← IO.mkRef 1 }
  try
    let arrivals? ← finishesWithin 60000 <| ReaderT.run (r := client) do
      for _ in 0...2155 do doc.change { range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, newText := "x" }
      writeRequest ⟨.num (← server.freshId), "textDocument/hover", Json.null⟩
      let mut arrivals := #[]
      repeat
        let a ← readArrival
        arrivals := arrivals.push a
        if a.message matches .response .. then break
      return arrivals
    let some arrivals := arrivals? | failHere "the server answers the request within a minute"
    assertTrue (arrivals.any (·.message matches .notification "window/logMessage" _))
      "the notification is in the inbox"
    let times := arrivals.toList.map (·.time)
    assertTrue ((times.zip times.tail).all fun (a, b) => a ≤ b) "the times of arrival increase"
  finally
    process.kill
    discard process.wait

/--
Sends a request as {name}`requestJson` does to a process that answers it with an error response to
the request {name}`answerId`. The request's ID is {name}`requestId`.
-/
def errorResponse (requestId answerId : Nat) : IO Json := do
  let body := s!"\{\"jsonrpc\":\"2.0\",\"id\":{answerId},\"error\":\{\"code\":-32603,\
    \"message\":\"Moss is missing.\",\"data\":\{\"leaves\":3}}}"
  let process ← startProgram s!"error-response-{answerId}" (answerProgram (lspMessage body))
  let server : Server := { nextId := ← IO.mkRef requestId, stop := pure () }
  let doc : OpenDoc := { server, uri := "file:///forest.lean", version := ← IO.mkRef 1 }
  try
    (requestJson doc "textDocument/hover" Json.null).run
      (← Client.start process (← IO.mkRef none))
  finally
    process.kill
    discard process.wait

/--
Tests that the error responses of two servers compare by their code, message and data, without their
request IDs, and that an error response to another request is an error.
-/
@[test]
def errorsCompareByContent : Test := do
  if ← skipped then return
  result "two request IDs" do
    assertBEq (← errorResponse 3 3).compress (← errorResponse 7 7).compress
  result "an error response to another request" do
    assertThrowsIO (errorResponse 3 4)

/--
Sends {name}`edits` to a process that reads its standard input to its end, as
{name}`ExecState.sendEdits` does without a delay. The document's text is {name}`text`, with proof
states at {name}`sites`. The result is the text after the LSP edits and the first position that
they changed, with the nanoseconds between the starts of consecutive LSP edits.
-/
def sendBurst (text : String) (edits : Array Lsp.TextEdit) (sites : Array Lsp.Position) :
    IO ((String × String.Pos.Raw) × Array Nat) := do
  let process ← startProgram "draining-server" (answerProgram "")
  try
    let client ← Client.start process (← IO.mkRef none)
    let server : Server := { nextId := ← IO.mkRef 1, stop := pure () }
    let seen ← Seen.new
    seen.opened text 1
    let doc : OpenDoc := { server, uri := "file:///forest.lean", version := ← IO.mkRef 1 }
    let starts ← IO.mkRef #[]
    let printLine (line : String) : IO Unit := do
      if line.contains "sending LSP edit" then starts.modify (·.push (← IO.monoNanosNow))
    let w : Watchdog :=
      { limit := 60000, status := ← IO.mkRef (.running .opening), stops := ← IO.mkRef #[],
        seen := fun _ => seen }
    let inc : ExecServer := { server, client, seen }
    let s : ExecState := {
      cfg := { testConfig "burst" with verbose := true, printLine }
      run := { (default : Run) with delay := .ms 0, config.stallCheck := false }
      profile := manualProfile, watchdog := w, start := 0, inc, cold := inc
      coldVersion := ← IO.mkRef 0, withoutStallVerdict := ← IO.mkRef 0 }
    match ← (s.sendEdits doc text #[] edits .typing 1 sites).run with
    | .ok result =>
      let times ← starts.get
      return ((result.text, result.editPos), (times.zip (times.extract 1)).map fun (a, b) => b - a)
    | .error f => throw <| IO.userError f.describe
  finally
    process.kill
    discard process.wait

/--
A document of 20,000 lines, and 2,000 LSP edits that type one character each into its middle line.
-/
def largeBurst : String × Array Lsp.TextEdit :=
  let line := "Moss grows on the north side of the old oak trees at the edge."
  let text := "\n".intercalate (List.replicate 20000 line)
  let edits := (Array.range 2000).map fun k =>
    let pos : Lsp.Position := ⟨10000, k⟩
    { range := ⟨pos, pos⟩, newText := if k % 7 == 3 then " " else "x" }
  (text, edits)

/--
Tests that a burst of LSP edits on a large document gives the text after the edits and the first
position that the edits changed, and records the step of each LSP edit.
-/
@[test]
def burstResult : Test := do
  if ← skipped then return
  let (text, edits) := largeBurst
  let sites := (Array.range 50).map fun k => ⟨400 * k, 3⟩
  let ((current, editPos), gaps) ← sendBurst text edits sites
  assertTrue (current == edits.foldl applyTextEdit text) "the text after the edits"
  assertBEq ((FileMap.ofString text).lspPosToUtf8Pos ⟨10000, 0⟩) editPos
  assertBEq (edits.size - 1) gaps.size

/--
Tests that an error response to the shutdown request ends the shutdown at once as failed, with the
server's message. The server stays alive and keeps its standard output open.
-/
@[test]
def shutdownErrorFails : Test := do
  if ← skipped then return
  let body := "{\"jsonrpc\":\"2.0\",\"id\":5,\"error\":{\"code\":-32603,\
    \"message\":\"The roots are frozen.\"}}"
  let process ← startProgram "shutdown-error" (answerProgram (lspMessage body))
  try
    let start ← IO.monoMsNow
    let result ← Client.shutdown (← Client.start process (← IO.mkRef none)) (.num 5) 30000
    match result with
    | .failed e => assertTrue (e.contains "The roots are frozen.") e
    | r => failHere s!"expected a failed shutdown, got {repr r}"
    assertTrue ((← IO.monoMsNow) - start < 30000) "the shutdown ends before its deadline"
  finally
    process.kill
    discard process.wait
