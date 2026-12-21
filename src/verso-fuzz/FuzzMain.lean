/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Cli
import Std.Sync.Mutex
import VersoGen.Fuzz

set_option doc.verso true

open Lean Cli

open VersoGen.Edit VersoGen.Genre VersoGen.Server VersoGen.Fuzz

/-- The range that contains only 0, for {name}`Parsed.Flag.as!`. -/
instance : Inhabited (Std.Rcc Nat) := ⟨0...=0⟩

/-- Reads {lit}`<a>..<b>` with {lit}`<a>` at most {lit}`<b>`, a range that includes both ends. -/
instance : ParseableType (Std.Rcc Nat) where
  name := "Range"
  parse? s := do
    let [a, b] := s.splitOn ".." | none
    let lower : Nat ← ParseableType.parse? a
    let upper : Nat ← ParseableType.parse? b
    guard (lower ≤ upper)
    return lower...=upper

instance : ParseableType Delay where
  name := "Delay"
  parse? := Delay.parse?

/-- Reads {lit}`<size>:<weight>`, a size's name on the command line with its weight. -/
instance : ParseableType (SizeEntry × Nat) where
  name := "Size:Weight"
  parse? s := do
    let [name, weight] := s.splitOn ":" | none
    return (← SizeEntry.ofName? name, ← weight.toNat?)

/-- Shows a mix of sizes in its form on the command line. -/
def showSizes (sizes : List (SizeEntry × Nat)) : String :=
  ",".intercalate (sizes.map fun (e, w) => s!"{e.name}:{w}")

/-- Reads a genre profile's name, giving the genre profile. -/
instance : ParseableType GenreProfile where
  name := "GenreProfile"
  parse? := profile?

/-- The oracle that an injected fault is for. -/
inductive FaultOracle where
  | semantic
  | reuse
  | languageServer
  | stall
  | early
deriving Repr, Inhabited

/-- Reads {lit}`semantic`, {lit}`reuse`, {lit}`language-server`, {lit}`stall` or {lit}`early`. -/
instance : ParseableType FaultOracle where
  name := "FaultOracle"
  parse?
    | "semantic" => some .semantic
    | "reuse" => some .reuse
    | "language-server" => some .languageServer
    | "stall" => some .stall
    | "early" => some .early
    | _ => none

/--
The configuration parsed from the fuzzer's command line.
-/
structure FuzzCliConfig where
  /--
  How the generator creates fuzz runs from seeds. It is set by {lit}`--profiles`, {lit}`--sizes`,
  {lit}`--blocks`, {lit}`--parts`, {lit}`--edits`, {lit}`--proof-weight`, {lit}`--reorder-chance`
  and {lit}`--delays`.
  -/
  genConfig : GenConfig := {}
  /-- The seeds, if {lit}`--seeds` is given. Without it, the seeds start at 0 and have no end. -/
  seeds? : Option (Std.Rcc Nat) := none
  /-- The number of workers that execute fuzz runs at the same time, set by {lit}`-j`. -/
  workers : Nat := 1
  /-- The number of minutes after which fuzz runs don't start, set by {lit}`--minutes`. -/
  minutes? : Option Nat := none
  /-- Where failing fuzz runs are written, set by {lit}`--out`. -/
  out : System.FilePath := scratchDir "." "fuzz" / "runs"
  /-- Whether failing fuzz runs are shrunk, which is switched off by {lit}`--no-shrink`. -/
  shrink : Bool := true
  /-- The largest number of candidates executed by shrinking, set by {lit}`--shrink-attempts`. -/
  shrinkAttempts : Nat := 200
  /--
  The largest number of hover positions in each comparison, if {lit}`--hovers` is given. Without it,
  the number in a saved run's configuration is used.
  -/
  hovers? : Option Nat := none
  /--
  The largest number of positions in proofs at which the proof states are compared in each
  comparison, if {lit}`--proof-states` is given. Without it, the number in a saved run's
  configuration is used.
  -/
  proofStates? : Option Nat := none
  /--
  The limit for each wait on a language server in milliseconds, if {lit}`--time-limit` is given.
  Without it, the limit in a saved run's configuration is used.
  -/
  timeLimit? : Option Nat := none
  /--
  Whether intermediate states are left out of the comparisons, set by
  {lit}`--no-intermediate-states`. When it is false, the value in a saved run's configuration is
  used.
  -/
  noIntermediateStates : Bool := false
  /--
  Whether the language server checks are switched off, set by {lit}`--no-language-server-checks`.
  When it is false, the value in a saved run's configuration is used.
  -/
  noLanguageServerChecks : Bool := false
  /--
  Whether the stall oracle is switched off, set by {lit}`--no-stall-check`. When it is false, the
  value in a saved run's configuration is used.
  -/
  noStallCheck : Bool := false
  /--
  Whether the requests right after edit sequences are switched off, set by
  {lit}`--no-early-requests`. When it is false, the value in a saved run's configuration is used.
  -/
  noEarlyRequests : Bool := false
  /--
  The least interval between the sends of two requests at positions, in milliseconds for each
  million bytes of the document, if {lit}`--request-interval-per-mb` is given. Without it, the value
  in a saved run's configuration is used.
  -/
  requestIntervalPerMB? : Option Nat := none
  /-- The file to which the durations of compared states are appended, set by {lit}`--durations`. -/
  durations? : Option System.FilePath := none
  /-- The fault to inject, given by its oracle in {lit}`--inject-fault`. -/
  injectedFault : Option FaultOracle := none
  /-- The semantic fault's text, set by {lit}`--fault-text`. -/
  faultText : String := InjectedFault.defaultText
  /-- The milliseconds of the stall fault, set by {lit}`--fault-ms`. -/
  faultMs : Nat := 5000
  /-- Whether each step of each execution is printed, set by {lit}`--verbose`. -/
  verbose : Bool := false

/--
Gives the configuration of a fuzz run from {name}`base` and the values given on the command line.
The base is the default configuration for fuzz runs from seeds, and a saved run's configuration for
the {lit}`replay` and {lit}`shrink` commands.
-/
def FuzzCliConfig.runConfig (o : FuzzCliConfig) (base : Run.Config) : Run.Config :=
  { base with
    hovers := o.hovers?.getD base.hovers
    proofStates := o.proofStates?.getD base.proofStates
    timeLimit := o.timeLimit?.getD base.timeLimit
    intermediateStates := if o.noIntermediateStates then .none else base.intermediateStates
    languageServerChecks := base.languageServerChecks && !o.noLanguageServerChecks
    stallCheck := base.stallCheck && !o.noStallCheck
    earlyRequests := base.earlyRequests && !o.noEarlyRequests
    requestIntervalPerMB := o.requestIntervalPerMB?.getD base.requestIntervalPerMB }

/-- The counts of the fuzz runs executed by the workers. -/
structure Totals where
  executed : Nat := 0
  failed : Nat := 0
  /-- The total time spent by the workers executing fuzz runs, in milliseconds. -/
  executionMs : Nat := 0
  /-- The size, outcome and time of each fuzz run. -/
  records : Array RunRecord := #[]

def Totals.describe (t : Totals) : String := s!"{t.executed} fuzz runs executed, {t.failed} failed"

/-- One of the fuzzer's workers, which executes fuzz runs one after another. -/
structure Worker where
  /-- The worker's number, counted from 0. -/
  index : Nat
  /-- The text that starts each line printed by the worker. -/
  linePrefix : String
  /-- The totals of all workers. Its lock also keeps the lines printed by workers from mixing. -/
  shared : Std.Mutex Totals

/-- Prints a line and flushes standard output, so that logs show it at once. -/
def printLine (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- Starts each line of a text with the worker's prefix. -/
def Worker.prefixLines (w : Worker) (text : String) : String :=
  w.linePrefix ++ text.replace "\n" ("\n" ++ w.linePrefix)

/--
Prints the lines of a text as the worker's output, with a lock to ensure that no other workers are
printing simultaneously.
-/
def Worker.say (w : Worker) (text : String) : IO Unit :=
  w.shared.atomically (printLine (w.prefixLines text))

/--
The workers of a configuration. With more than one, each line printed by a worker starts with
{lit}`worker i: `, where {lit}`i` is the worker's number.
-/
def FuzzCliConfig.newWorkers (o : FuzzCliConfig) : IO (Array Worker) := do
  let shared ← Std.Mutex.new {}
  return (Array.range o.workers).map fun index =>
    { index, shared, linePrefix := if o.workers > 1 then s!"worker {index}: " else "" }

/--
The configuration for the worker's executions of fuzz runs. The document's file name contains the
process ID and the worker's number.
-/
def FuzzCliConfig.toConfig (o : FuzzCliConfig) (w : Worker) : IO Config := do
  let injectedFault := o.injectedFault.map fun
    | .semantic => .semantic o.faultText
    | .reuse => .reuse
    | .languageServer => .languageServer
    | .stall => .stall o.faultMs
    | .early => .early
  return {
    docPath := scratchDir "." "fuzz" / s!"fuzz_{← IO.Process.getPID}_{w.index}.lean"
    injectedFault, verbose := o.verbose, printLine := w.say, durations? := o.durations?
  }

/-- The minimum time for a shrink with {lit}`--minutes`, in milliseconds. -/
def shrinkFloor : Nat := 10 * 60000

/--
The time on the monotonic clock, in milliseconds, after which shrinking doesn't start a candidate:
the end of the {lit}`--minutes` budget that started at {name}`start`, but at least
{name}`shrinkFloor` from now. Without {lit}`--minutes`, there is none.
-/
def shrinkDeadline? (o : FuzzCliConfig) (start : Nat) : IO (Option Nat) := do
  let now ← IO.monoMsNow
  return o.minutes?.map fun m => Nat.max (start + m * 60000) (now + shrinkFloor)

/-- Writes a text file, creating its directory. -/
def writeText (file : System.FilePath) (text : String) : IO Unit := do
  if let some dir := file.parent then IO.FS.createDirAll dir
  IO.FS.writeFile file text

/--
Writes the JSON form of a failure to {lit}`<filePrefix>failure.json` in {name}`dir`. For a semantic
failure, it also writes the state's text and, if there is one, the cold server's text.
-/
def writeFailureFiles (dir : System.FilePath) (filePrefix : String) (f : Failure) : IO Unit := do
  let stateFile? := f.stateFile? filePrefix
  let coldStateFile? := f.coldStateFile? filePrefix
  let fields := [("summary", toJson f.summary)] ++
    (stateFile?.map (("stateFile", toJson ·))).toList ++
    (coldStateFile?.map (("coldStateFile", toJson ·))).toList ++ [("failure", toJson f)]
  saveJson (Json.mkObj fields) (dir / s!"{filePrefix}failure.json")
  if let (some file, .semantic (text := text) ..) := (stateFile?, f) then
    writeText (dir / file) text
  if let (some file, .semantic (coldText? := some coldText) ..) := (coldStateFile?, f) then
    writeText (dir / file) coldText

/--
Writes a failure's report to {lit}`failure.txt` in {name}`dir`, and the files of
{name}`writeFailureFiles` and {name}`writeStderrFiles`.
-/
def writeFailure (cfg : Config) (dir : System.FilePath) (f : Failure) : IO Unit := do
  writeText (dir / "failure.txt") (f.describe ++ "\n")
  writeFailureFiles dir "" f
  writeStderrFiles cfg dir ""

/--
Says whether the shrunk fuzz run {name}`run` failed in the same way as {name}`failure` when it was
executed again, given the failure {name}`replayed?` of that execution.
-/
def describeReplay (failure : Failure) (run : Run) (replayed? : Option Failure) : IO String := do
  match replayed? with
  | none => return "When it was executed again, the shrunk fuzz run did not reproduce the failure."
  | some f =>
    if (← sameFailure failure (fun _ => pure (some f)) run).isSome then
      return "When it was executed again, the shrunk fuzz run reproduced the failure."
    else
      return s!"When it was executed again, the shrunk fuzz run reproduced as another failure: \
        {f.summary}"

/--
Shrinks a failing fuzz run and writes the result to {name}`dir`: the shrunk fuzz run to
{lit}`shrunk.json`, its edit script to {lit}`shrunk-script.json`, and its failure and the kept
shrink steps to {lit}`shrunk.txt`. The failure and the servers' standard error are those of the
last execution of the shrunk fuzz run that failed in the same way. The shrunk fuzz run is executed
once more, and {lit}`shrunk.txt` says whether it failed in the same way. When the failure doesn't
reproduce, only {lit}`shrunk.txt` is written. When it reproduces as another failure, the fuzz run
isn't shrunk, and the files describe the other failure.
-/
def shrinkFailure (o : FuzzCliConfig) (cfg : Config) (w : Worker) (run : Run) (failure : Failure)
    (dir : System.FilePath) (deadline? : Option Nat) : IO Unit := do
  w.say "  reproducing"
  let some reproduced ← execute cfg run
    | w.say "  did not reproduce, so it is not shrunk"
      writeText (dir / "shrunk.txt") "The failure did not reproduce.\n"
      return
  if (← sameFailure failure (fun _ => pure (some reproduced)) run).isNone then
    w.say s!"  reproduced as another failure ({reproduced.summary}), so it is not shrunk"
    writeText (dir / "shrunk.txt") s!"The failure reproduced as:\n{reproduced.describe "shrunk-"}\n"
    writeFailureFiles dir "shrunk-" reproduced
    writeStderrFiles cfg dir "shrunk-"
    return
  -- The failure of the last execution that failed in the same way. The files with the servers'
  -- standard error during that execution are written when it ends.
  let kept ← IO.mkRef reproduced
  writeStderrFiles cfg dir "shrunk-"
  let stillFailsAt? (r : Run) : IO (Option FailingSequence) := do
    let t0 ← IO.monoMsNow
    let failed ← execute cfg r
    let sequence? ← sameFailure failure (fun _ => pure failed) r
    if let (some _, some f) := (sequence?, failed) then
      kept.set f
      writeStderrFiles cfg dir "shrunk-"
    let outcome :=
      if sequence?.isSome then "fails in the same way"
      else "is approved by every oracle or fails in another way"
    w.say s!"  candidate with {r.script.edits.size} edits, {r.script.base.nodeCount} nodes: \
      {outcome} ({(← IO.monoMsNow) - t0} ms)"
    return sequence?
  let stop : IO Bool := do
    match deadline? with
    | some d => return (← IO.monoMsNow) ≥ d
    | none => return false
  let failedAt : FailingSequence := { number := failure.sequence }
  let result ← VersoGen.Fuzz.shrink stillFailsAt? run failedAt o.shrinkAttempts stop
  saveJson result.run (dir / "shrunk.json")
  result.run.saveScript (dir / "shrunk-script.json")
  let shrunkFailure ← kept.get
  writeFailureFiles dir "shrunk-" shrunkFailure
  let replay ← describeReplay failure result.run (← execute cfg result.run)
  let errors := if result.errors.isEmpty then ""
    else s!"\nshrinker errors:\n{"\n".intercalate (result.errors.toList.map ("  " ++ ·))}\n"
  let cut := if result.cutShort then "shrinking was cut short by the time budget\n" else ""
  if result.cutShort then w.say "  shrinking was cut short by the time budget"
  writeText (dir / "shrunk.txt") <|
    s!"{cut}{result.attempts} candidates executed, {result.steps.size} steps kept\n\
      edits {result.run.script.edits.size}, base nodes {result.run.script.base.nodeCount}, \
      delay {result.run.delay.describe}\n\n\
      {shrunkFailure.describe "shrunk-"}\n\n{replay}\n\n\
      steps:\n{"\n".intercalate (result.steps.toList.map ("  " ++ ·))}\n" ++ errors
  w.say s!"  shrunk to {result.run.script.edits.size} edits and \
    {result.run.script.base.nodeCount} base nodes in {result.attempts} candidates: \
    {dir / "shrunk-script.json"}"
  w.say s!"  {replay}"

/--
Removes a directory of the fuzzer's files, if it exists, so that none of them is left over. A
symbolic link at {name}`dir` is removed as a link, and the files that it points to stay.
-/
def removeDir (dir : System.FilePath) : IO Unit := do
  match ← dir.symlinkMetadata.toBaseIO with
  | .ok { type := .dir, .. } => IO.FS.removeDirAll dir
  | .ok _ => IO.FS.removeFile dir
  | .error (.noFileOrDirectory ..) => pure ()
  | .error e => throw e

/--
Saves a failing fuzz run to {lit}`run.json` in {name}`dir`, its edit script to {lit}`script.json`
and its failure, and shrinks it unless {lit}`--no-shrink` is given. The files replace those of an
earlier failure in {name}`dir`.
-/
def recordFailure (o : FuzzCliConfig) (cfg : Config) (w : Worker) (run : Run) (failure : Failure)
    (dir : System.FilePath) (deadline? : Option Nat) : IO Unit := do
  removeDir dir
  saveJson run (dir / "run.json")
  run.saveScript (dir / "script.json")
  writeFailure cfg dir failure
  w.say s!"  {failure.describe.replace "\n" "\n  "}"
  if o.shrink then shrinkFailure o cfg w run failure dir deadline?

/--
Takes the next fuzz run from the queue and executes it, until the queue is empty or the
{lit}`--minutes` budget that started at {name}`start` has ended. An error in the execution of a fuzz
run counts as a failure of that fuzz run.
-/
def fuzzWorker (o : FuzzCliConfig) (queue : SeedQueue) (start : Nat) (w : Worker) : IO Unit := do
  let cfg ← o.toConfig w
  let isOpen : IO Bool := do
    match o.minutes? with
    | some m => return (← IO.monoMsNow) - start < m * 60000
    | none => return true
  repeat
    let some seed ← queue.take? isOpen | break
    let t0 ← IO.monoMsNow
    -- The size of the fuzz run once it is generated, also when its execution ends with an error
    let size ← IO.mkRef (none : Option String)
    let executed : Except IO.Error (Run × Executed) ← try
        let (run, outOfFuel) ← IO.ofExcept (Run.ofSeed o.genConfig seed (o.runConfig {}))
        size.set run.size?
        let warnings := outOfFuel.warnings seed
        unless warnings.isEmpty do
          w.shared.atomically do
            for warning in warnings do
              IO.eprintln s!"{w.linePrefix}warning: {warning}"
        pure (.ok (run, ← executeCounted cfg run))
      catch e => pure (.error e)
    let ms := (← IO.monoMsNow) - t0
    let size? ← size.get
    let (outcome, failed) := match executed with
      | .ok (run, executed) =>
        let lspEdits := match run.script.replay with
          | .ok r => r.sequences.foldl (fun n (seq : Array Lsp.TextEdit) => n + seq.size) 0
          | .error _ => 0
        let unjudged := match executed.withoutStallVerdict with
          | 0 => ""
          | n => s!", {n} states without a stall verdict"
        let failed := executed.failure?.isSome
        (s!"{run.describe} ({lspEdits} LSP edits{unjudged}): {if failed then "FAILED" else "ok"}",
          failed)
      | .error e => (s!"FAILED with an error ({e})", true)
    w.shared.atomically do
      modify fun t => { t with
        executed := t.executed + 1, failed := t.failed + (if failed then 1 else 0),
        executionMs := t.executionMs + ms, records := t.records.push { size?, failed, ms } }
      let t ← get
      printLine s!"{w.linePrefix}seed {seed}: {outcome} in {ms} ms; {t.describe}"
    if let .ok (run, { failure? := some f, .. }) := executed then
      try recordFailure o cfg w run f (o.out / s!"seed-{seed}") (← shrinkDeadline? o start)
      catch e => w.say s!"  recording the failure failed: {e}"

/--
Executes the fuzz run of each seed from the configuration. Returns the number of fuzz runs that
failed plus the number of workers that stopped with an error.
-/
def fuzz (o : FuzzCliConfig) : IO Nat := do
  let start ← IO.monoMsNow
  let queue ← SeedQueue.new (o.seeds?.elim 0 (·.lower)) (o.seeds?.map (·.upper))
  let workers ← o.newWorkers
  let tasks ← workers.mapM fun w => IO.asTask (prio := .dedicated) do
    try fuzzWorker o queue start w; return true
    catch e =>
      try w.say s!"stopped by an error: {e}" catch _ => pure ()
      return false
  let mut stopped := #[]
  for task in tasks, w in workers do
    unless (← IO.wait task) matches .ok true do stopped := stopped.push w.index
  let some w := workers[0]? | return stopped.size
  let t ← w.shared.atomically get
  let tenths := if t.executionMs == 0 then 0 else t.executed * 600000 / t.executionMs
  let stoppedText := if stopped.isEmpty then ""
    else s!"; workers {", ".intercalate (stopped.toList.map toString)} stopped with an error"
  for line in sizeSummary (o.genConfig.sizes.map (·.1.name)) t.records do printLine line
  printLine s!"{t.describe}; {tenths / 10}.{tenths % 10} fuzz runs per minute in an average \
    worker, {(← IO.monoMsNow) - start} ms in total{stoppedText}"
  return t.failed + stopped.size

/-- Shows a range in its form on the command line, {lit}`<a>..<b>`. -/
def cliRange (r : Std.Rcc Nat) : String := s!"{r.lower}..{r.upper}"

/--
Reads the configuration from the flags that every command has, which are the flags of the
{lit}`replay` command.
-/
def FuzzCliConfig.ofParsed (p : Parsed) : FuzzCliConfig where
  hovers? := (p.flag? "hovers").map (·.as! Nat)
  proofStates? := (p.flag? "proof-states").map (·.as! Nat)
  noIntermediateStates := p.hasFlag "no-intermediate-states"
  noLanguageServerChecks := p.hasFlag "no-language-server-checks"
  noStallCheck := p.hasFlag "no-stall-check"
  noEarlyRequests := p.hasFlag "no-early-requests"
  requestIntervalPerMB? := (p.flag? "request-interval-per-mb").map (·.as! Nat)
  durations? := (p.flag? "durations").map fun f => ⟨f.as! String⟩
  timeLimit? := (p.flag? "time-limit").map (·.as! Nat)
  verbose := p.hasFlag "verbose"
  injectedFault := (p.flag? "inject-fault").map (·.as! FaultOracle)
  faultText := (p.flag? "fault-text").elim InjectedFault.defaultText (·.as! String)
  faultMs := (p.flag? "fault-ms").elim ({} : FuzzCliConfig).faultMs (·.as! Nat)

/-- Reads the configuration from the flags of the {lit}`shrink` command. -/
def FuzzCliConfig.ofShrinkCommand (p : Parsed) : FuzzCliConfig :=
  { ofParsed p with
    out := ⟨p.flag! "out" |>.as! String⟩
    shrinkAttempts := p.flag! "shrink-attempts" |>.as! Nat
    minutes? := (p.flag? "minutes").map (·.as! Nat) }

/--
Reads the configuration from the flags of the {lit}`run` command. The result is an error when there
are no workers, no genre profiles, no size with a weight or no delays. The ranges of
{lit}`--blocks`, {lit}`--parts` and {lit}`--edits` replace those of every size.
-/
def FuzzCliConfig.ofRunCommand (p : Parsed) : Except String FuzzCliConfig := do
  let workers := p.flag! "jobs" |>.as! Nat
  let profiles := (p.flag! "profiles" |>.as! (Array GenreProfile)).toList.map (·.name)
  let range (flag : String) := (p.flag? flag).map (·.as! (Std.Rcc Nat))
  let sizes := (p.flag! "sizes" |>.as! (Array (SizeEntry × Nat))).toList.map fun (e, w) =>
    ({ e with
        topLevelBlocks := (range "blocks").getD e.topLevelBlocks
        parts := (range "parts").getD e.parts
        edits := (range "edits").getD e.edits }, w)
  let delays := (p.flag! "delays" |>.as! (Array Delay)).toList
  if workers == 0 then throw "-j needs at least one worker"
  if profiles_ne_nil : profiles = [] then throw "--profiles needs at least one genre profile" else
  if hempty : (SizeEntry.weighted sizes).isEmpty then
    throw "--sizes needs at least one size with a weight above 0"
  else
  if delays_ne_nil : delays = [] then throw "--delays needs at least one delay" else
  return { ofShrinkCommand p with
    seeds? := (p.flag? "seeds").map (·.as! (Std.Rcc Nat))
    workers
    shrink := !p.hasFlag "no-shrink"
    genConfig := {
      profiles, profiles_ne_nil, sizes
      sizes_weighted := fun h => hempty (List.isEmpty_iff.2 h)
      proofWeight := p.flag! "proof-weight" |>.as! (Std.Rcc Nat)
      reorderChance := p.flag! "reorder-chance" |>.as! Nat
      delays, delays_ne_nil } }

/-- Reads a saved run, with its configuration changed by the command line. -/
def loadRun (o : FuzzCliConfig) (file : System.FilePath) : IO Run := do
  let run ← Run.load file
  return { run with config := o.runConfig run.config }

def runFuzz (p : Parsed) : IO UInt32 := do
  match FuzzCliConfig.ofRunCommand p with
  | .error e => p.printError e; return 1
  | .ok o => return if (← fuzz o) == 0 then 0 else 1

def runReplay (p : Parsed) : IO UInt32 := do
  let o := FuzzCliConfig.ofParsed p
  let run ← loadRun o (p.positionalArg! "file" |>.as! String)
  let some w := (← o.newWorkers)[0]? | return 2
  let cfg ← o.toConfig w
  let executed ← executeCounted cfg run
  if executed.withoutStallVerdict != 0 then
    printLine s!"{executed.withoutStallVerdict} states without a stall verdict"
  match executed.failure? with
  | none => printLine s!"{run.describe}: ok"; return 0
  | some f =>
    printLine f.describe
    if let some out := p.flag? "out" then writeFailure cfg (out.as! String) f
    return 1

/-- Whether the file {name}`file` is in the directory {name}`dir`, at any depth. -/
def isInDir (file dir : System.FilePath) : IO Bool := do
  unless ← dir.pathExists do return false
  let dir := (← IO.FS.realPath dir).components
  let file := (← IO.FS.realPath file).components
  return file.length > dir.length && file.take dir.length == dir

/--
Shrinks the fuzz run in the file given on the command line and writes the result to
{lit}`<out>/shrunk/`. A file in that directory is refused, since the shrink replaces the directory.
-/
def runShrink (p : Parsed) : IO UInt32 := do
  let o := FuzzCliConfig.ofShrinkCommand p
  let start ← IO.monoMsNow
  let file : System.FilePath := p.positionalArg! "file" |>.as! String
  let run ← loadRun o file
  let dir := o.out / "shrunk"
  if ← isInDir file dir then
    p.printError s!"{file} is in {dir}, which the shrink replaces. Copy the file to another \
      directory or give another directory with --out."
    return 1
  let some w := (← o.newWorkers)[0]? | return 2
  let cfg ← o.toConfig w
  match ← execute cfg run with
  | none => printLine s!"{run.describe}: ok, so there is nothing to shrink"; return 0
  | some f =>
    printLine f.describe
    removeDir dir
    shrinkFailure o cfg w run f dir (← shrinkDeadline? o start)
    return 1

def hoversHelp : String :=
  "The largest number of hover positions in each comparison with a cold elaboration."

def proofStatesHelp : String :=
  "The largest number of positions in proofs at which the proof states are compared in each \
    comparison with a cold elaboration."

def noIntermediateStatesHelp : String :=
  "Compare with a cold elaboration only at the end of each edit sequence."

def noLanguageServerChecksHelp : String :=
  "Switch the language server oracle off."

def noStallCheckHelp : String :=
  "Switch the stall oracle off."

def noEarlyRequestsHelp : String :=
  "Don't send requests right after the last LSP edit of an edit sequence."

def requestIntervalHelp : String :=
  "The least interval between the sends of two requests at positions, such as hovers and \
    highlights, in milliseconds for each million bytes of the document."

def durationsHelp : String :=
  "Append the durations of each state compared with a cold elaboration to this file, one line of \
    JSON for each state."

def timeLimitHelp : String :=
  "The limit for each request to a language server and each wait on it, in milliseconds."

def verboseHelp : String :=
  "Print each step of each execution, with the milliseconds since the execution started."

def injectFaultHelp : String :=
  "Inject a fault for the oracle semantic, reuse, language-server, stall or early, to test the \
    fuzzer."

def faultTextHelp : String :=
  "The text that is appended with the semantic fault, by default a sentence of lorem ipsum."

def faultMsHelp : String :=
  "The milliseconds for which the stall fault keeps the re-elaborating server suspended after each \
    LSP edit that gives a compared state; 5000 by default."

def shrinkAttemptsHelp : String :=
  "The largest number of candidates to execute in a shrink."

def runCmd : Cmd := `[Cli|
  run VIA runFuzz;
  "Executes the fuzz run of each seed and writes each failing fuzz run, shrunk unless --no-shrink \
    is given, to <out>/seed-<n>/."

  FLAGS:
    seeds : Std.Rcc Nat;            "The seeds, as <a>..<b> with both ends included; by \
                                      default, every seed from 0."
    j, jobs : Nat;                  "The number of workers that execute fuzz runs at the same \
                                      time."
    minutes : Nat;                  "Don't start a fuzz run after this many minutes; a shrink \
                                      gets at least 10 minutes."
    profiles : Array GenreProfile;  "The genre profiles to choose from, separated by commas."
    sizes : Array (SizeEntry × Nat); "The sizes of documents to choose from, as <size>:<weight> \
                                      separated by commas. A size is chosen with a chance of its \
                                      weight divided by the sum of the weights. The sizes are \
                                      small, medium and very-large; see the README for their \
                                      ranges."
    blocks : Std.Rcc Nat;           "The range <a>..<b> of the number of top-level blocks, in \
                                      place of the range of every size."
    parts : Std.Rcc Nat;            "The range <a>..<b> of the number of sub-parts, at any depth, \
                                      in place of the range of every size."
    edits : Std.Rcc Nat;            "The range <a>..<b> of the number of edits wanted, in place of \
                                      the range of every size. A script has at most this many \
                                      edits, and exactly as many unless the document runs out of \
                                      nodes that take an edit."
    "proof-weight" : Std.Rcc Nat;   "The range <a>..<b> of the milliseconds that each generated \
                                      proof sleeps."
    "reorder-chance" : Nat;         "The chance, in percent, that each edit sends its replacements \
                                      in a random order that gives the same text."
    delays : Array Delay;           "The delays to choose from, separated by commas: milliseconds \
                                      between LSP edits, or wait for each LSP edit's diagnostics."
    hovers : Nat;                   hoversHelp
    "proof-states" : Nat;           proofStatesHelp
    "no-intermediate-states";       noIntermediateStatesHelp
    "no-language-server-checks";    noLanguageServerChecksHelp
    "no-stall-check";               noStallCheckHelp
    "no-early-requests";            noEarlyRequestsHelp
    "request-interval-per-mb" : Nat; requestIntervalHelp
    durations : String;             durationsHelp
    "time-limit" : Nat;             timeLimitHelp
    out : String;                   "The directory that failing fuzz runs are written to."
    "no-shrink";                    "Don't shrink failing fuzz runs."
    "shrink-attempts" : Nat;        shrinkAttemptsHelp
    verbose;                        verboseHelp
    "inject-fault" : FaultOracle;   injectFaultHelp
    "fault-text" : String;          faultTextHelp
    "fault-ms" : Nat;               faultMsHelp

  EXTENSIONS:
    defaultValues! #[
      ("jobs", "1"),
      ("profiles", ",".intercalate ({} : GenConfig).profiles),
      ("sizes", showSizes ({} : GenConfig).sizes),
      ("proof-weight", cliRange ({} : GenConfig).proofWeight),
      ("reorder-chance", toString ({} : GenConfig).reorderChance),
      ("delays", ",".intercalate (({} : GenConfig).delays.map (·.describe))),
      ("hovers", toString ({} : Run.Config).hovers),
      ("proof-states", toString ({} : Run.Config).proofStates),
      ("request-interval-per-mb", toString ({} : Run.Config).requestIntervalPerMB),
      ("time-limit", toString ({} : Run.Config).timeLimit),
      ("out", toString ({} : FuzzCliConfig).out),
      ("shrink-attempts", toString ({} : FuzzCliConfig).shrinkAttempts)]
]

def replayCmd : Cmd := `[Cli|
  replay VIA runReplay;
  "Executes the fuzz run in <file>, a saved run or an edit script, and prints its failure."

  FLAGS:
    hovers : Nat;                   hoversHelp
    "proof-states" : Nat;           proofStatesHelp
    "no-intermediate-states";       noIntermediateStatesHelp
    "no-language-server-checks";    noLanguageServerChecksHelp
    "no-stall-check";               noStallCheckHelp
    "no-early-requests";            noEarlyRequestsHelp
    "request-interval-per-mb" : Nat; requestIntervalHelp
    durations : String;             durationsHelp
    "time-limit" : Nat;             timeLimitHelp
    verbose;                        verboseHelp
    "inject-fault" : FaultOracle;   injectFaultHelp
    "fault-text" : String;          faultTextHelp
    "fault-ms" : Nat;               faultMsHelp
    out : String;                   "The directory that the failure's report is written to, if \
                                      the fuzz run fails."

  ARGS:
    file : String;                  "The saved run or edit script."
]

def shrinkCmd : Cmd := `[Cli|
  shrink VIA runShrink;
  "Shrinks the failing fuzz run in <file>, a saved run or an edit script, and writes the result to \
    <out>/shrunk/."

  FLAGS:
    hovers : Nat;                   hoversHelp
    "proof-states" : Nat;           proofStatesHelp
    "no-intermediate-states";       noIntermediateStatesHelp
    "no-language-server-checks";    noLanguageServerChecksHelp
    "no-stall-check";               noStallCheckHelp
    "no-early-requests";            noEarlyRequestsHelp
    "request-interval-per-mb" : Nat; requestIntervalHelp
    durations : String;             durationsHelp
    "time-limit" : Nat;             timeLimitHelp
    out : String;                   "The directory in which shrunk/ is written."
    "shrink-attempts" : Nat;        shrinkAttemptsHelp
    minutes : Nat;                  "Don't start a candidate after this many minutes, or after \
                                      10 if the number is smaller."
    verbose;                        verboseHelp
    "inject-fault" : FaultOracle;   injectFaultHelp
    "fault-text" : String;          faultTextHelp
    "fault-ms" : Nat;               faultMsHelp

  ARGS:
    file : String;                  "The saved run or edit script."

  EXTENSIONS:
    defaultValues! #[
      ("out", toString ({} : FuzzCliConfig).out),
      ("shrink-attempts", toString ({} : FuzzCliConfig).shrinkAttempts)]
]

/-- Prints the command's help and returns 1, for a command line without a subcommand. -/
def printHelp (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 1

def fuzzCmd : Cmd := `[Cli|
  "verso-internal-fuzz" VIA printHelp;
  "Tests Verso in the Lean language server with generated documents and edits. It must be \
    started in the repository root, and it doesn't run on Windows."

  SUBCOMMANDS:
    runCmd;
    replayCmd;
    shrinkCmd
]

/--
Parses the command line and runs the command. An invalid command line gives the exit code 1,
{lit}`--help` 0, and otherwise the command gives the exit code. On Windows, every command line
except {lit}`--help` gives the exit code 1.
-/
public def main (args : List String) : IO UInt32 := do
  if let some reason ← unsupportedHere? then
    unless args.contains "--help" do
      IO.eprintln reason
      return 1
  fuzzCmd.validate args
