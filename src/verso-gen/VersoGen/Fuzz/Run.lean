/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Script
public import Std.Sync.Mutex

set_option doc.verso true

/-!
Fuzz runs, their generation from seeds, and their files.
-/

namespace VersoGen.Fuzz

open Lean Plausible

open VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre VersoGen.Random VersoGen.TextEdit

/-- How long to wait after each LSP edit of an edit sequence, before sending the next one. -/
public inductive Delay where
  /-- A fixed time, in milliseconds. With zero, the next LSP edit is sent at once. -/
  | ms (n : Nat)
  /-- Until the server has published the diagnostics of the current version. -/
  | waitForDiagnostics
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- Describes a delay in the form accepted by the command line. -/
public def Delay.describe : Delay → String
  | .ms n => s!"{n}ms"
  | .waitForDiagnostics => "wait"

/--
Reads a delay from the command line: a number of milliseconds, with or without the suffix {lit}`ms`,
or {lit}`wait`.
-/
public def Delay.parse? (s : String) : Option Delay :=
  if s == "wait" then some .waitForDiagnostics
  else (s.dropSuffix "ms").toNat?.map .ms

/--
Which intermediate states a fuzz run compares with cold elaborations. An intermediate state is the
state of the re-elaborating server after an LSP edit that isn't the last of its edit sequence.
-/
public inductive IntermediateStates where
  /-- The fuzz run doesn't compare intermediate states. -/
  | none
  /--
  The fuzz run compares the intermediate states of the edit sequences split with the splitting
  strategy {name}`SplitStrategy.typo`.
  -/
  | typo
  /--
  The fuzz run compares the intermediate states of the edit sequences split with
  {name}`SplitStrategy.typo`. When the fuzz run's delay is {name}`Delay.waitForDiagnostics`, it
  compares the intermediate states of every edit sequence.
  -/
  | all
deriving ToJson, FromJson, DecidableEq, Repr, Inhabited

/-- The configuration that is saved with a fuzz run. -/
public structure Run.Config where
  /-- The largest number of hover positions requested by each comparison with a cold elaboration. -/
  hovers : Nat := 8
  /--
  The largest number of positions in proofs at which the proof states are requested by each
  comparison with a cold elaboration.
  -/
  proofStates : Nat := 8
  /-- Which intermediate states the semantic oracle compares. -/
  intermediateStates : IntermediateStates := .all
  /--
  Whether the responses to LSP requests are checked against the surface document after each edit
  sequence.
  -/
  languageServerChecks : Bool := true
  /-- The watchdog's limit for each wait on a server, in milliseconds. -/
  timeLimit : Nat := 120000
  /--
  Whether the stall oracle compares the time that the re-elaborating server takes for each compared
  state with the time of its cold elaboration.
  -/
  stallCheck : Bool := true
  /--
  Whether the fuzz run sends its requests right after the last LSP edit of some edit sequences, as
  {lit}`Run.sendsEarly` chooses them, and compares their responses with those once the state is
  processed.
  -/
  earlyRequests : Bool := true
  /--
  The least interval between the sends of two requests at positions, in milliseconds for each
  million bytes of the document's text. The requests at positions are those for hovers, go to
  definition, highlights and proof states.
  -/
  requestIntervalPerMB : Nat := 200
deriving ToJson, BEq, Repr, Inhabited

/--
Reads a fuzz run's configuration. A configuration without the field {lit}`stallCheck` or
{lit}`earlyRequests`, as saved before the stall oracle and the early requests existed, has them
switched on. A configuration without the field {lit}`requestIntervalPerMB` has the default interval.
-/
public instance : FromJson Run.Config where
  fromJson? j := do
    -- The Boolean field `field`, or true when it is absent
    let onUnlessGiven (field : String) : Except String Bool :=
      match j.getObjVal? field with
      | .ok v => fromJson? v
      | .error _ => pure true
    return {
      hovers := ← j.getObjValAs? Nat "hovers"
      proofStates := ← j.getObjValAs? Nat "proofStates"
      intermediateStates := ← j.getObjValAs? IntermediateStates "intermediateStates"
      languageServerChecks := ← j.getObjValAs? Bool "languageServerChecks"
      timeLimit := ← j.getObjValAs? Nat "timeLimit"
      stallCheck := ← onUnlessGiven "stallCheck"
      earlyRequests := ← onUnlessGiven "earlyRequests"
      requestIntervalPerMB := ← match j.getObjVal? "requestIntervalPerMB" with
        | .ok v => fromJson? v
        | .error _ => pure ({} : Run.Config).requestIntervalPerMB }

/--
A size of fuzz runs' documents: the ranges from which a fuzz run's numbers are chosen, the
generator's sizes, and how much a fuzz run of such a document checks. Ranges include both ends.
-/
public structure SizeEntry where
  /-- The name of the size, on the command line and in the summary of the {lit}`run` command. -/
  name : String
  /-- The range of the number of top-level blocks of a fuzz run's document. -/
  topLevelBlocks : Std.Rcc Nat
  /-- The range of the number of parts below a fuzz run's document, at any depth. -/
  parts : Std.Rcc Nat
  /--
  The generator's sizes, with the numbers of children of containers. The fuzz run's numbers of
  top-level blocks and parts replace theirs.
  -/
  sizes : Sizes
  /--
  The range of the number of surface document edits wanted for a fuzz run's document. The edit
  script has at most this many edits, and exactly as many unless the document runs out of nodes that
  take an edit.
  -/
  edits : Std.Rcc Nat := 1...=6
  /-- Whether the semantic oracle may compare intermediate states. -/
  intermediateStates : Bool := true
  /--
  Whether a fuzz run gets a delay other than {name}`Delay.waitForDiagnostics`, if there is one.
  -/
  avoidWait : Bool := false
  /-- The smallest time limit for each wait on a server, in milliseconds. -/
  leastTimeLimit : Nat := 0

namespace SizeEntry

/-- Small documents: 2 to 8 top-level blocks and 0 to 3 parts, with the generator's small sizes. -/
public def small : SizeEntry :=
  { name := "small", topLevelBlocks := 2...=8, parts := 0...=3, sizes := .small }

/--
Medium documents: 6 to 24 top-level blocks and 0 to 9 parts, with the generator's medium sizes.
-/
public def medium : SizeEntry :=
  { name := "medium", topLevelBlocks := 6...=24, parts := 0...=9, sizes := .medium }

/--
Very large documents: 80 to 320 top-level blocks and 0 to 120 parts, with the generator's very large
sizes. A fuzz run gets one or two edits wanted, no comparisons of intermediate states, a delay other
than {lit}`wait` when there is one, and a time limit of at least 300 seconds for each wait on a
server.
-/
public def veryLarge : SizeEntry :=
  { name := "very-large", topLevelBlocks := 80...=320, parts := 0...=120, sizes := .veryLarge,
    edits := 1...=2, intermediateStates := false, avoidWait := true, leastTimeLimit := 300000 }

/-- The sizes with names on the command line. -/
public def named : List SizeEntry := [small, medium, veryLarge]

/-- The size with a name on the command line, if there is one. -/
public def ofName? (name : String) : Option SizeEntry := named.find? (·.name == name)

/--
The small size, for the random generator's monad, which needs a value of every type that it
generates.
-/
public instance : Inhabited SizeEntry := ⟨small⟩

/-- The sizes of a mix of sizes with weights, each repeated as often as its weight says. -/
@[expose] public def weighted (sizes : List (SizeEntry × Nat)) : List SizeEntry :=
  sizes.flatMap fun (e, w) => .replicate w e

end SizeEntry

/--
The configuration of a fuzz run whose document has the size {name}`size`: without comparisons of
intermediate states when the size has none, and with a time limit of at least the size's.
-/
public def Run.Config.forSize (config : Run.Config) (size : SizeEntry) : Run.Config :=
  { config with
    intermediateStates := if size.intermediateStates then config.intermediateStates else .none
    timeLimit := Nat.max config.timeLimit size.leastTimeLimit }

/--
A fuzz run: an edit script, with the delay between its LSP edits, the seed of its hover positions
and its configuration.
-/
public structure Run where
  /-- The seed from which the fuzz run was generated, if there is one. -/
  seed? : Option Nat := none
  /-- The name of the size of the fuzz run's document, if the fuzz run was generated from a seed. -/
  size? : Option String := none
  delay : Delay
  /-- The seed of the positions where hovers are compared. -/
  hoverSeed : Nat
  config : Run.Config := {}
  script : EditScript NodeId
deriving ToJson, FromJson, Repr, Inhabited

/--
Whether the semantic oracle compares the intermediate states of the edit sequences split with the
given splitting strategy.
-/
public def Run.comparesStates (run : Run) : SplitStrategy → Bool
  | .typo => run.config.intermediateStates != .none
  | _ => run.config.intermediateStates == .all && run.delay == .waitForDiagnostics

/--
The delay after each LSP edit of an edit sequence split with {name}`split`: waiting for diagnostics
when the semantic oracle compares the sequence's intermediate states, and the fuzz run's delay
otherwise.
-/
public def Run.delayFor (run : Run) (split : SplitStrategy) : Delay :=
  if run.comparesStates split then .waitForDiagnostics else run.delay

/--
Reads a fuzz run from a JSON file that contains a fuzz run or an edit script.

An edit script's optional fields {lit}`delay`, {lit}`hoverSeed` and {lit}`config` default to
{name}`Delay.waitForDiagnostics`, 0 and the default configuration. A field that is present and
doesn't decode is an error that names it.
-/
public def Run.load (file : System.FilePath) : IO Run :=
  loadJson "fuzz run" file fun json => do
    -- The field `field`, decoded, or `default` when it is absent
    let optional {α : Type} [FromJson α] (field name : String) (default : α) : Except String α :=
      match json.getObjVal? field with
      | .ok value => fromJson? value |>.mapError (s!"{name} doesn't decode: {·}")
      | .error _ => pure default
    let config ← optional "config" "the configuration" ({} : Run.Config)
    if (json.getObjVal? "script").isOk then
      fromJson? (json.mergeObj (Json.mkObj [("config", toJson config)]))
    else
      let script ← fromJson? json
      let delay ← optional "delay" "the delay" Delay.waitForDiagnostics
      let hoverSeed ← optional "hoverSeed" "the hover seed" 0
      return { delay, hoverSeed, config, script }

/--
Writes a fuzz run's edit script with the fuzz run's delay, hover seed and configuration as extra
fields. The file is an edit script for the reuse benchmark, and {name}`Run.load` reads it as the
same fuzz run.
-/
public def Run.saveScript (run : Run) (file : System.FilePath) : IO Unit :=
  let json := (toJson run.script).mergeObj <| Json.mkObj
    [("delay", toJson run.delay), ("hoverSeed", run.hoverSeed), ("config", toJson run.config)]
  saveJson json file

/-- A nonempty set of splitting strategies. -/
public structure SplitStrategySet where
  strategies : List SplitStrategy
  strategies_ne_nil : strategies ≠ [] := by simp
deriving Repr

/--
How the generator creates fuzz runs from seeds.

For each parameter of a fuzz run, the generator chooses from the values or the range in this
configuration. Ranges of numbers include both ends.
-/
public structure GenConfig where
  /-- The names of the genre profiles. -/
  profiles : List String := ["minimal", "manual"]
  profiles_ne_nil : profiles ≠ [] := by simp
  /--
  The sizes of fuzz runs' documents with their weights. A fuzz run's document has a size with a
  chance of its weight divided by the sum of the weights.
  -/
  sizes : List (SizeEntry × Nat) :=
    [(.small, 80), (.medium, 15), (.veryLarge, 5)]
  sizes_weighted : SizeEntry.weighted sizes ≠ [] := by simp [SizeEntry.weighted]
  directiveDepth : Std.Rcc Nat := 1...=2
  /-- The chance, in percent, that each block is a code block, where the genre allows one there. -/
  codeBlockChance : Std.Rcc Nat := 0...=30
  /-- How long each proof in generated Lean code sleeps, in milliseconds. -/
  proofWeight : Std.Rcc Nat := 0...=20
  /--
  The sets of splitting strategies. The fuzzer chooses one set for each fuzz run, and the generator
  chooses a strategy from it for each edit.
  -/
  strategies : List SplitStrategySet := [
    { strategies := [.wholeHunks, .typing, .garbage, .typo] }, { strategies := [.wholeHunks] },
    { strategies := [.typing] }, { strategies := [.garbage] }, { strategies := [.typo] }
  ]
  strategies_ne_nil : strategies ≠ [] := by simp
  /--
  The chance, in percent, that an edit's replacements are reordered. The generator takes it as
  {name}`Params.reorderChance`.
  -/
  reorderChance : Nat := ({} : Params).reorderChance
  /--
  The delays between LSP edits. A fuzz run of a size with {name}`SizeEntry.avoidWait` gets one of
  the delays other than {name}`Delay.waitForDiagnostics`, if there are any.
  -/
  delays : List Delay := [.ms 0, .ms 1, .ms 5, .ms 20, .ms 100, .waitForDiagnostics]
  delays_ne_nil : delays ≠ [] := by simp
deriving Inhabited

/-- A random number in the range {name}`r`, or the lower end of {name}`r` when it is empty. -/
def randIn (r : Std.Rcc Nat) : Gen Nat :=
  return (← Gen.choose Nat r.lower (Nat.max r.lower r.upper) (Nat.le_max_left ..)).val

/-- A seed for one of the generator's random choices. -/
def randSeed : Gen Nat := randIn (0...=2 ^ 30)

/--
Mixes a seed's bits with SplitMix64, since the standard generator's first numbers are close together
for nearby seeds.
-/
def mixSeed (seed : Nat) : Nat :=
  let z : UInt64 := seed.toUInt64 + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31)).toNat

/-- The number of seeds tried for a fuzz run's edit script until one gives an edit. -/
def scriptTries : Nat := 10

/-- The choices made from a fuzz run's seed before the edit script is generated. -/
structure Choices where
  profile : String
  /-- The size of the document. -/
  size : SizeEntry
  params : Params
  /-- The number of edits wanted. -/
  edits : Nat
  strategies : List SplitStrategy
  delay : Delay
  scriptSeed : Nat
  hoverSeed : Nat
deriving Inhabited

/-- The choices made from a fuzz run's seed with the generator's configuration {name}`genConfig`. -/
def Choices.ofSeed (genConfig : GenConfig) (seed : Nat) : Choices :=
  runWithSeed (seed := mixSeed seed) do
    let profile ← Gen.elements genConfig.profiles
      (List.length_pos_iff.mpr genConfig.profiles_ne_nil)
    let size ← Gen.elements (SizeEntry.weighted genConfig.sizes)
      (List.length_pos_iff.mpr genConfig.sizes_weighted)
    let params : Params := {
      sizes := { size.sizes with
        topLevelBlocks := ← randIn size.topLevelBlocks
        parts := ← randIn size.parts }
      directiveDepth := ← randIn genConfig.directiveDepth
      codeBlockChance := ← randIn genConfig.codeBlockChance
      proofWeight := ← randIn genConfig.proofWeight
      reorderChance := genConfig.reorderChance
    }
    let edits ← randIn size.edits
    let strategies := (← Gen.elements genConfig.strategies
      (List.length_pos_iff.mpr genConfig.strategies_ne_nil)).strategies
    let scriptSeed ← randSeed
    let hoverSeed ← randSeed
    let fixed := genConfig.delays.filter (· != .waitForDiagnostics)
    let delay ← if h : size.avoidWait ∧ fixed ≠ [] then
        Gen.elements fixed (List.length_pos_iff.mpr h.2)
      else Gen.elements genConfig.delays (List.length_pos_iff.mpr genConfig.delays_ne_nil)
    return { profile, size, params, edits, strategies, delay, scriptSeed, hoverSeed }

/--
Generates a fuzz run from {name}`seed`, with the {name}`GeneratedScript.outOfFuel` value of its edit
script. The edit script has edits unless none of {name}`scriptTries` attempts gave any.
-/
public def Run.ofSeed (genConfig : GenConfig) (seed : Nat) (config : Run.Config := {}) :
    Except String (Run × OutOfFuel) := do
  let c := Choices.ofSeed genConfig seed
  let some p := profile? c.profile
    | throw s!"unknown genre profile '{c.profile}'"
  let generate (k : Nat) := generateScript p c.params (c.scriptSeed + k) c.edits c.strategies
  let { script, outOfFuel } := Id.run do
    for k in 0...scriptTries do
      let g := generate k
      unless g.script.edits.isEmpty do return g
    return generate 0
  let run := {
    seed? := some seed, size? := some c.size.name, delay := c.delay, hoverSeed := c.hoverSeed
    config := config.forSize c.size, script
  }
  return (run, outOfFuel)

/--
Whether the fuzz run sends its requests right after the last LSP edit of edit sequence
{name}`sequence`. The hover seed chooses about half of the edit sequences, and the same seed chooses
the same ones.
-/
public def Run.sendsEarly (run : Run) (sequence : Nat) : Bool :=
  run.config.earlyRequests && mixSeed (run.hoverSeed + sequence) % 2 == 0

/-- Describes a fuzz run's parameters on one line. -/
public def Run.describe (run : Run) : String :=
  let size := (run.size?.map (s!" size {·}")).getD ""
  let params := match run.script.provenance with
    | .generated params _ wanted =>
      s!"{size} blocks {params.sizes.topLevelBlocks} parts {params.sizes.parts} \
        edits wanted {wanted}"
    | _ => size
  let reordered := run.script.edits.filter (·.permuteSeed?.isSome) |>.size
  let states := if run.config.intermediateStates == .none then " no intermediate states" else ""
  let limit := if run.config.timeLimit == ({} : Run.Config).timeLimit then ""
    else s!" time limit {run.config.timeLimit} ms"
  let stalls := if run.config.stallCheck then "" else " no stall check"
  let early := if run.config.earlyRequests then "" else " no early requests"
  let interval := if run.config.requestIntervalPerMB == ({} : Run.Config).requestIntervalPerMB then ""
    else s!" request interval {run.config.requestIntervalPerMB} ms per MB"
  s!"{run.script.profile}{params} delay {run.delay.describe} edits {run.script.edits.size} \
    reordered {reordered}{states}{limit}{stalls}{early}{interval}"

/--
What the {lit}`run` command records of a fuzz run for its summary: the name of the document's size,
if the fuzz run was generated, whether it failed, and how long it took in milliseconds.
-/
public structure RunRecord where
  size? : Option String
  failed : Bool
  ms : Nat

/--
One line for each size in {name}`sizes` that some of the fuzz runs {name}`records` have, with the
number of fuzz runs and of failures, their total time and their median time. The median of an even
number of fuzz runs is the lower of the two middle times. Fuzz runs without a size, which couldn't
be generated, have a line of their own.
-/
public def sizeSummary (sizes : List String) (records : Array RunRecord) : Array String := Id.run do
  let mut lines := #[]
  for (size?, name) in (sizes.map fun s => (some s, s)) ++ [(none, "not generated")] do
    let runs := records.filter (·.size? == size?)
    let times := (runs.map (·.ms)).qsort (· < ·)
    if let some median := times[(times.size - 1) / 2]? then
      let failed := (runs.filter (·.failed)).size
      let total := times.foldl (· + ·) 0
      lines := lines.push s!"{name}: {runs.size} fuzz runs, {failed} failed, {total} ms in total, \
        median {median} ms"
  return lines

/-- A queue of the seeds of fuzz runs, in order from a first seed to an optional last one. -/
public structure SeedQueue where
  private mk ::
  private next : Std.Mutex Nat
  private last? : Option Nat

/-- A queue of the seeds from {name}`first` to {name}`last?`. -/
public def SeedQueue.new (first : Nat) (last? : Option Nat) : BaseIO SeedQueue :=
  return { next := ← Std.Mutex.new first, last? }

/--
Takes the next seed from the queue, or gives {name}`none` when the queue is empty or {name}`isOpen`
gives false. The queue is locked while {name}`isOpen` runs, so the taken seeds form an unbroken
range from the first seed.
-/
public def SeedQueue.take? (q : SeedQueue) (isOpen : IO Bool := pure true) : IO (Option Nat) :=
  q.next.atomically do
    let seed ← get
    if q.last?.any (seed > ·) then return none
    unless ← isOpen do return none
    set (seed + 1)
    return some seed
