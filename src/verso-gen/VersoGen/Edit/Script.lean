/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Construct
public import VersoGen.TextEdit.Split
public import VersoGen.TextEdit.Permute
public import VersoGen.Doc.Concretize
public import VersoGen.Genre.Minimal
public import VersoGen.Genre.Manual

set_option doc.verso true

/-!
Edit scripts, which record surface document edits as JSON for the tests and benchmarks. Replaying
an edit script concretizes the surface document before and after each edit and computes the
textual difference. The edit's splitting strategy splits the difference into replacements, which
are reordered if the edit has a reordering seed and then become LSP edits.
-/

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre VersoGen.Random VersoGen.TextEdit

open Lean

/-- The genre profiles that edit scripts may refer to. -/
public def profiles : List GenreProfile := [minimalProfile, manualProfile]

/-- The genre profile with the given name, if there is one. -/
public def profile? (name : String) : Option GenreProfile := profiles.find? (·.name == name)

/--
A surface document edit in an edit script, with how its textual difference becomes LSP edits.
-/
public structure ScriptEdit (ι : Type) where
  /--
  The number of nodes that the traversal moves forward in document order, one
  {name}`Zipper.next?` at a time, to reach the node where the edit is made. The traversal starts at
  the node where the previous edit left the zipper, or at the root part for the first edit. Replay
  moves that many nodes forward and then makes the edit.
  -/
  steps : Nat
  edit : Edit ι
  split : SplitStrategy
  /-- The seed of the splitting strategy's random choices. -/
  splitSeed : Nat
  /--
  The seed of a reordering of the split replacements before they become LSP edits, or
  {name}`none` to keep the order of the splitting strategy. From the seed,
  {name}`swapsToRandomOrder` chooses the exchanges of consecutive replacements that bubble passes
  toward a random order would make. {name}`permute` applies them in order, whether or not an
  earlier exchange was refused.
  -/
  permuteSeed? : Option Nat := none
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- Where an edit script came from. -/
public inductive Provenance where
  /-- Generated from parameters and a seed, with {name}`edits` edits wanted. -/
  | generated (params : Params) (seed edits : Nat)
  /-- Written as edits at paths. -/
  | byPath
  /-- Shrunk from a failing fuzz run of an edit script with provenance {name}`original`. -/
  | shrunk (original : Provenance)
deriving ToJson, FromJson, Repr, Inhabited

/--
A base surface document with edits to replay on it. Saved and generated edit scripts have node
IDs.
-/
public structure EditScript (ι : Type) where
  /-- The name of the genre profile. -/
  profile : String
  provenance : Provenance
  base : Part ι
  edits : Array (ScriptEdit ι)
deriving ToJson, FromJson, Repr, Inhabited

public def EditScript.recorded (s : EditScript ι) : List (RecordedEdit ι) :=
  s.edits.toList.map fun e => ⟨e.steps, e.edit⟩

/--
The concretized texts of an edit script's surface documents and the LSP edit sequences between
them.
-/
public structure Replayed where
  /-- The text of the base surface document. -/
  base : String
  /-- The text after each surface document edit. -/
  afterEdits : Array String
  /-- The LSP edit sequence of each surface document edit. -/
  sequences : Array (Array Lsp.TextEdit)
deriving Inhabited

/-- The text of the base surface document, then the text after each surface document edit. -/
public def Replayed.texts (r : Replayed) : Array String := #[r.base] ++ r.afterEdits

/--
The surface document after each edit of an edit script. The surface document after {lit}`k` edits is
{name}`replayDoc` of the first {lit}`k` recorded edits.
-/
public def EditScript.editedDocs [Repr ι] (s : EditScript ι) : Except String (Array (Part ι)) := do
  let mut z : Zipper ι := .start s.base
  let mut out := #[]
  for e in s.edits, k in 0...s.edits.size do
    let some z' := z.nextN e.steps >>= e.edit.apply
      | throw s!"edit {k} doesn't apply: {repr (some e.edit)}"
    z := z'
    out := out.push z.root
  return out

/--
The surface documents of an edit script: the base surface document, then the surface document after
each edit.
-/
public def EditScript.surfaceDocs [Repr ι] (s : EditScript ι) : Except String (Array (Part ι)) :=
  return #[s.base] ++ (← s.editedDocs)

/-- Replays an edit script, giving its concretized texts and its LSP edit sequences. -/
public def EditScript.replay [Repr ι] (s : EditScript ι) : Except String Replayed := do
  let some p := profile? s.profile
    | throw s!"unknown genre profile '{s.profile}'"
  let base := concretizeDocument p s.base
  let afterEdits := (← s.editedDocs).map (concretizeDocument p)
  let beforeEdits := #[base] ++ afterEdits.pop
  let editsWithTexts := s.edits.zip (beforeEdits.zip afterEdits)
  let sequences ← editsWithTexts.zipIdx.mapM fun ((e, before, after), k) => do
    let diff := textDiff before after
    let reps := runWithSeed (splitReplacements e.split before diff) e.splitSeed
    let reps := match e.permuteSeed? with
      | some seed => permute (runWithSeed (swapsToRandomOrder reps.size) seed) reps
      | none => reps
    -- Unreachable: the replacements apply and give the text after the edit
    -- (ScriptEdit.exists_toLspEdits?_eq_some).
    let some (_, edits) := toLspEdits? before reps
      | panic! s!"the replacements of edit {k} don't apply to the text before it"
    return edits
  return { base, afterEdits, sequences }

/-- Chooses a seed for the random choices of a splitting strategy or a reordering. -/
def chooseSeed : Plausible.Gen Nat :=
  return (← Plausible.Gen.choose Nat 0 (2 ^ 30) (Nat.zero_le _)).val

/--
For each pass of an edit script's generation, the number of node visits after which it ran out of
fuel, if it did.
-/
public structure OutOfFuel where
  /-- The construction of the base surface document. -/
  construction? : Option Nat
  /-- The edit pass. -/
  edits? : Option Nat
deriving Inhabited

/--
Warnings about the passes that ran out of fuel while the edit script of {name}`seed` was generated.
-/
public def OutOfFuel.warnings (o : OutOfFuel) (seed : Nat) : Array String :=
  (o.construction?.map fun visits =>
    s!"the construction of the base surface document of seed {seed} reached its limit of \
      {visits} node visits before the end of the document").toArray ++
  (o.edits?.map fun visits =>
    s!"the edit pass of seed {seed} reached its limit of {visits} node visits before the end of \
      the document").toArray

/-- A generated edit script, with the passes of its generation that ran out of fuel. -/
public structure GeneratedScript where
  script : EditScript NodeId
  outOfFuel : OutOfFuel
deriving Inhabited

/--
Generates an edit script: a document of the genre profile and edits of it, each with a random
splitting strategy from {name}`strategies`, or {name}`SplitStrategy.wholeHunks` if it is empty.
There are at most {name}`wanted` edits, and exactly {name}`wanted` unless the document runs out of
nodes that take an edit. {name}`generateEdits` says where the edits are.

Each edit has a reordering seed with a chance of {name}`Params.reorderChance` percent. The seeds are
chosen after everything else, so the chance doesn't change the base document, the edits or their
splitting strategies.
-/
public def generateScript (p : GenreProfile) (params : Params) (seed wanted : Nat)
    (strategies : List SplitStrategy := [.wholeHunks, .typing, .garbage, .typo]) :
    GeneratedScript :=
  LoremGen.runWithSeed (seed := seed) do
    let (doc, construction?) ← genDocument p params
    let base ← LoremGen.withIds doc.assignIds
    let (_, recorded, edits?) ← generateEdits p params wanted base
    -- The edits with their splitting strategies, before their reordering seeds are chosen
    let mut splitEdits : Array (ScriptEdit NodeId) := #[]
    for r in recorded do
      splitEdits := splitEdits.push {
        steps := r.steps, edit := r.edit,
        split := ← Plausible.Gen.oneOfWithDefault (pure .wholeHunks) (strategies.map pure),
        splitSeed := ← chooseSeed
      }
    let mut edits : Array (ScriptEdit NodeId) := #[]
    for e in splitEdits do
      let permuteSeed? ← if ← chance params.reorderChance then some <$> chooseSeed else pure none
      edits := edits.push { e with permuteSeed? }
    let provenance := .generated params seed wanted
    let outOfFuel := { construction? := construction?, edits? := edits? }
    return { script := { profile := p.name, provenance, base, edits }, outOfFuel }

/--
Makes an edit script from edits at paths, each with a splitting strategy.

Node IDs are assigned to the base surface document first, and then to each edit in order.
-/
public def pathScript (p : GenreProfile) (base : Unidentified.Part)
    (edits : List (Unidentified.PathEdit × SplitStrategy)) : Except String (EditScript NodeId) := do
  let (base, edits) := Id.run <| StateT.run' (s := 0) do
    let base ← base.assignIds
    let edits ← edits.mapM fun (e, split) =>
      return ((⟨e.path, ← e.edit.assignIds⟩ : PathEdit _), split)
    return (base, edits)
  let recorded ← recordAtPath p base (edits.map (·.1))
  let edits := (recorded.zip edits).toArray.zipIdx.map fun ((r, (_, split)), i) =>
    { steps := r.steps, edit := r.edit, split, splitSeed := i }
  return { profile := p.name, provenance := .byPath, base, edits }

/--
A base text with LSP edit sequences to apply to it in order. Replaying an edit script gives one, and
tests can write one directly for edits that surface documents don't describe.
-/
public structure EditSequences where
  base : String
  sequences : Array (Array Lsp.TextEdit)
  /-- What each sequence does, for people reading results. -/
  labels : Array String
deriving ToJson, FromJson, Inhabited

/-- The name of an edit's kind. -/
def Edit.kindName [ToJson ι] : Edit ι → String
  | .part e => constructorName (toJson e)
  | .inlines e => constructorName (toJson e)
  | .directive _ => "changeDirective"
  | .command _ => "changeCommandArgs"
  | .code _ => "changeLines"
  | .linkDef _ => "changeLinkDef"
  | .footnoteDef _ => "changeFootnoteDef"
  | .reference _ => "reference"
  | .contents _ => "insertContents"
  | .sibling e =>
    match e with
    | .insert .. => "insertSibling"
    | .delete .. => "deleteSibling"
    | .wrap .. => "wrap"
    | .deparent .. => "deparent"
    | .reparent .. => "reparent"
where
  /-- The name of the constructor in the JSON encoding of a value of an inductive type. -/
  constructorName : Json → String
    | .obj kvs => kvs.toArray[0]?.map (·.1) |>.getD "edit"
    | .str s => s
    | _ => "edit"

/-- The edit sequences of an edit script, labeled with each edit's kind and splitting strategy. -/
public def EditScript.sequences (s : EditScript NodeId) : Except String EditSequences := do
  let r ← s.replay
  let labels := s.edits.map fun e =>
    let split := match toJson e.split with
      | .str x => x
      | j => j.compress
    s!"{e.edit.kindName} {split}"
  return { base := r.base, sequences := r.sequences, labels }

/--
Checks that each edit sequence has exactly one label. The error names {name}`file`, the file that
the sequences belong to.
-/
public def EditSequences.checkLabels (seqs : EditSequences) (file : System.FilePath) :
    Except String Unit := do
  unless seqs.sequences.size == seqs.labels.size do
    throw s!"{file}: the numbers of edit sequences ({seqs.sequences.size}) and labels \
      ({seqs.labels.size}) differ"

/--
Reads a value from a JSON file with {name}`decode`.

Its errors read {lit}`Failed to deserialize <what> from <file>: <message>`.
-/
public def loadJson (what : String) (file : System.FilePath) (decode : Json → Except String α) :
    IO α := do
  let failure (message : String) : IO.Error :=
    .userError s!"Failed to deserialize {what} from {file}: {message}"
  let text ← try IO.FS.readFile file catch e => throw (failure (toString e))
  match Json.parse text >>= decode with
  | .ok x => return x
  | .error e => throw (failure e)

/--
Reads edit sequences from a JSON file that contains either an edit script or edit sequences. Edit
sequences whose number differs from the number of their labels are an error.
-/
public def EditSequences.load (file : System.FilePath) : IO EditSequences := do
  let decode (json : Json) : Except String (EditScript NodeId ⊕ EditSequences) :=
    if (json.getObjVal? "profile").isOk then .inl <$> fromJson? json else .inr <$> fromJson? json
  match ← loadJson "edit sequences" file decode with
  | .inl script => IO.ofExcept script.sequences
  | .inr seqs =>
    IO.ofExcept <| seqs.checkLabels file
    return seqs

/-- Writes a value to a JSON file, creating its directory. -/
public def saveJson [ToJson α] (x : α) (file : System.FilePath) : IO Unit := do
  if let some dir := file.parent then IO.FS.createDirAll dir
  IO.FS.writeFile file ((toJson x).pretty ++ "\n")

public def EditScript.load (file : System.FilePath) : IO (EditScript NodeId) :=
  loadJson "edit script" file fromJson?

public def EditScript.save (s : EditScript NodeId) (file : System.FilePath) : IO Unit :=
  saveJson s file

/-- The JSON files of a corpus directory, in the order of their names. -/
public def corpusScripts (dir : System.FilePath) : IO (Array System.FilePath) := do
  let files ← dir.readDir
  return (files.map (·.path) |>.filter (·.extension == some "json")).qsort (·.toString < ·.toString)

/-- The reuse benchmark's corpus of edit scripts, relative to the repository root. -/
public def benchCorpus : System.FilePath := "bench" / "reuse" / "corpus"

/-- The reuse benchmark's recorded results, relative to the repository root. -/
public def benchResults : System.FilePath := "bench" / "reuse" / "expected"

/-- The file in {name}`benchResults` with the LSP edit sequences of the corpus script {name}`script`. -/
public def sequencesFile (script : System.FilePath) : System.FilePath :=
  benchResults / s!"{script.fileStem.getD "script"}-sequences.txt"

/-- The file in {name}`benchResults` with the reuse report of the corpus script {name}`script`. -/
public def reuseFile (script : System.FilePath) : System.FilePath :=
  benchResults / s!"{script.fileStem.getD "script"}.txt"

/--
Lists edit sequences for people to read: the file name {name}`fileName` on the first line, then for
each sequence its label and one line per LSP edit with the edit's range and quoted new text.
-/
public def EditSequences.listing (seqs : EditSequences) (fileName : String) : String := Id.run do
  let pos (p : Lsp.Position) := s!"{p.line}:{p.character}"
  let mut out := s!"{fileName}\n"
  for (label, seq) in seqs.labels.zip seqs.sequences, i in 0...seqs.sequences.size do
    out := out ++ s!"edit {i + 1} {label}\n"
    for e in seq do
      out := out ++ s!"  {pos e.range.start}-{pos e.range.«end»} {e.newText.quote}\n"
  return out

/--
Writes the edit sequences of the corpus script {name}`script` to its {name}`sequencesFile`, and
returns that file.
-/
public def writeSequences (script : System.FilePath) : IO System.FilePath := do
  let out := sequencesFile script
  IO.FS.writeFile out ((← EditSequences.load script).listing (script.fileName.getD ""))
  return out
