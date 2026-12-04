/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Server.Basic
public import Verso.Doc.Concrete.BlockOutline
public import Lean.Data.Lsp.LanguageFeatures

set_option doc.verso true

/-!
The differences that the semantic oracle finds between the observations of the re-elaborating
server and the cold server.
-/

namespace VersoGen.Fuzz

open Lean Lean.Lsp

open VersoGen.Server

open Verso.Doc.Concrete (BlockOutline)

/-- One of the two servers of an execution. -/
public inductive ServerRole where
  /-- The server that receives the edit script's LSP edits and elaborates the document again. -/
  | reElaborating
  /-- The server where every document is elaborated from scratch. -/
  | cold
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The name of a server, as failure reports give it before the word {lit}`server`. -/
public def ServerRole.describe : ServerRole → String
  | .reElaborating => "re-elaborating"
  | .cold => "cold"

/-- An LSP feature compared by the semantic oracle. -/
public inductive LspFeature where
  | diagnostics
  /-- The diagnostics that an editor shows, which it derives from the published diagnostics. -/
  | published
  | symbols
  | folding
  | hovers
  /-- The proof states at positions in proofs: all the goals at each position. -/
  | proofStates
  | definitions
  | highlights
  | tokens
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The name of an LSP feature, as failure reports give it. -/
public def LspFeature.describe : LspFeature → String
  | .diagnostics => "diagnostics"
  | .published => "published diagnostics"
  | .symbols => "document symbols"
  | .folding => "folding ranges"
  | .hovers => "hovers"
  | .proofStates => "proof states"
  | .definitions => "go to definition"
  | .highlights => "highlights"
  | .tokens => "semantic tokens"

/-! # Texts -/

/--
The spans in which two texts differ, as byte positions: they start at {name}`TextSpans.start` and
end at {name}`TextSpans.incStop` in the first text and {name}`TextSpans.coldStop` in the second.
-/
public structure TextSpans where
  start : Nat
  incStop : Nat
  coldStop : Nat
deriving BEq, Repr, Inhabited, ToJson, FromJson

theorem ne_startPos_of_lt_offset {s : String} {start : String.Pos.Raw} {p : s.Pos}
    (h : start < p.offset) : p ≠ s.startPos := by
  rintro rfl
  simp [String.Pos.Raw.lt_iff] at h

/--
The positions in {name}`a` and {name}`b` where the longest common prefix of the texts from
{name}`i` and {name}`j` ends.
-/
def prefixEnds (a b : String) (i : a.Pos) (j : b.Pos) : a.Pos × b.Pos :=
  if h : i ≠ a.endPos ∧ j ≠ b.endPos then
    if i.get h.1 == j.get h.2 then prefixEnds a b (i.next h.1) (j.next h.2)
    else (i, j)
  else (i, j)
termination_by i

/--
The positions in {name}`a` and {name}`b` where the longest common suffix of the texts before
{name}`i` and {name}`j` starts. Neither position is before {name}`start`.
-/
def suffixStarts (a b : String) (start : String.Pos.Raw) (i : a.Pos) (j : b.Pos) :
    a.Pos × b.Pos :=
  if h : start < i.offset ∧ start < j.offset then
    let i' := i.prev (ne_startPos_of_lt_offset h.1)
    let j' := j.prev (ne_startPos_of_lt_offset h.2)
    if i'.get String.Pos.prev_ne_endPos == j'.get String.Pos.prev_ne_endPos then
      suffixStarts a b start i' j'
    else (i, j)
  else (i, j)
termination_by i.down

/-- The spans in which the texts {name}`inc` and {name}`cold` differ. -/
public structure DifferingSpans (inc cold : String) where
  incStart : inc.Pos
  incStop : inc.Pos
  coldStart : cold.Pos
  coldStop : cold.Pos

public def DifferingSpans.of (inc cold : String) : DifferingSpans inc cold :=
  let (incStart, coldStart) := prefixEnds inc cold inc.startPos cold.startPos
  let (incStop, coldStop) := suffixStarts inc cold incStart.offset inc.endPos cold.endPos
  { incStart, incStop, coldStart, coldStop }

def TextSpans.of (inc cold : String) : TextSpans :=
  let { incStart, incStop, coldStop, .. } := DifferingSpans.of inc cold
  { start := incStart.offset.byteIdx, incStop := incStop.offset.byteIdx,
    coldStop := coldStop.offset.byteIdx }

/-! # JSON Responses -/

/-- One step of a path into a JSON value: an index into an array or a key of an object. -/
public inductive JsonStep where
  | index (i : Nat)
  | key (k : String)
deriving BEq, Repr, Inhabited, ToJson, FromJson

def JsonStep.get? (j : Json) : JsonStep → Option Json
  | .index i => j.getArr?.toOption.bind (·[i]?)
  | .key k => (j.getObjVal? k).toOption

/--
The path to the first place where the JSON values {name}`inc` and {name}`cold` differ, with each
value there, or {name}`none` if they are equal. Object keys are visited in sorted order.
-/
partial def firstDifference (inc cold : Json) :
    Option (Array JsonStep × Option Json × Option Json) :=
  if inc == cold then none
  else
    let nested (step : JsonStep) (i? c? : Option Json) :=
      match i?, c? with
      | some i, some c => (firstDifference i c).map fun (path, d) => (#[step] ++ path, d)
      | _, _ => some (#[step], i?, c?)
    let here := some (#[], some inc, some cold)
    match inc, cold with
    | .arr is, .arr cs =>
      (Array.range (max is.size cs.size)).findSome? (fun k => nested (.index k) is[k]? cs[k]?)
        |>.orElse fun _ => here
    | .obj is, .obj cs =>
      let keys := (is.keysArray ++ cs.keysArray).qsort (· < ·) |>.eraseReps
      keys.findSome? (fun k => nested (.key k) (is.get? k) (cs.get? k)) |>.orElse fun _ => here
    | _, _ => here

/--
The first place where the JSON responses of the two servers to a request differ, with the whole
responses.
-/
public structure JsonDifference where
  /-- The path from the response to the first place where the responses differ. -/
  path : Array JsonStep
  /-- The value at the path in the re-elaborating server's response, if there is one. -/
  inc? : Option Json
  /-- The value at the path in the cold server's response, if there is one. -/
  cold? : Option Json
  incResponse : Json
  coldResponse : Json
deriving BEq, Inhabited

/--
Writes a value at the path as an object with the field {lit}`value` and leaves out a missing one, so
that {lit}`null` stays distinct from a missing value.
-/
public instance : ToJson JsonDifference where
  toJson d :=
    let value (key : String) (v? : Option Json) :=
      (v?.map fun v => (key, Json.mkObj [("value", v)])).toList
    Json.mkObj <| [("path", toJson d.path)] ++ value "inc" d.inc? ++ value "cold" d.cold? ++
      [("incResponse", d.incResponse), ("coldResponse", d.coldResponse)]

public instance : FromJson JsonDifference where
  fromJson? j := do
    let value (key : String) : Except String (Option Json) :=
      match j.getObjVal? key with
      | .ok v => some <$> v.getObjVal? "value"
      | .error _ => pure none
    return {
      path := ← j.getObjValAs? (Array JsonStep) "path", inc? := ← value "inc",
      cold? := ← value "cold", incResponse := ← j.getObjVal? "incResponse",
      coldResponse := ← j.getObjVal? "coldResponse"
    }

/--
The first place where the re-elaborating server's response {name}`inc` differs from the cold
server's {name}`cold`, or {name}`none` if they are equal.
-/
public def JsonDifference.of? (inc cold : Json) : Option JsonDifference :=
  (firstDifference inc cold).map fun (path, inc?, cold?) =>
    { path, inc?, cold?, incResponse := inc, coldResponse := cold }

/-- The innermost entry on {name}`path` in {name}`json`, with the rest of the path after it. -/
def innermostEntry? (isEntry : Json → Bool) (json : Json) (path : Array JsonStep) :
    Option (Json × Array JsonStep) := Id.run do
  let mut found := if isEntry json then some (json, path) else none
  let mut j := json
  for step in path, k in 1...(path.size + 1) do
    let some next := step.get? j | break
    j := next
    if isEntry j then found := some (j, path.extract k path.size)
  return found

/-- The document position of a difference at the path {name}`rest` in a document symbol. -/
def symbolPosition? (entry : Json) (rest : Array JsonStep) : Option Lsp.Position := do
  let field := if rest[0]? == some (.key "selectionRange") then "selectionRange" else "range"
  let range ← (entry.getObjValAs? Lsp.Range field).toOption
  return if rest[1]? == some (.key "end") then range.end else range.start

/-- The document position of a difference at the path {name}`rest` in a folding range. -/
def foldingPosition? (entry : Json) (rest : Array JsonStep) : Option Lsp.Position := do
  let character (key : String) := ((entry.getObjValAs? Nat key).toOption).getD 0
  if rest[0]? == some (.key "endLine") || rest[0]? == some (.key "endCharacter") then
    return ⟨← (entry.getObjValAs? Nat "endLine").toOption, character "endCharacter"⟩
  else
    return ⟨← (entry.getObjValAs? Nat "startLine").toOption, character "startCharacter"⟩

/--
The position of the innermost entry on the difference's path, with the server whose response has
that entry. When one server's response has an entry deeper on the path, such as a child that only
it has, that entry's position is given. Otherwise the re-elaborating server's entry is preferred.
-/
def JsonDifference.position? (d : JsonDifference) (isEntry : Json → Bool)
    (position? : Json → Array JsonStep → Option Lsp.Position) :
    Option (Lsp.Position × ServerRole) :=
  let inc := innermostEntry? isEntry d.incResponse d.path
  let cold := innermostEntry? isEntry d.coldResponse d.path
  let at? (found : Option (Json × Array JsonStep)) (server : ServerRole) := do
    let (entry, rest) ← found
    return (← position? entry rest, server)
  -- The entry with the shorter rest of the path is the deeper one.
  let coldDeeper : Bool := match inc, cold with
    | some (_, incRest), some (_, coldRest) => coldRest.size < incRest.size
    | _, _ => false
  if coldDeeper then (at? cold .cold).orElse fun _ => at? inc .reElaborating
  else (at? inc .reElaborating).orElse fun _ => at? cold .cold

def isSymbol (j : Json) : Bool := (j.getObjVal? "range").isOk

def isFoldingRange (j : Json) : Bool := (j.getObjVal? "startLine").isOk

/-! # Semantic Tokens -/

/--
A semantic token with its absolute position, and its type and modifiers by their names in the Lean
language server's legend.
-/
public structure SemanticToken where
  /-- The token's line, counted from 0. -/
  line : Nat
  /-- The token's first character in its line, in UTF-16 code units. -/
  character : Nat
  /-- The token's length, in UTF-16 code units. -/
  length : Nat
  tokenType : String
  modifiers : Array String
deriving BEq, Repr, Inhabited, ToJson, FromJson

def SemanticToken.range (t : SemanticToken) : Lsp.Range :=
  ⟨⟨t.line, t.character⟩, ⟨t.line, t.character + t.length⟩⟩

def legendName (names : Array String) (n : Nat) : String := names[n]?.getD (toString n)

/-- The tokens of a response to {lit}`textDocument/semanticTokens/full`, with absolute positions. -/
def decodeTokens (response : Json) : Array SemanticToken := Id.run do
  let some data := (response.getObjValAs? (Array Nat) "data").toOption | return #[]
  let mut tokens := #[]
  let mut line := 0
  let mut character := 0
  for k in 0...(data.size / 5) do
    let field (i : Nat) := data[5 * k + i]?.getD 0
    character := if field 0 == 0 then character + field 1 else field 1
    line := line + field 0
    let bits := field 4
    let modifiers := (Array.range (max SemanticTokenModifier.names.size (bits.log2 + 1)))
      |>.filter bits.testBit |>.map (legendName SemanticTokenModifier.names)
    let tokenType := legendName SemanticTokenType.names (field 3)
    tokens := tokens.push { line, character, length := field 2, tokenType, modifiers }
  return tokens

/-! # Differences -/

/--
Where a diagnostic that an editor shows, or one of the interactive diagnostics, lacks a counterpart.
-/
public inductive ShownMismatch where
  /-- The server's editor shows the diagnostic, and the other server's editor doesn't. -/
  | otherServer
  /-- The server's editor shows the diagnostic, and the server's interactive diagnostics lack it. -/
  | notInteractive
  /-- The server's interactive diagnostics have the diagnostic, and its editor doesn't show it. -/
  | notShown
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- What differs between the two servers' observations in one LSP feature. -/
public inductive Change where
  /--
  Two diagnostics with the same range whose severities, messages or marks as silent differ.
  -/
  | diagnostic (inc cold : TextDiagnostic) (spans : TextSpans)
  /-- A diagnostic of {name}`server` without a counterpart in the other server. -/
  | onlyDiagnostic (server : ServerRole) (diagnostic : TextDiagnostic)
  /--
  A diagnostic that the editor of {name}`server` shows, or one of the server's interactive
  diagnostics, without a counterpart where {name}`mismatch` says.
  -/
  | shown (server : ServerRole) (mismatch : ShownMismatch) (diagnostic : TextDiagnostic)
  /-- The responses to {lit}`textDocument/documentSymbol` differ. -/
  | symbols (difference : JsonDifference)
  /-- The responses to {lit}`textDocument/foldingRange` differ. -/
  | folding (difference : JsonDifference)
  /-- The hovers at {name}`position` differ. -/
  | hover (position : Lsp.Position) (difference : JsonDifference) (spans : TextSpans)
  /-- The proof states at {name}`position`, the responses to {lit}`$/lean/plainGoal`, differ. -/
  | proofState (position : Lsp.Position) (difference : JsonDifference) (spans : TextSpans)
  /-- The responses to {lit}`textDocument/definition` at the use at {name}`position` differ. -/
  | definition (position : Lsp.Position) (difference : JsonDifference)
  /-- The responses to {lit}`textDocument/documentHighlight` at the use at {name}`position` differ. -/
  | highlight (position : Lsp.Position) (difference : JsonDifference)
  /--
  The responses to {lit}`textDocument/semanticTokens/full` differ, first at token {name}`index`.
  When the tokens agree and the responses differ elsewhere, {name}`index` is the number of tokens.
  -/
  | tokens (difference : JsonDifference) (index : Nat) (inc? cold? : Option SemanticToken)
deriving BEq, ToJson, FromJson

public def Change.feature : Change → LspFeature
  | .diagnostic .. | .onlyDiagnostic .. => .diagnostics
  | .shown .. => .published
  | .symbols _ => .symbols
  | .folding _ => .folding
  | .hover .. => .hovers
  | .proofState .. => .proofStates
  | .definition .. => .definitions
  | .highlight .. => .highlights
  | .tokens .. => .tokens

/-- The range in the document where a change is, with the server whose text contains the range. -/
public def Change.location? : Change → Option (Lsp.Range × ServerRole)
  | .diagnostic d .. => some (⟨d.pos, d.endPos⟩, .reElaborating)
  | .onlyDiagnostic server d | .shown server _ d => some (⟨d.pos, d.endPos⟩, server)
  | .symbols d => (d.position? isSymbol symbolPosition?).map fun (p, server) => (⟨p, p⟩, server)
  | .folding d =>
    (d.position? isFoldingRange foldingPosition?).map fun (p, server) => (⟨p, p⟩, server)
  | .hover position .. | .proofState position .. | .definition position _ | .highlight position _ =>
    some (⟨position, position⟩, .reElaborating)
  | .tokens _ _ (some t) _ => some (t.range, .reElaborating)
  | .tokens _ _ none cold? => cold?.map (·.range, .cold)

/--
The changes between the diagnostics {name}`inc` of the re-elaborating server and {name}`cold` of the
cold server, compared as multisets. A surplus diagnostic is paired with one of the other server that
has the same range, preferably with the same severity too.
-/
public def diagnosticChanges (inc cold : Array TextDiagnostic) : Array Change := Id.run do
  let onlyInc := cold.foldl Array.erase inc
  let mut onlyCold := inc.foldl Array.erase cold
  let sameRange (a b : TextDiagnostic) := a.pos == b.pos && a.endPos == b.endPos
  let mut changes := #[]
  for d in onlyInc do
    let counterpart := (onlyCold.findFinIdx? fun c => sameRange d c && d.severity == c.severity)
      |>.orElse fun _ => onlyCold.findFinIdx? (sameRange d)
    match counterpart with
    | some k =>
      let c := onlyCold[k]
      changes := changes.push (.diagnostic d c (TextSpans.of d.text c.text))
      onlyCold := onlyCold.eraseIdx k
    | none => changes := changes.push (.onlyDiagnostic .reElaborating d)
  return changes ++ onlyCold.map (.onlyDiagnostic .cold)

/--
Pairs {name}`a`, the element at index {name}`i` of its array, with an element of {name}`bs` that it
fits, if there is one that is free or whose partner can be paired with another element. The pairs
{name}`pairs` map an index of {name}`bs` to its partner and the partner's index. Each element of
{name}`bs` is tried at most once, and {name}`visited` holds those tried. The result has the new
pairs, if {name}`a` is paired, and the elements tried.

The partners that move form a chain, which is at most {name}`fuel` long.
-/
def pairAlong (fits : α → β → Bool) (bs : Array β) :
    (fuel i : Nat) → (a : α) → (pairs : Std.HashMap Nat (Nat × α)) →
      (visited : Std.HashSet Nat) → Option (Std.HashMap Nat (Nat × α)) × Std.HashSet Nat
  | 0, _, _, _, visited => (none, visited)
  | fuel + 1, i, a, pairs, visited => Id.run do
    let mut visited := visited
    for h : j in 0...bs.size do
      if visited.contains j || !fits a bs[j] then continue
      visited := visited.insert j
      match pairs.get? j with
      | none => return (some (pairs.insert j (i, a)), visited)
      | some (k, partner) =>
        let (moved?, tried) := pairAlong fits bs fuel k partner pairs visited
        visited := tried
        if let some moved := moved? then return (some (moved.insert j (i, a)), visited)
    return (none, visited)

/--
A largest set of pairs of an element of {name}`as` with an element of {name}`bs` that it fits, in
which no element is in two pairs. The result maps an index of {name}`bs` to the index of its
partner in {name}`as`.
-/
def largestPairing (fits : α → β → Bool) (as : Array α) (bs : Array β) : Std.HashMap Nat Nat :=
  let pairs := as.zipIdx.foldl (init := {}) fun pairs (a, i) =>
    -- A chain of moved partners visits each element of `bs` at most once.
    ((pairAlong fits bs (bs.size + 1) i a pairs {}).1).getD pairs
  pairs.fold (init := {}) fun out j (i, _) => out.insert j i

/--
The changes between the diagnostics {name}`shown` by the editor of {name}`server` and the server's
interactive diagnostics {name}`rendered`, compared as multisets. A shown diagnostic and an
interactive one are counterparts when they have the same range and severity, both or neither are
silent, and the shown message is the interactive one's published text. Any text stands for a goal
in the interactive message.

The changes leave out as many counterparts as possible, whatever the order of the diagnostics.
-/
public def publishedChanges (server : ServerRole) (shown : Array TextDiagnostic)
    (rendered : Array RenderedDiagnostic) : Array Change :=
  let fits (s : TextDiagnostic) (r : RenderedDiagnostic) :=
    s.pos == r.diagnostic.pos && s.endPos == r.diagnostic.endPos &&
      s.severity == r.diagnostic.severity && s.silent == r.diagnostic.silent &&
      matchesPublished r.published s.text
  let pairs := largestPairing fits shown rendered
  let paired : Std.HashSet Nat := pairs.fold (init := {}) fun s _ i => s.insert i
  let onlyShown := shown.zipIdx.filterMap fun (s, i) => if paired.contains i then none else some s
  let unpaired := rendered.zipIdx.filterMap fun (r, j) => if pairs.contains j then none else some r
  onlyShown.map (.shown server .notInteractive) ++
    unpaired.map (.shown server .notShown ·.diagnostic)

/-- The text of a hover's contents, or the whole response if it has no contents. -/
public def hoverText (hover : Json) : String :=
  match (hover.getObjValD "contents").getObjValAs? String "value" with
  | .ok s => s
  | .error _ => hover.compress

/-- The change in the hovers {name}`inc` and {name}`cold` at {name}`position`, if they differ. -/
public def hoverChange? (position : Lsp.Position) (inc cold : Json) : Option Change :=
  (JsonDifference.of? inc cold).map fun d =>
    .hover position d (TextSpans.of (hoverText inc) (hoverText cold))

/--
The proof state of a response to {lit}`$/lean/plainGoal` as text: its goals, separated by blank
lines, or {lit}`no goals` for an empty list. A response without a list of goals, such as
{lit}`null`, is shown as JSON.
-/
public def proofStateText (response : Json) : String :=
  match response.getObjValAs? (Array String) "goals" with
  | .ok goals => if goals.isEmpty then "no goals" else "\n\n".intercalate goals.toList
  | .error _ => response.compress

/--
The change in the proof states {name}`inc` and {name}`cold` at {name}`position`, if they differ.
-/
public def proofStateChange? (position : Lsp.Position) (inc cold : Json) : Option Change :=
  (JsonDifference.of? inc cold).map fun d =>
    .proofState position d (TextSpans.of (proofStateText inc) (proofStateText cold))

/-- The change in the semantic tokens {name}`inc` and {name}`cold`, if they differ. -/
public def tokensChange? (inc cold : Json) : Option Change :=
  (JsonDifference.of? inc cold).map fun d =>
    let is := decodeTokens inc
    let cs := decodeTokens cold
    let index := ((Array.range (max is.size cs.size)).find? fun k => is[k]? != cs[k]?).getD is.size
    .tokens d index is[index]? cs[index]?

/-! # Block Context -/

/--
The top-level block that contains a position, if there is one, with the top-level blocks before and
after.
-/
public inductive BlockContext where
  /-- The position is in the top-level block {name}`block`. -/
  | inBlock (before? : Option BlockOutline) (block : BlockOutline) (after? : Option BlockOutline)
  /-- The position isn't in a top-level block. -/
  | outside (before? after? : Option BlockOutline)
deriving BEq, Repr, Inhabited, ToJson, FromJson

/--
The block context of {name}`pos` among the top-level {name}`blocks`, which are in document order. A
block contains the positions from its first character to the position after its last.
-/
public def blockContext (blocks : Array BlockOutline) (pos : String.Pos.Raw) : BlockContext :=
  let blocks := blocks.filter (·.range?.isSome)
  match blocks.findFinIdx? fun b => b.startPos ≤ pos && pos ≤ b.stopPos with
  | some i => .inBlock (if i.val = 0 then none else blocks[i.val - 1]?) blocks[i] blocks[i.val + 1]?
  | none => .outside (blocks.filter (·.stopPos < pos)).back? (blocks.find? (pos < ·.startPos))

/--
A difference between the observations of the re-elaborating server and the cold server, in an LSP
feature, with its range in the document and its block context.
-/
public structure Difference where
  change : Change
  /-- The range in the document where the change is, as given by {name}`Change.location?`. -/
  range? : Option Lsp.Range
  /-- The server whose text contains {name}`Difference.range?`. -/
  server : ServerRole := .reElaborating
  /-- The block context of the start of {name}`Difference.range?`, if there is a range. -/
  context? : Option BlockContext
deriving BEq, ToJson, FromJson

public def Difference.feature (d : Difference) : LspFeature := d.change.feature

/--
The difference for {name}`change`, with the block context of its range in the text that contains
it. {name}`blocks` are the block outlines of the cold server's top-level blocks.
-/
public def Difference.of (inc cold : String) (blocks : Array BlockOutline) (change : Change) :
    Difference :=
  match change.location? with
  | none => { change, range? := none, context? := none }
  | some (range, server) =>
    let text := if server == .cold then cold else inc
    let blocks := if server == .cold then blocks
      else blocks.filter (·.stopPos ≤ (DifferingSpans.of inc cold).coldStart.offset)
    let pos := (FileMap.ofString text).lspPosToUtf8Pos range.start
    { change, range? := some range, server, context? := some (blockContext blocks pos) }
