/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Run
public import VersoGen.Fuzz.Oracle
public import VersoGen.Server.Check
import Lean.Parser.Module

set_option doc.verso true

namespace VersoGen.Fuzz

open Lean Lean.Lsp Lean.JsonRpc

open VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre VersoGen.Server VersoGen.TextEdit
  VersoGen.Random

/--
A fault injected by the fuzzer, so that tests can check that an oracle detects it. Each fault has
the name of the oracle that fails with it.
-/
public inductive InjectedFault where
  /-- A fault for the semantic oracle. The fuzzer appends {name}`text` to the cold server's texts. -/
  | semantic (text : String)
  /--
  A fault for the reuse oracle. After each edit sequence, the fuzzer inserts a character at the
  start of the last block of {name}`requiredReusedBlocks` and removes it again.

  When the fuzzer waits for the diagnostics between the LSP edits of a sequence
  ({name}`Delay.waitForDiagnostics`), it also inserts and removes the character after each of them,
  so twice after the last one.
  -/
  | reuse
  /--
  A fault for the language server oracle. The fuzzer runs the language server checks against the
  surface document with a sub-part added, so that the document symbols disagree with it.
  -/
  | languageServer
  /--
  A fault for the liveness oracle. The fuzzer suspends the processes of the re-elaborating server
  before it shuts the server down, so that the server doesn't answer.
  -/
  | hangingShutdown
  /--
  A fault for the semantic oracle's comparison of the published diagnostics. Before each comparison,
  the fuzzer records a publication of a diagnostic in the re-elaborating server's client, so that
  its editor shows a diagnostic that the server's interactive diagnostics lack.
  -/
  | publishedOnly
  /--
  A fault for the semantic oracle's comparison of the published diagnostics. Before each comparison,
  the fuzzer drops the publications of diagnostics that the re-elaborating server's client has
  recorded, so that its editor shows none.
  -/
  | unpublished
  /--
  A fault for the stall oracle. The fuzzer suspends the processes of the re-elaborating server, its
  file workers included, before each LSP edit that gives a state compared with a cold elaboration.
  It resumes them {name}`ms` milliseconds after the LSP edit, while the cold elaboration of the
  state runs.
  -/
  | stall (ms : Nat)
  /--
  A fault for the early request oracle. Before the comparison, the fuzzer replaces the response to
  the request for document symbols that it sent right after the last LSP edit with an empty array.
  -/
  | early
deriving Repr, Inhabited

/-- The default text of the semantic fault: a sentence of lorem ipsum text between line breaks. -/
public def InjectedFault.defaultText : String :=
  s!"\n{LoremGen.runWithSeed (sentence) 0}\n"

/--
The configuration for executing fuzz runs: the workspace, the document's file, an injected fault and
the progress output. Saved runs don't record it.
-/
public structure Config where
  /-- The Lake workspace where the servers run. -/
  root : System.FilePath := "."
  /-- The path where the fuzz run's document is written. It is removed when the execution ends. -/
  docPath : System.FilePath
  injectedFault : Option InjectedFault := none
  /--
  Whether each step of a fuzz run's execution is printed, with the milliseconds since the execution
  started.
  -/
  verbose : Bool := false
  /--
  The file to which the durations of each state compared with a cold elaboration are appended, one
  line of JSON for each state.
  -/
  durations? : Option System.FilePath := none
  /-- Prints a line of the progress output. -/
  printLine : String → IO Unit := fun line => do
    let out ← IO.getStdout
    out.putStrLn line
    out.flush

/-- A {lit}`$/lean/fileProgress` notification of a server with its time of arrival. -/
structure ProgressReport where
  /-- The time of arrival, in nanoseconds of {name}`IO.monoNanosNow`. -/
  time : Nat
  version : Option Nat
  ranges : Array Lsp.Range

/--
What the fuzzer has seen of one server, for the reports of liveness failures and crashes and for the
stall oracle.
-/
structure Seen where
  /-- The processing ranges of the latest {lit}`$/lean/fileProgress` notification. -/
  progress : IO.Ref (Array Lsp.Range)
  /-- The first lines of the last 20 diagnostics published by the server, across publications. -/
  messages : IO.Ref (Array String)
  /-- The end of the header of the server's document in its current text. -/
  headerEnd : IO.Ref Lsp.Position
  /--
  Whether the server has shown that its file worker processed the current header of its document.
  A worker that exits after it processed the header, but before the server showed it, counts as
  exiting before the header was processed.
  -/
  headerProcessed : IO.Ref Bool
  /-- The first exit of the server's file worker, recorded by the server's client. -/
  workerExit : IO.Ref (Option WorkerExit)
  /-- How the server's shutdown went, once it is over. -/
  shutdown : IO.Ref (Option Shutdown)
  /-- The version of the server's document that the fuzzer sent last. -/
  version : IO.Ref Nat
  /-- The {lit}`$/lean/fileProgress` notifications since the start of the state that is timed. -/
  timeline : IO.Ref (Array ProgressReport)

def Seen.new : IO Seen :=
  return {
    progress := ← IO.mkRef #[], messages := ← IO.mkRef #[], headerEnd := ← IO.mkRef ⟨0, 0⟩
    headerProcessed := ← IO.mkRef false, workerExit := ← IO.mkRef none,
    shutdown := ← IO.mkRef none, version := ← IO.mkRef 0, timeline := ← IO.mkRef #[]
  }

/--
The position after the last token of the header of a document's text, or the start of the text when
the text has no header.
-/
def findHeaderEnd (text : String) : IO Lsp.Position := do
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext text "<document>")
  let pos := header.raw.getTailPos?.getD 0
  return (FileMap.ofString text).utf8PosToLspPos pos

/--
Records the end of the header of {name}`text`, which the server is about to open as version
{name}`version` of its document, and that the header hasn't been processed yet.
-/
def Seen.opened (seen : Seen) (text : String) (version : Nat) : IO Unit := do
  seen.headerEnd.set (← findHeaderEnd text)
  seen.headerProcessed.set false
  seen.version.set version

/--
The end of a document's header after the LSP edit {name}`edit`, which gives the text {name}`text`,
when the header ended at {name}`headerEnd` before. The result is {name}`none` when the edit leaves
the header as it was: the edit starts after the header's end, or at it without moving it.
-/
def headerAfter (headerEnd : Lsp.Position) (edit : Lsp.TextEdit) (text : String) :
    IO (Option Lsp.Position) := do
  if compare edit.range.start headerEnd == .gt then return none
  let newEnd ← findHeaderEnd text
  if compare edit.range.start headerEnd == .lt || newEnd != headerEnd then return some newEnd
  return none

/--
Records that the server is about to receive an LSP edit as the document's next version. When the
edit changes the header, {name}`headerEnd?` is the header's new end, as {name}`headerAfter` gives
it, and the header is marked as not processed.
-/
def Seen.sent (seen : Seen) (headerEnd? : Option Lsp.Position) : IO Unit := do
  seen.version.modify (· + 1)
  if let some headerEnd := headerEnd? then
    seen.headerEnd.set headerEnd
    seen.headerProcessed.set false

/--
Records that the server is about to receive the LSP edit {name}`edit` as the document's next
version, which has the text {name}`text`. An edit that starts before the header's end, or that moves
it, marks the header as not processed.
-/
def Seen.changed (seen : Seen) (edit : Lsp.TextEdit) (text : String) : IO Unit := do
  seen.sent (← headerAfter (← seen.headerEnd.get) edit text)

/--
Whether a {lit}`$/lean/fileProgress` notification shows that a document's header, which ends at
{name}`headerEnd`, has been processed: it has processing ranges, and none of them starts before
{name}`headerEnd`.

A notification without processing ranges says only that processing is over. The server also sends
one after a header that the file worker couldn't process, such as when {lit}`lake setup-file` fails.
-/
def headerProcessedBy (headerEnd : Lsp.Position) (p : LeanFileProgressParams) : Bool :=
  !p.processing.isEmpty && p.processing.all fun info => compare info.range.start headerEnd != .lt

/-- The number of published diagnostics that the fuzzer keeps for a liveness report. -/
def keptMessages : Nat := 20

/--
Records what a notification of the server shows, as the server's client reads it. The server has one
document open at a time. A {lit}`$/lean/fileProgress` notification gives the processing ranges and
is added to the timeline, and for the version that the fuzzer sent last, it can show the header as
processed. A publication of diagnostics adds the first lines of their messages to those kept for a
liveness report.
-/
def Seen.record (seen : Seen) : JsonRpc.Message → IO Unit
  | .notification "$/lean/fileProgress" (some param) => do
    if let .ok (p : LeanFileProgressParams) := fromJson? (toJson param) then
      let ranges := p.processing.map (·.range)
      seen.progress.set ranges
      let time ← IO.monoNanosNow
      seen.timeline.modify (·.push { time, version := p.textDocument.version?, ranges })
      if p.textDocument.version? == some (← seen.version.get) &&
          headerProcessedBy (← seen.headerEnd.get) p then
        seen.headerProcessed.set true
  | .notification "textDocument/publishDiagnostics" (some param) => do
    if let .ok (p : PublishDiagnosticsParams) := fromJson? (toJson param) then
      let lines := p.diagnostics.map fun d => (d.message.takeWhile (· != '\n')).copy
      seen.messages.modify fun ms =>
        let ms := ms ++ lines
        ms.extract (ms.size - keptMessages) ms.size
  | _ => pure ()

/--
Whether a message of the server is the response to the wait for diagnostics {name}`id`, which shows
that the document's header has been processed. An error response to the wait is thrown.
-/
def Seen.waitEnds (seen : Seen) (id : RequestID) : JsonRpc.Message → IO Bool
  | .response rid _ => do
    if rid == id then seen.headerProcessed.set true
    return rid == id
  | .responseError rid _ msg _ => do
    if rid == id then throw <| IO.userError s!"waiting for diagnostics failed: {msg}"
    return false
  | _ => return false

/-- Waits until the server has published the diagnostics of the document's current version. -/
partial def waitForDiagnostics (seen : Seen) (doc : OpenDoc) : ClientM Unit := do
  let id : RequestID := .num (← doc.server.freshId)
  let version ← doc.version.get
  writeRequest
    ⟨id, "textDocument/waitForDiagnostics", WaitForDiagnosticsParams.mk doc.uri version⟩
  loop id
where
  loop (id : RequestID) : ClientM Unit := do
    unless ← seen.waitEnds id (← readMessage) do loop id

/--
Sends a request and gives its response as JSON. For a request that fails, the result is an object
whose field {lit}`error` has the error's code, message and data.
-/
def requestJson (doc : OpenDoc) (method : String) [ToJson α] (params : α) : ClientM Json := do
  match ← doc.server.request? method params with
  | .ok j => return j
  | .error e => return Json.mkObj [("error", toJson e)]

/-- A response with its array of locations or highlights sorted, which the servers may order apart. -/
def sortedLocations : Json → Json
  | .arr xs => .arr (xs.qsort (·.compress < ·.compress))
  | j => j

/--
The least interval in milliseconds between the sends of two requests at positions in a text of
{name}`bytes` bytes, with {name}`perMB` milliseconds for each million bytes.
-/
def requestInterval (perMB bytes : Nat) : Nat := perMB * bytes / 1000000

/--
The time at which a request at a position is sent when it is ready to be sent at {name}`ready`, the
previous such request was sent at {name}`last?`, and the least interval between two sends is
{name}`interval`. Times are in milliseconds.
-/
def sendTime (interval : Nat) (last? : Option Nat) (ready : Nat) : Nat :=
  match last? with
  | some last => max ready (last + interval)
  | none => ready

/--
An action to run before each send of a request at a position, which waits until
{name}`sendTime` with the least interval {name}`interval`.
-/
def pacer (interval : Nat) : IO (IO Unit) := do
  let last ← IO.mkRef none
  return do
    let now ← IO.monoMsNow
    let time := sendTime interval (← last.get) now
    if time > now then IO.sleep (time - now).toUInt32
    last.set (some time)

/--
Observes a document with the text {name}`text` whose interactive diagnostics are {name}`rendered`,
with hovers at {name}`positions`, go to definition and highlighting at the uses of links and
footnotes at {name}`uses`, and the proof states at {name}`proofStates`. Each request runs in
{name}`guard`, and the sends of two requests at positions are at least {name}`interval`
milliseconds apart. The diagnostics that an editor shows are those when the observation starts.
-/
def observe (doc : OpenDoc) (text : String) (rendered : Array RenderedDiagnostic)
    (positions uses proofStates : Array Lsp.Position) (guard : Guard) (interval : Nat := 0) :
    ClientM Observation := do
  let pace ← pacer interval
  let shown ← doc.shownDiagnostics
  let textDocument : TextDocumentIdentifier := { uri := doc.uri }
  let symbols ← guard <| requestJson doc "textDocument/documentSymbol"
    ({ textDocument } : DocumentSymbolParams)
  let folding ← guard <| requestJson doc "textDocument/foldingRange"
    ({ textDocument } : FoldingRangeParams)
  let hovers ← positions.mapM fun position => do
    pace
    let hover ← guard <| requestJson doc "textDocument/hover"
      ({ textDocument, position } : HoverParams)
    return (position, hover)
  let uses ← uses.mapM fun position => do
    pace
    let definition ← guard <| requestJson doc "textDocument/definition"
      ({ textDocument, position } : TextDocumentPositionParams)
    pace
    let highlight ← guard <| requestJson doc "textDocument/documentHighlight"
      ({ textDocument, position } : DocumentHighlightParams)
    return { position, definition := sortedLocations definition
             highlight := sortedLocations highlight : AtUse }
  let tokens ← guard <| requestJson doc "textDocument/semanticTokens/full"
    ({ textDocument } : SemanticTokensParams)
  let proofStates ← proofStates.mapM fun position => do
    pace
    let proofState ← guard <| requestJson doc "$/lean/plainGoal"
      ({ textDocument, position } : PlainGoalParams)
    return (position, proofState)
  let diagnostics := comparableDiagnostics (rendered.map (·.diagnostic))
  return { text, diagnostics, symbols, folding, hovers, uses, tokens, proofStates, shown, rendered }

/--
The requests of an observation other than those for diagnostics, each with a value of
{name}`α`, such as its ID or its response.
-/
structure Requests (α : Type) where
  symbols : α
  folding : α
  hovers : Array (Lsp.Position × α)
  /-- Go to definition and highlighting at the uses of links and footnotes. -/
  uses : Array (Lsp.Position × α × α)
  tokens : α
  proofStates : Array (Lsp.Position × α)

/-- Applies {name}`f` to the value of each request. -/
def Requests.mapM [Monad m] (r : Requests α) (f : α → m β) : m (Requests β) := do
  return {
    symbols := ← f r.symbols, folding := ← f r.folding
    hovers := ← r.hovers.mapM fun (p, a) => return (p, ← f a)
    uses := ← r.uses.mapM fun (p, d, h) => return (p, ← f d, ← f h)
    tokens := ← f r.tokens
    proofStates := ← r.proofStates.mapM fun (p, a) => return (p, ← f a) }

/-- Sends a request without waiting for its response, giving its ID. -/
def sendRequest (doc : OpenDoc) (method : String) [ToJson α] (params : α) : ClientM RequestID := do
  let id : RequestID := .num (← doc.server.freshId)
  writeRequest ⟨id, method, params⟩
  return id

/--
Sends the requests that {name}`observe` sends, with the same positions, without waiting for the
responses. The sends of two requests at positions are at least {name}`interval` milliseconds apart.
-/
def sendRequests (doc : OpenDoc) (positions uses proofStates : Array Lsp.Position)
    (interval : Nat := 0) : ClientM (Requests RequestID) := do
  let pace ← pacer interval
  let textDocument : TextDocumentIdentifier := { uri := doc.uri }
  return {
    symbols := ← sendRequest doc "textDocument/documentSymbol"
      ({ textDocument } : DocumentSymbolParams)
    folding := ← sendRequest doc "textDocument/foldingRange" ({ textDocument } : FoldingRangeParams)
    hovers := ← positions.mapM fun position => do
      pace
      return (position,
        ← sendRequest doc "textDocument/hover" ({ textDocument, position } : HoverParams))
    uses := ← uses.mapM fun position => do
      pace
      let d ← sendRequest doc "textDocument/definition"
        ({ textDocument, position } : TextDocumentPositionParams)
      pace
      let h ← sendRequest doc "textDocument/documentHighlight"
        ({ textDocument, position } : DocumentHighlightParams)
      return (position, d, h)
    tokens := ← sendRequest doc "textDocument/semanticTokens/full"
      ({ textDocument } : SemanticTokensParams)
    proofStates := ← proofStates.mapM fun position => do
      pace
      return (position,
        ← sendRequest doc "$/lean/plainGoal" ({ textDocument, position } : PlainGoalParams)) }

/--
The observation of the responses to requests, with the text {name}`text` and without diagnostics, in
the form that {name}`observe` gives.
-/
def Requests.observation (r : Requests Json) (text : String) : Observation := {
  text, diagnostics := #[], symbols := r.symbols, folding := r.folding, hovers := r.hovers
  uses := r.uses.map fun (position, d, h) =>
    { position, definition := sortedLocations d, highlight := sortedLocations h }
  tokens := r.tokens, proofStates := r.proofStates }

/--
Records the response of a message in {name}`responses`, in the form that {name}`requestJson` gives,
unless it is the response to {name}`skip`.
-/
def recordResponse (responses : IO.Ref (Std.HashMap RequestID Json)) (skip : RequestID) :
    JsonRpc.Message → IO Unit
  | .response id result => do
    unless id == skip do responses.modify (·.insert id result)
  | .responseError id code message data? => do
    unless id == skip do
      let error : ResponseError := { code, message, data? }
      responses.modify (·.insert id (Json.mkObj [("error", toJson error)]))
  | _ => pure ()

/--
Waits until the server has published the diagnostics of the document's current version, as
{name}`waitForDiagnostics` does, and records the responses to other requests that arrive before in
{name}`responses`.
-/
partial def waitRecording (seen : Seen) (doc : OpenDoc)
    (responses : IO.Ref (Std.HashMap RequestID Json)) : ClientM Unit := do
  let id : RequestID := .num (← doc.server.freshId)
  let version ← doc.version.get
  writeRequest
    ⟨id, "textDocument/waitForDiagnostics", WaitForDiagnosticsParams.mk doc.uri version⟩
  loop id
where
  loop (id : RequestID) : ClientM Unit := do
    let message ← readMessage
    recordResponse responses id message
    unless ← seen.waitEnds id message do loop id

/--
Reads the server's messages until each of the requests {name}`requests` has a response, recording
them in {name}`responses`, and gives the responses.
-/
partial def awaitResponses (requests : Requests RequestID)
    (responses : IO.Ref (Std.HashMap RequestID Json)) : ClientM (Requests Json) := do
  let got ← responses.get
  match requests.mapM (m := Option) got.get? with
  | some answered => return answered
  | none =>
    -- No wait for diagnostics is outstanding, so every response belongs to a recorded request.
    recordResponse responses (.str "") (← readMessage)
    awaitResponses requests responses

/--
Hover positions in a text, at the starts of words on lines chosen from a seed. The same seed gives
the same positions for the same text.
-/
public def hoverPositions (text : String) (seed count : Nat) : Array Lsp.Position :=
  let lines := (text.split '\n').toArray
  let positions := runWithSeed (wordStarts (FileMap.ofString text) lines 0 count) seed
  positions.qsort (· < ·) |>.eraseReps

/--
At most {name}`count` of the positions {name}`all`, in order. When there are more, the seed chooses
them, and the same seed chooses the same positions.
-/
def samplePositions (all : Array Lsp.Position) (seed count : Nat) : Array Lsp.Position :=
  if all.size ≤ count then all
  else
    let chosen := runWithSeed ((·.val) <$> Plausible.Gen.permutationOf all.toList) seed
    (chosen.take count).toArray.qsort (· < ·)

/--
The file to which an execution writes the standard error of the server {name}`role`, next to the
document's file. The file stays after an execution that fails, and is removed otherwise.
-/
public def Config.stderrFile (cfg : Config) (role : ServerRole) : System.FilePath :=
  cfg.docPath.withExtension s!"{role.describe}.stderr"

/-- The largest number of bytes kept of a server's standard error. -/
def stderrLimit : Nat := 1024 * 1024

/--
The last bytes of the file {name}`src`, at most {name}`limit` of them, with the number of bytes
before them. Unless the result is the whole file, it starts with a byte that doesn't continue a
UTF-8 character, or after three bytes that do.
-/
def readTail (src : System.FilePath) (limit : Nat) : IO (Nat × ByteArray) := do
  let size := (← src.metadata).byteSize.toNat
  let handle ← IO.FS.Handle.mk src .read
  let mut skipped := 0
  while skipped + limit < size do
    let chunk ← handle.read (min (size - limit - skipped) 65536).toUSize
    if chunk.isEmpty then break
    skipped := skipped + chunk.size
  let rest ← handle.readBinToEnd
  -- The file can have grown since its size was read.
  let grown := rest.size - limit
  let before := skipped + grown
  if before == 0 then return (0, rest)
  let continuing := min 3 ((rest.findIdx? (· &&& 0xC0 != 0x80) grown).getD rest.size - grown)
  return (before + continuing, rest.extract (grown + continuing) rest.size)

/-- The first position from {name}`i` on that doesn't hold a continuation byte of UTF-8. -/
def skipContinuationBytes (bytes : ByteArray) (i : Nat) : Nat :=
  if h : i < bytes.size then
    if bytes[i] &&& 0xC0 == 0x80 then skipContinuationBytes bytes (i + 1) else i
  else i
termination_by bytes.size - i

/--
The position after the character that {name}`String.fromUTF8Lossy` decodes from {name}`bytes` at
{name}`i`, with the number of bytes of that character in the decoded text.
-/
def lossyNext (bytes : ByteArray) (i : Nat) : Nat × Nat :=
  match bytes.utf8DecodeChar? i with
  | some c => (i + c.utf8Size, c.utf8Size)
  | none => (skipContinuationBytes bytes (i + 1), '�'.utf8Size)

/--
The first position in {name}`bytes` where {name}`String.fromUTF8Lossy` starts a character and from
which it decodes at most {name}`limit` bytes of text.
-/
def lossyCut (bytes : ByteArray) (limit : Nat) : Nat := Id.run do
  let mut size := 0
  let mut i := 0
  while i < bytes.size do
    let (next, n) := lossyNext bytes i
    size := size + n
    i := next
  i := 0
  while size > limit do
    let (next, n) := lossyNext bytes i
    size := size - n
    i := next
  return i

/--
Copies the file {name}`src` to {name}`dst`. Bytes that aren't UTF-8 become U+FFFD. A copy longer
than {name}`limit` bytes is cut to its last {name}`limit` bytes, after a line that says how many
bytes of {name}`src` are left out. The copy reads only the file's last {name}`limit` bytes into
memory.
-/
def copyTail (src dst : System.FilePath) (limit : Nat := stderrLimit) : IO Unit := do
  let (skipped, bytes) ← readTail src limit
  let cut := lossyCut bytes limit
  let text := String.fromUTF8Lossy (bytes.extract cut bytes.size)
  let leftOut := skipped + cut
  if leftOut == 0 then IO.FS.writeFile dst text
  else IO.FS.writeFile dst s!"[the first {leftOut} bytes are left out]\n{text}"

/--
Writes the servers' standard error during the last execution with the configuration {name}`cfg` to
{lit}`<filePrefix>stderr-<server>.txt` in {name}`dir`, at most its last {name}`stderrLimit` bytes.
-/
public def writeStderrFiles (cfg : Config) (dir : System.FilePath) (filePrefix : String) :
    IO Unit := do
  IO.FS.createDirAll dir
  for role in [ServerRole.reElaborating, .cold] do
    let file := cfg.stderrFile role
    if ← file.pathExists then
      copyTail file (dir / s!"{filePrefix}stderr-{role.describe}.txt")

/-- The minimum time limit for a server's initialization, in milliseconds. -/
def initializationFloor : Nat := 60000

/-- The server awaited at a step, if there is one. -/
def Step.server? : Step → Option ServerRole
  | .starting | .stopping _ => none
  | .initializing role | .observing _ _ role => some role
  | .reachingCold _ => some .cold
  | .opening | .sending .. | .waiting .. | .waitingAfterLast _ | .awaitingEarly _ | .checking _ =>
    some .reElaborating

/--
Describes the exit of a file worker for the report of a crash. A fatal error after the server
reported the header as processed means that the worker exited.
-/
def describeExit (exit : WorkerExit) (headerProcessed : Bool) : String :=
  match exit with
  | .code1 => "exited with code 1"
  | .otherCode => "exited with a code other than 0, 1 and 2"
  | .fatalError =>
    if headerProcessed then "exited"
    else "exited, or it couldn't process the document's header"

/--
The crash at {name}`step` of a server whose file worker has exited, if one has, with {name}`detail`
in its report. When the file workers of both servers exited, the crash is that of
the server awaited at the step, or of the re-elaborating server if none is.
-/
def workerCrash? (step : Step) (seen : ServerRole → Seen) (detail : String) :
    IO (Option Failure) := do
  let roles := (step.server?.toList ++ [ServerRole.reElaborating, .cold]).eraseDups
  for role in roles do
    if let some exit ← (seen role).workerExit.get then
      let headerProcessed ← (seen role).headerProcessed.get
      let crash : ServerCrash :=
        { role, headerProcessed, exit := describeExit exit headerProcessed }
      return some (.crash step.sequence s!"error while {step.description}: {detail}" crash)
  return none

/-- The step that an execution is at, and whether the watchdog stopped the execution there. -/
inductive Status where
  | running (step : Step)
  /--
  The watchdog stopped the execution at {name}`step`. {name}`crash?` is the crash of a server whose
  file worker had exited when the watchdog's limit passed, if there is one.
  -/
  | stopped (step : Step) (crash? : Option Failure)

def Status.step : Status → Step
  | .running step | .stopped step _ => step

/--
The watchdog of an execution, which stops the execution's servers when a wait on one of them lasts
too long.
-/
structure Watchdog where
  /-- The limit for each wait on a server, in milliseconds. -/
  limit : Nat
  /-- The step that the execution is at, and whether the watchdog stopped the execution there. -/
  status : IO.Ref Status
  /-- The actions that stop the execution's servers. -/
  stops : IO.Ref (Array (IO Unit))
  /-- What the fuzzer has seen of each server of the execution. -/
  seen : ServerRole → Seen

/--
Runs an action on the server of {name}`client` within {name}`limit` milliseconds. When the limit
passes, the watchdog records whether a file worker has exited, stops every server of the execution
and throws an error.
-/
def Watchdog.guard (w : Watchdog) (client : Client) (act : ClientM α) (limit : Nat := w.limit) :
    IO α := do
  match ← finishesWithin limit (act.run client) with
  | some x => return x
  | none =>
    let error := "the watchdog stopped the execution"
    let step := (← w.status.get).step
    -- Stopping the servers kills their file workers, which the readers of the servers' messages
    -- can see as exits. The exits that happened before are recorded first.
    w.status.set (.stopped step (← workerCrash? step w.seen error))
    for stop in ← w.stops.get do stop
    throw <| IO.userError error

/-- The guard that runs each request to a server or wait on it within the watchdog's limit. -/
def Watchdog.each (w : Watchdog) : Guard := fun act => do w.guard (← read) act

/--
Observes a document on the server of {name}`client` as {name}`Fuzz.observe` does, each request
within the watchdog's limit.
-/
def Watchdog.observe (w : Watchdog) (client : Client) (doc : OpenDoc) (text : String)
    (rendered : Array RenderedDiagnostic) (positions uses proofStates : Array Lsp.Position)
    (interval : Nat := 0) : IO Observation :=
  (Fuzz.observe doc text rendered positions uses proofStates w.each interval).run client

/--
Records the step that an execution is at. With verbose output, the fuzzer prints the step with the
milliseconds since {name}`start`.
-/
def recordStep (cfg : Config) (w : Watchdog) (start : Nat) (step : Step) : IO Unit := do
  w.status.set (.running step)
  if cfg.verbose then
    cfg.printLine
      s!"  {(← IO.monoMsNow) - start} ms: edit sequence {step.sequence}: {step.description}"

/-- One server of an execution. -/
structure ExecServer where
  server : Server
  client : Client
  seen : Seen

/--
The options of the fuzzer's servers: those of {name}`reuseTraceOptions` except
{option}`trace.Elab.reuse`, so that the diagnostics have the trace records that the reuse oracle
reads, and {lit}`verso.valueDigest`, with which the diagnostics include digests of the values of the
document and of its top-level blocks.

The messages of {option}`trace.Elab.reuse` in Lean code would become part of the code's
highlighting, and so of the document's value, only after an edit.
-/
def serverOptions : Array String :=
  reuseTraceOptions.filter (· != "-Dtrace.Elab.reuse=true") |>.push "-Dverso.valueDigest=true"

/--
Starts the server {name}`role` and runs {name}`act` with it. The watchdog bounds the server's
initialization, and the server is shut down when {name}`act` ends, within the watchdog's limit. The
server's standard error is written to {name}`Config.stderrFile`.
-/
def startServer (cfg : Config) (w : Watchdog) (start : Nat) (role : ServerRole) (seen : Seen)
    (act : ExecServer → IO α) : IO α := do
  let stderrFile := cfg.stderrFile role
  if let some dir := stderrFile.parent then IO.FS.createDirAll dir
  IO.FS.writeFile stderrFile ""
  let stderrFile ← IO.FS.realPath stderrFile
  withServer (initServer := false) (stderrFile? := some stderrFile) (shutdownLimit := w.limit)
    (workerExit := some seen.workerExit) (shutdown := some seen.shutdown) (onMessage := seen.record)
    cfg.root
    serverOptions fun server => do
      let client ← read
      w.stops.modify (·.push server.stop)
      recordStep cfg w start (.initializing role)
      w.guard client initializeServer (limit := max w.limit initializationFloor)
      act { server, client, seen }

/--
The LSP edits of the reuse fault for {name}`text`, whose top-level blocks are {name}`before`. They
are empty when there is no block to edit.
-/
def reuseFaultEdits (text : String) (before : Array Verso.Doc.Concrete.BlockOutline)
    (editPos : String.Pos.Raw) (oneEdit : Bool) : Array Lsp.TextEdit :=
  match (requiredReusedBlocks before editPos oneEdit |>.map (·.startPos)).max? with
  | none => #[]
  | some start =>
    let inserted := "x"
    let pos := (FileMap.ofString text).utf8PosToLspPos start
    let after : Lsp.Position := { pos with character := pos.character + inserted.utf16Length }
    #[{ range := ⟨pos, pos⟩, newText := inserted }, { range := ⟨pos, after⟩, newText := "" }]

/-- The state of an execution. -/
structure ExecState where
  cfg : Config
  run : Run
  profile : GenreProfile
  watchdog : Watchdog
  /-- The time when the execution started, in milliseconds of {name}`IO.monoMsNow`. -/
  start : Nat
  /-- The re-elaborating server. -/
  inc : ExecServer
  cold : ExecServer
  /--
  The version of the document that the cold server opened last. Each cold elaboration opens the
  document with the next version.
  -/
  coldVersion : IO.Ref Nat
  /--
  The number of states that the stall oracle didn't judge because the cold elaboration's rest is
  unknown.
  -/
  withoutStallVerdict : IO.Ref Nat

/--
The least interval in milliseconds between the sends of two requests at positions in the text
{name}`text`, as the fuzz run's configuration gives it.
-/
def ExecState.requestInterval (s : ExecState) (text : String) : Nat :=
  Fuzz.requestInterval s.run.config.requestIntervalPerMB text.utf8ByteSize

/-- Records the step that the execution is at, and prints it with verbose output. -/
def ExecState.record (s : ExecState) (step : Step) : IO Unit :=
  recordStep s.cfg s.watchdog s.start step

/-- Runs an action on a server of the execution, within the watchdog's time limit. -/
def ExecState.guard [MonadLiftT IO m] (s : ExecState) (server : ExecServer) (act : ClientM α) :
    m α :=
  monadLift (s.watchdog.guard server.client act)

/--
The text elaborated by the cold server for {name}`text`: with the semantic fault, {name}`text`
followed by the fault's text.
-/
def ExecState.coldText (s : ExecState) (text : String) : String :=
  match s.cfg.injectedFault with
  | some (.semantic extra) => text ++ extra
  | _ => text

/--
The diagnostics of the re-elaborating server's document, each request and wait within the
watchdog's limit.
-/
def ExecState.diagnostics (s : ExecState) (doc : OpenDoc) : IO (Array RenderedDiagnostic) :=
  (doc.renderedDiagnostics s.watchdog.each).run s.inc.client

/-- When a server started on a state that the stall oracle times. -/
structure Started where
  /-- The time when the fuzzer started writing the state's text, in nanoseconds. -/
  time : Nat
  /-- The version of the server's document that has the state's text. -/
  version : Nat

/--
The first line, counted from 0, of the top-level block of {name}`text` that contains the position
{name}`pos`. The top-level blocks are those of the diagnostics {name}`diags` of {name}`text`, and
the document's header ends at {name}`headerEnd`. When no block starts before {name}`pos`, the line
is the one after the header, or 0 when {name}`pos` is in the header or at its end.
-/
def blockLine (text : String) (headerEnd : Lsp.Position) (diags : Array TextDiagnostic)
    (pos : String.Pos.Raw) : Nat :=
  let fileMap := FileMap.ofString text
  let blocks := blockOutlines diags
  if blocks.any (·.range?.any (·.start < pos)) then
    (fileMap.utf8PosToLspPos (commandStart blocks pos)).line
  else if compare (fileMap.utf8PosToLspPos pos) headerEnd == .gt then
    if headerEnd.character == 0 then headerEnd.line else headerEnd.line + 1
  else 0

/--
The LSP edit that gives a state that the stall oracle times: when the re-elaborating server started
on it, and the line of the state's first change that {name}`blockLine` gives.
-/
structure TimedEdit where
  started : Started
  editLine : Nat

/-- A cold elaboration that has started: the text opened in the cold server, and when. -/
structure ColdElaboration where
  text : String
  started : Started
  /--
  When the cold server was suspended until the LSP edit that gives the state is sent, the time in
  nanoseconds at which the suspension had certainly started.
  -/
  suspendedAt? : Option Nat := none
  /-- The nanoseconds during which the cold server was certainly suspended. -/
  suspendedNs : Nat := 0
  /-- When the cold server was resumed after its suspension, in nanoseconds. -/
  resumedAt? : Option Nat := none

/-- The cold server's document, which has the URI of the re-elaborating server's document. -/
def ExecState.coldDoc (s : ExecState) (uri : DocumentUri) : OpenDoc :=
  { server := s.cold.server, uri, version := s.coldVersion }

/--
Opens the cold server's text for {name}`text` in the cold server, which elaborates it from then on.
The cold server's timeline starts empty.
-/
def ExecState.startCold (s : ExecState) (uri : DocumentUri) (text : String) :
    IO ColdElaboration := do
  let coldText := s.coldText text
  let version := (← s.coldVersion.get) + 1
  s.cold.seen.opened coldText version
  s.cold.seen.timeline.set #[]
  let time ← IO.monoNanosNow
  s.guard s.cold ((s.coldDoc uri).reopen coldText)
  return { text := coldText, started := { time, version } }

/--
Waits for the diagnostics of the cold elaboration {name}`cold`, observes it as {name}`observe` does
and closes the document. Each request and wait has the watchdog's limit.
-/
def ExecState.observeCold (s : ExecState) (uri : DocumentUri) (cold : ColdElaboration)
    (positions uses proofStates : Array Lsp.Position) : IO Observation := do
  let guard : Guard := @Watchdog.each s.watchdog
  ReaderT.run (r := s.cold.client) do
    let doc := s.coldDoc uri
    guard (waitForDiagnostics s.cold.seen doc)
    let obs ←
      observe doc cold.text (← doc.renderedDiagnostics guard) positions uses proofStates guard
        (s.requestInterval cold.text)
    guard doc.close
    return obs

/--
The time of the first report in a timeline that version {name}`version` of the document is
processed: a {lit}`$/lean/fileProgress` notification for that version without processing ranges.
-/
def doneTime? (timeline : Array ProgressReport) (version : Nat) : Option Nat :=
  (timeline.find? fun r => r.version == some version && r.ranges.isEmpty).map (·.time)

/--
The time of the first report in a timeline that the processing of version {name}`version` of the
document has reached line {name}`line`, counted from 0: each of its processing ranges ends at the
start of that line or before, or starts on that line or after. A range that ends before the line
belongs to work on earlier blocks that runs on its own, such as a proof.
-/
def reachedTime? (timeline : Array ProgressReport) (version line : Nat) : Option Nat :=
  (timeline.find? fun r => r.version == some version && r.ranges.all (beforeOrAfter line)).map
    (·.time)
where
  beforeOrAfter (line : Nat) (r : Lsp.Range) : Bool :=
    r.end.line < line || (r.end.line == line && r.end.character == 0) || r.start.line ≥ line

/--
The milliseconds of a cold elaboration's rest in a timeline, from the first report that version
{name}`version` is processing line {name}`line` or a later one to the report that the version is
processed. The time of the suspension {name}`suspension?`, given by its start and end in
nanoseconds, doesn't count.

The first report has reached the line, as {name}`reachedTime?` says, and has a processing range that
starts on the line or after. The rest is unknown when the processing ends before such a report or
before the suspension ends.
-/
def coldRestMs? (timeline : Array ProgressReport) (version line : Nat)
    (suspension? : Option (Nat × Nat)) : Option Nat := do
  let first ← timeline.find? fun r =>
    r.version == some version && r.ranges.any (·.start.line ≥ line) &&
      r.ranges.all (reachedTime?.beforeOrAfter line)
  let done ← doneTime? timeline version
  guard (first.time ≤ done)
  let suspendedNs ← match suspension? with
    | none => pure 0
    | some (stopped, resumed) => do
      guard (resumed < done)
      pure (resumed - Nat.max first.time stopped)
  return (done - first.time - suspendedNs) / 1000000

/-- The number of ranges of a progress sample that a stall failure's report keeps. -/
def sampleRanges : Nat := 6

/--
The processing ranges of version {name}`version` at intervals of a wait that started at
{name}`start` and lasted {name}`ms` milliseconds: about ten samples, at least 250 ms apart. A sample
has the ranges of the last report before its time, and there is none before the first report.
-/
def progressSamples (timeline : Array ProgressReport) (version start ms : Nat) :
    Array ProgressSample := Id.run do
  let reports := timeline.filter (·.version == some version)
  let interval := Nat.max 250 (ms / 10)
  let mut samples := #[]
  for k in 1...(ms / interval + 1) do
    let time := start + k * interval * 1000000
    if let some r := (reports.filter (·.time ≤ time)).back? then
      samples := samples.push { ms := k * interval, ranges := r.ranges.extract 0 sampleRanges }
  return samples

/-- Milliseconds between two times in nanoseconds. -/
def msBetween (start stop : Nat) : Nat := (stop - start) / 1000000

/--
The positions of the second characters of the uses of links and footnotes in {name}`text`, the
concretized text of a surface document.
-/
def usePositions (p : GenreProfile) (surfaceDoc : Part NodeId) (text : String) :
    Array Lsp.Position :=
  let fileMap := FileMap.ofString text
  (labelRanges p surfaceDoc).flatMap fun r => r.uses.map (secondCharacter fileMap)

/--
Applies the stall oracle to the state after LSP edit {name}`edit` of edit sequence
{name}`sequence`, which the re-elaborating server started on as {name}`inc` and the cold server as
{name}`cold`. Both servers have reported the state as processed. {name}`editLine` is the line of the
state's first change that {name}`blockLine` gives. With
{name}`Config.durations?`, the durations are appended to that file.

The cold elaboration's rest is measured as {name}`coldRestMs?` says, without the time during which
the cold server was suspended. When the rest is unknown, the state doesn't get a verdict and is
counted in {name}`ExecState.withoutStallVerdict`.
-/
def ExecState.checkStall (s : ExecState) (inc : Started) (coldElab : ColdElaboration)
    (sequence edit : Nat) (atEnd : Bool) (editLine lines : Nat) : ExceptT Failure IO Unit := do
  let cold := coldElab.started
  let incTimeline ← s.inc.seen.timeline.get
  let coldTimeline ← s.cold.seen.timeline.get
  let some incDone := doneTime? incTimeline inc.version
    | throwThe IO.Error <| IO.userError s!"the re-elaborating server reported version \
        {inc.version} as processed without a progress notification that says so"
  let some coldDone := doneTime? coldTimeline cold.version
    | throwThe IO.Error <| IO.userError s!"the cold server reported version {cold.version} as \
        processed without a progress notification that says so"
  let incMs := msBetween inc.time incDone
  let coldMs := msBetween cold.time coldDone
  let suspension? :=
    coldElab.resumedAt?.map fun resumed => (resumed - coldElab.suspendedNs, resumed)
  let coldRestMs? := coldRestMs? coldTimeline cold.version editLine suspension?
  if let some file := s.cfg.durations? then
    let line := Json.mkObj [
      ("seed", toJson s.run.seed?), ("size", toJson s.run.size?),
      ("profile", toJson s.run.script.profile), ("delay", s.run.delay.describe),
      ("sequence", sequence), ("edit", edit), ("atEnd", atEnd), ("lines", lines),
      ("editLine", editLine), ("incMs", incMs), ("coldMs", coldMs),
      ("coldRestMs", toJson coldRestMs?), ("suspendedMs", toJson (coldElab.suspendedNs / 1000000))]
    let h ← IO.FS.Handle.mk file .append
    h.putStrLn line.compress
  unless s.run.config.stallCheck do return
  let some coldRestMs := coldRestMs?
    | s.withoutStallVerdict.modify (· + 1)
  if isStall incMs coldRestMs then
    throwThe Failure <| .stall sequence edit atEnd editLine incMs coldRestMs coldMs
      (progressSamples incTimeline inc.version inc.time incMs)

/--
The hover positions in {name}`text` and the sample of the positions {name}`proofStateSites` at which
the state after LSP edit {name}`edit` of edit sequence {name}`sequence` is observed. The hover seed
chooses them.
-/
def ExecState.requestPositions (s : ExecState) (text : String) (sequence edit : Nat)
    (proofStateSites : Array Lsp.Position) : Array Lsp.Position × Array Lsp.Position :=
  let seed := s.run.hoverSeed + 1000 * sequence + edit
  (hoverPositions text seed s.run.config.hovers,
    samplePositions proofStateSites seed s.run.config.proofStates)

/--
Compares the state of the re-elaborating server after the LSP edits {name}`sentEdits` of edit
sequence {name}`sequence` with the cold elaboration {name}`cold` of {name}`text`. The state's
interactive diagnostics are {name}`rendered`. Go to definition and highlighting are compared at
{name}`uses`, and the proof states at a sample of {name}`proofStateSites` that is chosen by the
hover seed. When the state comes from the LSP edit {name}`inc?`, the stall oracle is applied after
the semantic oracle. The result is the observation of the re-elaborating server.
-/
def ExecState.compareWithCold (s : ExecState) (doc : OpenDoc)
    (rendered : Array RenderedDiagnostic) (text : String) (sequence : Nat)
    (sentEdits : Array Lsp.TextEdit) (atEnd : Bool) (uses proofStateSites : Array Lsp.Position)
    (cold : ColdElaboration) (inc? : Option TimedEdit) : ExceptT Failure IO Observation := do
  let edit := sentEdits.size
  let (positions, proofStates) := s.requestPositions text sequence edit proofStateSites
  match s.cfg.injectedFault with
  | some .publishedOnly =>
    s.inc.client.recordPublication {
      uri := doc.uri, isIncremental? := some true
      diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, message := "Lorem ipsum" }] }
  | some .unpublished => s.inc.client.shown.modify (·.erase doc.uri)
  | _ => pure ()
  s.record (.observing sequence edit .reElaborating)
  let incObs ← s.watchdog.observe s.inc.client doc text rendered positions uses proofStates
    (s.requestInterval text)
  s.record (.observing sequence edit .cold)
  let coldObs ← s.observeCold doc.uri cold positions uses proofStates
  let ds := incObs.differences coldObs
  let coldText? := if cold.text == text then none else some cold.text
  unless ds.isEmpty do
    throwThe Failure (.semantic sequence edit atEnd text coldText? sentEdits ds)
  if let some inc := inc? then
    s.checkStall inc.started cold sequence edit atEnd inc.editLine
      (text.split '\n').toList.length
  return incObs

/--
Sends the reuse fault's LSP edits after an edit sequence or an LSP edit and waits for the
diagnostics.
-/
def ExecState.sendReuseFault (s : ExecState) (doc : OpenDoc) (text : String)
    (prev : Array TextDiagnostic) (editPos : String.Pos.Raw) (oneEdit : Bool) : IO Unit := do
  let mut current := text
  for e in reuseFaultEdits text (blockOutlines prev) editPos oneEdit do
    current := applyTextEdit current e
    s.inc.seen.changed e current
    s.guard s.inc (doc.change e)
  s.guard s.inc (waitForDiagnostics s.inc.seen doc)

/--
Applies the reuse oracle to LSP edit {name}`edit` of the {name}`count` LSP edits of edit sequence
{name}`sequence`, once the server has published the edit's diagnostics. The result is the
interactive diagnostics that the oracle checked, which come after the fault's LSP edits when the
reuse fault is injected.

{name}`text` is the text after the LSP edit and {name}`prev` are the diagnostics before it.
{name}`editPos` is the first position that the edit changed, and {name}`changeEnd` is the end of its
change in the text before it. The rule for top-level blocks is the one for an edit sequence of more
than one LSP edit, for the reason that {name}`requiredReusedBlocks` gives. The rule for the children
of lists, description lists and block quotes is the one that {name}`reuseViolation?` gives for one
LSP edit of a longer sequence. With the reuse fault, the fuzzer sends the fault's LSP edits and waits
for the diagnostics after them before it checks.
-/
def ExecState.checkLspEdit (s : ExecState) (doc : OpenDoc) (text : String)
    (prev : Array TextDiagnostic) (editPos changeEnd : String.Pos.Raw) (sequence edit count : Nat) :
    ExceptT Failure IO (Array RenderedDiagnostic) := do
  if let some .reuse := s.cfg.injectedFault then s.sendReuseFault doc text prev editPos false
  let state ← s.diagnostics doc
  let violation? := reuseViolation? s.profile text (blockOutlines prev) editPos false prev
    (state.map (·.diagnostic)) (lspEdit := true) (changeEnd? := some changeEnd)
  if let some v := violation? then
    throwThe Failure (.reuse sequence s!"after LSP edit {edit} of {count}: {v}")
  return state

/--
Waits for {name}`delay` after LSP edit {name}`edit` of the {name}`count` LSP edits of edit sequence
{name}`sequence`, which isn't the sequence's last.
-/
def ExecState.waitBetweenEdits (s : ExecState) (doc : OpenDoc) (delay : Delay)
    (sequence edit count : Nat) : IO Unit := do
  match delay with
  | .ms 0 => pure ()
  | .ms ms => IO.sleep ms.toUInt32
  | .waitForDiagnostics =>
    s.record (.waiting sequence edit count)
    s.guard s.inc (waitForDiagnostics s.inc.seen doc)

/--
The position after a replacement of the text from {name}`start` to {name}`stop` with
{name}`newText` that corresponds to {name}`pos`, or {name}`none` when {name}`pos` is in that range,
including its ends.
-/
def posAfterReplacement (start stop : String.Pos.Raw) (newText : String) (pos : String.Pos.Raw) :
    Option String.Pos.Raw :=
  if pos < start then some pos
  else if stop < pos then some ⟨pos.byteIdx - stop.byteIdx + start.byteIdx + newText.utf8ByteSize⟩
  else none

/--
The text after the LSP edits {name}`edits` of {name}`text`, with the positions {name}`sites` of
{name}`text` moved by the edits. The positions that an LSP edit replaces, and those at its ends, are
left out.
-/
def applyMovingSites (text : String) (sites : Array String.Pos.Raw)
    (edits : Array Lsp.TextEdit) : String × Array String.Pos.Raw := Id.run do
  let mut current := text
  let mut sites := sites
  for e in edits do
    unless sites.isEmpty do
      let fileMap := FileMap.ofString current
      let start := fileMap.lspPosToUtf8Pos e.range.start
      sites := sites.filterMap
        (posAfterReplacement start (fileMap.lspPosToUtf8Pos e.range.end) e.newText)
    current := applyTextEdit current e
  return (current, sites)

/-- What the fuzzer records for an edit sequence's LSP edits, computed before it sends them. -/
structure Burst where
  /--
  For each LSP edit, the header's new end if the edit changes the header, as {name}`headerAfter`
  gives it.
  -/
  headerEnds : Array (Option Lsp.Position)
  /-- The text after the LSP edits. -/
  text : String
  /-- The first position that the LSP edits changed in any state, or the text's end. -/
  editPos : String.Pos.Raw
  /-- The last end of the change in the text before the LSP edits, among the states. -/
  changeEnd : String.Pos.Raw

/--
The burst of the LSP edits {name}`edits` of {name}`text`, whose header ends at {name}`headerEnd`.
-/
def Burst.of (text : String) (headerEnd : Lsp.Position) (edits : Array Lsp.TextEdit) :
    IO Burst := do
  let mut current := text
  let mut editPos := text.rawEndPos
  let mut changeEnd : String.Pos.Raw := 0
  let mut headerEnd := headerEnd
  let mut headerEnds := #[]
  for e in edits do
    current := applyTextEdit current e
    editPos := min editPos (text.firstDiffPos current)
    changeEnd := max changeEnd (Fuzz.changeEnd text current)
    let headerEnd? ← headerAfter headerEnd e current
    if let some newEnd := headerEnd? then headerEnd := newEnd
    headerEnds := headerEnds.push headerEnd?
  return { headerEnds, text := current, editPos, changeEnd }

/-- The result of sending the LSP edits of an edit sequence. -/
structure SentEdits where
  /-- The text after the sequence. -/
  text : String
  /-- The first position that the LSP edits changed in any state, or the text's end. -/
  editPos : String.Pos.Raw
  /-- The last end of the change in the text before the LSP edits, among the states. -/
  changeEnd : String.Pos.Raw
  /--
  The diagnostics before the sequence's last LSP edit, the first position that the edit changed and
  the end of its change, when the fuzzer waits for diagnostics between the sequence's LSP edits.
  -/
  lastEdit? : Option (Array TextDiagnostic × String.Pos.Raw × String.Pos.Raw)
  /--
  The diagnostics after each LSP edit but the last, when the fuzzer waits for the diagnostics
  between LSP edits, and otherwise none.
  -/
  intermediate : Array (Array TextDiagnostic)
  /--
  The sequence's last LSP edit with the cold elaboration of the text after it, which started when
  the edit was sent. There is none when the sequence has no LSP edits.
  -/
  last? : Option (TimedEdit × ColdElaboration)

/--
Waits until the progress of version {name}`version` has reached line {name}`line` or the task is
cancelled.
-/
partial def waitReached (seen : Seen) (version line : Nat) : IO Unit := do
  unless (reachedTime? (← seen.timeline.get) version line).isSome || (← IO.checkCanceled) do
    IO.sleep 5
    waitReached seen version line

/--
Sends the signal {name}`signal`, such as {lit}`-STOP`, to all processes of a server, with the file
workers and their descendants. Each process receives the signal before its parent.
-/
def signalServer (server : ExecServer) (signal : String) : IO Unit := do
  let lake := server.client.process.pid
  let pids := (#[lake] ++ (← descendants lake)).reverse.map toString
  discard <| IO.Process.output { cmd := "kill", args := #[signal] ++ pids }

/--
Opens the cold server's text for {name}`text` in the cold server and waits, within the watchdog's
limit, until the cold elaboration has reached line {name}`line`, as {name}`reachedTime?` says. With
{name}`suspend`, the cold server's processes, its file workers included, are then suspended until
{lit}`ExecState.sendTimed` resumes them.
When the fuzz run's stall oracle is off, the fuzzer doesn't wait and doesn't suspend the server.
-/
def ExecState.startColdAt (s : ExecState) (uri : DocumentUri) (text : String) (line : Nat)
    (suspend : Bool := false) : IO ColdElaboration := do
  let cold ← s.startCold uri text
  unless s.run.config.stallCheck do return cold
  s.guard s.cold (waitReached s.cold.seen cold.started.version line : IO Unit)
  unless suspend do return cold
  signalServer s.cold "-STOP"
  return { cold with suspendedAt? := some (← IO.monoNanosNow) }

/--
Sends the LSP edit {name}`e`, which gives a state that the stall oracle times. The cold
elaboration {name}`cold` of the state's text has reached line {name}`editLine`, the line of the
state's first change that {name}`blockLine` gives. The re-elaborating server's timeline
starts empty. A suspended cold server is resumed right after the LSP edit. With the stall fault,
the re-elaborating server's processes, its file workers included, are suspended from before the LSP
edit until the fault's time after it.
-/
def ExecState.sendTimed (s : ExecState) (doc : OpenDoc) (e : Lsp.TextEdit)
    (cold : ColdElaboration) (editLine : Nat) : IO (TimedEdit × ColdElaboration) := do
  let stallMs? := match s.cfg.injectedFault with
    | some (.stall ms) => some ms
    | _ => none
  if stallMs?.isSome then signalServer s.inc "-STOP"
  s.inc.seen.timeline.set #[]
  let time ← IO.monoNanosNow
  s.guard s.inc (doc.change e)
  let started := { time, version := ← doc.version.get }
  let cold ← match cold.suspendedAt? with
    | some stopped =>
      let resumed ← IO.monoNanosNow
      signalServer s.cold "-CONT"
      pure { cold with
        suspendedAt? := none, suspendedNs := resumed - stopped, resumedAt? := some resumed }
    | none => pure cold
  if let some ms := stallMs? then
    IO.sleep ms.toUInt32
    signalServer s.inc "-CONT"
  return ({ started, editLine }, cold)

/--
Sends the LSP edits of an edit sequence, comparing intermediate states as the fuzz run's
configuration says.

The fuzzer computes what it records for each LSP edit before it sends the first one. Between two
LSP edits, it does only what the delay, the reuse oracle and the comparison of the intermediate
state need.

When the fuzzer waits for diagnostics between LSP edits, it checks each LSP edit that isn't the
last with {name}`ExecState.checkLspEdit`. {name}`prev` are the diagnostics before the sequence.

The proof states of an intermediate state are compared at the positions {name}`proofStateSites` of
{name}`text`, moved by the LSP edits sent before the state. The positions that an LSP edit
replaces, and those at its ends, are left out.

The cold elaboration of each compared state starts before the re-elaborating server receives the
state's text. The fuzzer sends the LSP edit that gives the state once the cold elaboration has
reached the top-level block of the first change since the last state that the fuzzer read, so that
the rest of the cold elaboration and the re-elaborating server's work start together. Without a wait
between LSP edits, only the last state is compared. Its cold elaboration reaches the block of the
sequence's first change before the first LSP edit, and the cold server is suspended from then until
the last LSP edit.
-/
def ExecState.sendEdits (s : ExecState) (doc : OpenDoc) (text : String)
    (prev : Array TextDiagnostic) (edits : Array Lsp.TextEdit) (split : SplitStrategy)
    (sequence : Nat) (proofStateSites : Array Lsp.Position) : ExceptT Failure IO SentEdits := do
  let delay := s.run.delayFor split
  let compares := s.run.comparesStates split
  let burst ← Burst.of text (← s.inc.seen.headerEnd.get) edits
  -- The last state that the fuzzer read, the number of LSP edits before it, the proof states' sites
  -- in it, and its diagnostics
  let mut read := text
  let mut readAt := 0
  let mut sites := proofStateSites.map (FileMap.ofString text).lspPosToUtf8Pos
  let mut before := prev
  let mut intermediate := #[]
  let mut last? := none
  let waits := delay matches .waitForDiagnostics
  -- The text after the LSP edits sent so far, which the fuzzer keeps only when it waits
  let mut after := text
  -- Without waits, the cold elaboration of the text after the sequence reaches the block of the
  -- sequence's first change before the first LSP edit is sent, and it is suspended until the last
  let prepared ← if !waits && !edits.isEmpty then
      s.record (.reachingCold sequence)
      let line := blockLine text (← findHeaderEnd text) prev burst.editPos
      pure (some (← s.startColdAt doc.uri burst.text line (suspend := true), line))
    else pure none
  for e in edits, headerEnd? in burst.headerEnds, j in 1...(edits.size + 1) do
    if waits then after := applyTextEdit after e
    -- The states that are compared with cold elaborations: the last, and with `wait`, the others
    -- when the sequence's intermediate states are compared. With `wait`, the cold elaboration of
    -- each of them reaches the block of the LSP edit's first change before the LSP edit is sent.
    let timed? ←
      if j == edits.size || (compares && waits) then
        let (cold, line) ← match prepared with
          | some prepared => pure prepared
          | none =>
            s.record (.reachingCold sequence)
            let line := blockLine read (← findHeaderEnd read) before (read.firstDiffPos after)
            pure (← s.startColdAt doc.uri after line, line)
        s.record (.sending sequence j edits.size)
        s.inc.seen.sent headerEnd?
        some <$> s.sendTimed doc e cold line
      else
        s.record (.sending sequence j edits.size)
        s.inc.seen.sent headerEnd?
        s.guard s.inc (doc.change e)
        pure none
    last? := timed?
    if j < edits.size then
      s.waitBetweenEdits doc delay sequence j edits.size
      if delay matches .waitForDiagnostics then
        let last := read
        (read, sites) := applyMovingSites read sites (edits.extract readAt j)
        readAt := j
        let state ← s.checkLspEdit doc read before (last.firstDiffPos read)
          (changeEnd last read) sequence j edits.size
        if let some (timed, cold) := timed? then
          discard <| s.compareWithCold doc state read sequence (edits.extract 0 j) false #[]
            (sites.map (FileMap.ofString read).utf8PosToLspPos) cold (some timed)
        before := state.map (·.diagnostic)
        intermediate := intermediate.push before
  let lastEdit? :=
    if delay matches .waitForDiagnostics then
      some (before, read.firstDiffPos burst.text, changeEnd read burst.text)
    else none
  return {
    text := burst.text, editPos := burst.editPos, changeEnd := burst.changeEnd, lastEdit?,
    intermediate, last? }

/--
Applies the language server oracle after an edit sequence, unless the fuzz run's configuration
switches it off.
-/
def ExecState.checkLanguageServer (s : ExecState) (doc : OpenDoc) (text : String)
    (surfaceDoc : Part NodeId) (sequence : Nat) : ExceptT Failure IO Unit := do
  unless s.run.config.languageServerChecks do return
  s.record (.checking sequence)
  -- The language server checks don't read node IDs, so the injected part doesn't need one.
  let surfaceDoc := surfaceDoc.eraseIds
  let surfaceDoc := match s.cfg.injectedFault with
    | some .languageServer =>
      { surfaceDoc with subParts := surfaceDoc.subParts.push (Unidentified.Part.mk "Lorem ipsum") }
    | _ => surfaceDoc
  let name := s!"sequence {sequence}"
  let (report, ok) ←
    (checkOpenDoc doc s.profile surfaceDoc text name s.watchdog.each
      (← pacer (s.requestInterval text))).run s.inc.client
  unless ok do throwThe Failure (.languageServer sequence report)

/--
Applies the reuse, language server, semantic, stall and early request oracles after an edit
sequence. The diagnostics before the sequence are {name}`prev`, and the interactive diagnostics
after it {name}`rendered`. The cold elaboration of the text after the sequence is {name}`cold`, and
the sequence's last LSP edit is {name}`timed?` when the sequence has LSP edits. {name}`early?` are
the responses to the requests sent right after the last LSP edit, when the fuzz run sent them.
{name}`editPos` is the first position that the sequence changed, and {name}`changeEnd` is the end
of its change in the text before it.

{name}`waited` is true when the sequence has more than one LSP edit and the fuzzer waited for the
diagnostics after each of them, and {name}`intermediate` are then the diagnostics after each LSP
edit but the last. When the sequence has more than one LSP edit and the fuzzer didn't wait between
them, {name}`states` are the top-level blocks of each of its states. They go from the state before
the sequence to the state after it, and otherwise there are none.
-/
def ExecState.applyOracles (s : ExecState) (doc : OpenDoc) (text : String)
    (prev : Array TextDiagnostic) (rendered : Array RenderedDiagnostic)
    (editPos changeEnd : String.Pos.Raw) (surfaceDoc : Part NodeId) (sequence : Nat) (edits : Array Lsp.TextEdit) (waited : Bool)
    (intermediate : Array (Array TextDiagnostic)) (states : Array (Array Syntax))
    (cold : ColdElaboration) (timed? : Option TimedEdit) (early? : Option (Requests Json)) :
    ExceptT Failure IO Unit := do
  let diags := rendered.map (·.diagnostic)
  let violation? :=
    reuseViolation? s.profile text (blockOutlines prev) editPos (edits.size == 1) prev diags
      (waited := waited) (intermediate := intermediate) (states := states)
      (changeEnd? := some changeEnd)
  if let some v := violation? then throwThe Failure (.reuse sequence v)
  s.checkLanguageServer doc text surfaceDoc sequence
  let settled ← s.compareWithCold doc rendered text sequence edits true
    (usePositions s.profile surfaceDoc text)
    ((expectedProofStates s.profile surfaceDoc).map (·.position)) cold timed?
  if let some early := early? then
    let early := match s.cfg.injectedFault with
      | some .early => { early with symbols := Json.arr #[] }
      | _ => early
    let disagreements := (early.observation text).earlyDisagreements settled
    if let some (method, pos?, e, r) := disagreements[0]? then
      let place := (pos?.map fun (p : Lsp.Position) => s!" at {p.line + 1}:{p.character}").getD ""
      let cut (j : Json) : String :=
        let t := j.compress
        if t.length > 600 then s!"{(t.take 600).copy}…" else t
      throwThe Failure <| .early sequence method
        s!"the response to {method}{place} sent right after the last LSP edit differs from the \
          response once the state is processed\nearly: {cut e}\nsettled: {cut r}"

/--
Sends an edit sequence, waits for the diagnostics after it and applies the oracles. The result is
the text and the diagnostics after the sequence. The surface document before the sequence is
{name}`before`, and {name}`surfaceDoc` after it.

When the fuzzer waits for the diagnostics between LSP edits, the reuse oracle checks the last LSP
edit on its own too, as {name}`ExecState.sendEdits` checks the ones before it, and it requires
children at the sequence's end as it does after a sequence of one LSP edit. A child that differs in
one of the intermediate states isn't required. A sequence of one LSP edit is left to the check of
the whole sequence, whose rule for it is stricter. With any other
delay, the reuse oracle requires the children of {lit}`requiredAcrossStates` at the sequence's end.
-/
def ExecState.sendSequence (s : ExecState) (doc : OpenDoc) (text : String)
    (prev : Array TextDiagnostic) (edits : Array Lsp.TextEdit) (split : SplitStrategy)
    (before surfaceDoc : Part NodeId) (sequence : Nat) :
    ExceptT Failure IO (String × Array TextDiagnostic) := do
  let proofStateSites := (expectedProofStates s.profile before).map (·.position)
  let { text := after, editPos, changeEnd, lastEdit?, intermediate, last? } ←
    s.sendEdits doc text prev edits split sequence proofStateSites
  -- The requests sent right after the last LSP edit, and the responses to them so far
  let early? ← if s.run.sendsEarly sequence && !edits.isEmpty then
      let (positions, proofStates) := s.requestPositions after sequence edits.size
        ((expectedProofStates s.profile surfaceDoc).map (·.position))
      let uses := usePositions s.profile surfaceDoc after
      pure (some (← s.guard s.inc
        (sendRequests doc positions uses proofStates (s.requestInterval after))))
    else pure none
  let responses ← IO.mkRef {}
  s.record (.waitingAfterLast sequence)
  s.guard s.inc (waitRecording s.inc.seen doc responses)
  let early? ← early?.mapM fun requests => do
    s.record (.awaitingEarly sequence)
    s.guard s.inc (awaitResponses requests responses)
  let waited := edits.size > 1 && lastEdit?.isSome
  if let some (lastPrev, lastEditPos, lastChangeEnd) := lastEdit? then
    if edits.size > 1 then
      discard <| s.checkLspEdit doc after lastPrev lastEditPos lastChangeEnd sequence edits.size
        edits.size
  -- Each state is parsed from the first top-level block on, after the document's header.
  let states ← match edits.size > 1 && !waited, (blockOutlines prev)[0]? with
    | true, some first =>
      let (_, texts) := edits.foldl (init := (text, #[text])) fun (current, ts) e =>
        let next := applyTextEdit current e
        (next, ts.push next)
      texts.mapM (parseTopLevelBlocks · first.startPos)
    | _, _ => pure #[]
  if let some .reuse := s.cfg.injectedFault then
    s.sendReuseFault doc after prev editPos (edits.size == 1)
  let rendered ← s.diagnostics doc
  -- A sequence without LSP edits leaves the text as it was, and its cold elaboration starts now.
  let (timed?, cold) ← match last? with
    | some (timed, cold) => pure (some timed, cold)
    | none => pure (none, ← s.startCold doc.uri after)
  s.applyOracles doc after prev rendered editPos changeEnd surfaceDoc sequence edits waited
    intermediate states cold timed? early?
  return (after, rendered.map (·.diagnostic))

/-- Opens the base document in the re-elaborating server and waits for its diagnostics. -/
def ExecState.openBase (s : ExecState) (text : String) : IO (OpenDoc × Array TextDiagnostic) := do
  s.record .opening
  -- `Server.openDoc` opens the document as version 1.
  s.inc.seen.opened text 1
  let doc ← s.guard s.inc (s.inc.server.openDoc s.cfg.docPath text)
  s.guard s.inc (waitForDiagnostics s.inc.seen doc)
  return (doc, (← s.diagnostics doc).map (·.diagnostic))

/--
Opens the base document, sends each edit sequence and applies the oracles after each. The result is
the first failure, if there is one.
-/
def ExecState.sendScript (s : ExecState) (base : String)
    (sequences : Array (Array Lsp.TextEdit × Part NodeId × SplitStrategy)) :
    IO (Option Failure) := do
  let sent : ExceptT Failure IO Unit := do
    let mut text := base
    let (doc, baseDiags) ← s.openBase text
    let mut diags := baseDiags
    let mut before := s.run.script.base
    for (edits, surfaceDoc, split) in sequences, i in 1...(sequences.size + 1) do
      (text, diags) ← s.sendSequence doc text diags edits split before surfaceDoc i
      before := surfaceDoc
    s.record (.stopping sequences.size)
    if let some .hangingShutdown := s.cfg.injectedFault then
      let lake := s.inc.client.process.pid
      for pid in #[lake] ++ (← childProcesses lake) do
        discard <| IO.Process.output { cmd := "kill", args := #["-STOP", toString pid] }
  match ← sent.run with
  | .ok () => return none
  | .error f => return some f

/--
The failure of a server's shutdown, if one failed: a liveness failure if the server didn't exit in
time, and otherwise a crash if it exited with a code other than 0 or an error ended the shutdown.
-/
def shutdownFailure? (w : Watchdog) : IO (Option Failure) := do
  let step := (← w.status.get).step
  for role in [ServerRole.reElaborating, .cold] do
    let crash (detail : String) : Failure :=
      .crash step.sequence s!"error while {step.description}: the {role.describe} server {detail}"
        none
    match ← (w.seen role).shutdown.get with
    | some .late =>
      return some (.liveness step.sequence step (← (w.seen role).progress.get)
        (← (w.seen role).messages.get))
    | some (.exited code) =>
      if code != 0 then return some (crash s!"exited with code {code}")
    | some (.failed e) => return some (crash s!"couldn't be shut down: {e}")
    | none => pure ()
  return none

/--
The failure for an error that ended an execution. When the watchdog stopped the execution, it is the
crash of a server whose file worker had exited by then, and otherwise a liveness failure. An exit
reported after the watchdog stopped the servers doesn't count. When the watchdog didn't stop the
execution, it is a crash of a server if a file worker exited, and otherwise a crash without a
server.
-/
def failureOfError (w : Watchdog) (e : IO.Error) : IO Failure := do
  match ← w.status.get with
  | .stopped _ (some crash) => return crash
  | .stopped step none =>
    let seen := w.seen (step.server?.getD .reElaborating)
    let processing ← seen.progress.get
    return .liveness step.sequence step processing (← seen.messages.get)
  | .running step =>
    if let some f ← workerCrash? step w.seen (toString e) then return f
    return .crash step.sequence s!"error while {step.description}: {e}" none

/--
The genre profile, the base document's text and the LSP edit sequences of a fuzz run. Each edit
sequence is paired with the surface document after it and with the splitting strategy of its edit.
The result is a crash if the genre profile is unknown or the edit script can't be replayed.
-/
def prepare (run : Run) : Except Failure
    (GenreProfile × String × Array (Array Lsp.TextEdit × Part NodeId × SplitStrategy)) := do
  let some p := profile? run.script.profile
    | throw (.crash 0 s!"unknown genre profile '{run.script.profile}'" none)
  match run.script.replay, run.script.editedDocs with
  | .ok r, .ok docs =>
    return (p, r.base, r.sequences.zip (docs.zip (run.script.edits.map (·.split))))
  | .error e, _ => throw (.crash 0 s!"the edit script can't be replayed: {e}" none)
  -- Unreachable: when replay succeeds for an edit script, `editedDocs` succeeds too
  -- (EditScript.editedDocs_of_replay_eq_ok).
  | .ok _, .error e => panic! s!"replay succeeded for the edit script, but editedDocs failed: {e}"

/-- The outcome of a fuzz run's execution. -/
public structure Executed where
  /-- The first failure, if there is one. -/
  failure? : Option Failure
  /--
  The number of compared states that the stall oracle didn't judge because the cold elaboration's
  rest is unknown.
  -/
  withoutStallVerdict : Nat := 0

/--
Executes a fuzz run in a re-elaborating server and a cold server, giving the first failure if there
is one and the number of states without a verdict of the stall oracle. After each edit sequence, the
reuse, language server, semantic and stall oracles are applied in this order. When the fuzzer waits
for diagnostics between LSP edits, the reuse oracle is also applied after each LSP edit.
-/
public def executeCounted (cfg : Config) (run : Run) : IO Executed := do
  let (profile, base, sequences) ← match prepare run with
    | .ok v => pure v
    | .error f => return { failure? := some f }
  let withoutStallVerdict ← IO.mkRef 0
  let status ← IO.mkRef (.running .starting)
  let seenInc ← Seen.new
  let seenCold ← Seen.new
  let seen : ServerRole → Seen
    | .reElaborating => seenInc
    | .cold => seenCold
  let watchdog : Watchdog :=
    { limit := run.config.timeLimit, status, stops := ← IO.mkRef #[], seen }
  let start ← IO.monoMsNow
  let result ← try
      startServer cfg watchdog start .reElaborating (seen .reElaborating) fun inc =>
        startServer cfg watchdog start .cold (seen .cold) fun cold => do
          let coldVersion ← IO.mkRef 0
          let s := { cfg, run, profile, watchdog, start, inc, cold, coldVersion, withoutStallVerdict }
          ExecState.sendScript s base sequences
    catch e => some <$> failureOfError watchdog e
  -- A file worker can exit after the last request to its server, which shows only at the shutdown.
  let result ←
    if result.isSome then pure result
    else workerCrash? (← status.get).step seen "the server's file worker stopped"
  let result ← if result.isSome then pure result else shutdownFailure? watchdog
  try IO.FS.removeFile cfg.docPath catch _ => pure ()
  if result.isNone then
    for role in [ServerRole.reElaborating, .cold] do
      try IO.FS.removeFile (cfg.stderrFile role) catch _ => pure ()
  return { failure? := result, withoutStallVerdict := ← withoutStallVerdict.get }

/--
Executes a fuzz run in a re-elaborating server and a cold server, giving the first failure if there
is one, as {name}`executeCounted` does.
-/
public def execute (cfg : Config) (run : Run) : IO (Option Failure) :=
  (·.failure?) <$> executeCounted cfg run
