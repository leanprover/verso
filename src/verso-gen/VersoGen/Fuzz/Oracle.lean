/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Server.Reuse
public import VersoGen.Fuzz.Report

set_option doc.verso true

/-!
The fuzzer's oracles, which decide whether a fuzz run has failed. The semantic oracle compares the
re-elaborating server's observations with those of a cold elaboration of the same text. The reuse
oracle fails when a new trace record of the trace class `Elab.Verso.blocks`, which gives a top-level
block's outline and the time when it was elaborated, shows that a block of
{lit}`requiredReusedBlocks` was elaborated again. The language server oracle compares the responses
to LSP requests with the surface document. The liveness oracle fails when the watchdog of an
execution stops it.
-/

namespace VersoGen.Fuzz

open Lean Lean.Lsp

open VersoGen.Server Verso.Doc.Concrete.ReuseMeasure

open Verso.Doc.Concrete (BlockOutline)

/-- The responses to go to definition and highlighting at the use of a link or footnote. -/
public structure AtUse where
  /-- The position of the use's second character. -/
  position : Lsp.Position
  /-- The response to {lit}`textDocument/definition`. -/
  definition : Json
  /-- The response to {lit}`textDocument/documentHighlight`. -/
  highlight : Json
deriving Inhabited

/-- What the fuzzer observes of a document at one moment. -/
public structure Observation where
  /-- The diagnostics, as given by {name}`comparableDiagnostics`. -/
  diagnostics : Array TextDiagnostic
  /-- The response to {lit}`textDocument/documentSymbol`. -/
  symbols : Json
  /-- The response to {lit}`textDocument/foldingRange`. -/
  folding : Json
  /-- The responses to {lit}`textDocument/hover`, with their positions. -/
  hovers : Array (Lsp.Position × Json)
  /-- The responses at the uses of links and footnotes. -/
  uses : Array AtUse := #[]
  /-- The response to {lit}`textDocument/semanticTokens/full`. -/
  tokens : Json := .null
  /-- The proof states, the responses to {lit}`$/lean/plainGoal`, with their positions. -/
  proofStates : Array (Lsp.Position × Json) := #[]
  /-- The diagnostics that an editor shows, as {name}`OpenDoc.shownDiagnostics` gives them. -/
  shown : Array TextDiagnostic := #[]
  /-- The interactive diagnostics, each with its published text. -/
  rendered : Array RenderedDiagnostic := #[]
deriving Inhabited

/--
The diagnostics that an editor shows as the semantic oracle compares them between the servers:
{name}`shown` without the published {lit}`reuse stopped` messages among the interactive diagnostics
{name}`rendered`.
-/
public def comparableShown (shown : Array TextDiagnostic) (rendered : Array RenderedDiagnostic) :
    Array TextDiagnostic :=
  rendered.foldl (init := shown) fun shown r =>
    match isReuseStopped r.diagnostic, r.published with
    | true, #[text] => shown.erase { r.diagnostic with text }
    | _, _ => shown

/--
The changes in the diagnostics that an editor shows: in each server, between the shown diagnostics
and the interactive ones, and then between the two servers' shown diagnostics.
-/
def Observation.shownChanges (inc cold : Observation) : Array Change :=
  let incShown := comparableShown inc.shown inc.rendered
  let coldShown := comparableShown cold.shown cold.rendered
  publishedChanges .reElaborating inc.shown inc.rendered ++
    publishedChanges .cold cold.shown cold.rendered ++
    (coldShown.foldl Array.erase incShown).map (.shown .reElaborating .otherServer) ++
    (incShown.foldl Array.erase coldShown).map (.shown .cold .otherServer)

/--
The changes between an observation of the re-elaborating server, {name}`inc`, and one of the cold
server, in the order diagnostics, published diagnostics, document symbols, folding ranges, hovers,
proof states, go to definition and highlights at each use, semantic tokens. Diagnostics are
compared as multisets.
-/
public def Observation.changes (inc cold : Observation) : Array Change :=
  let json (change : JsonDifference → Change) (i c : Json) : Array Change :=
    (JsonDifference.of? i c).map change |>.toArray
  let hovers := inc.hovers.filterMap fun (pos, h) =>
    hoverChange? pos h (((cold.hovers.find? (·.1 == pos)).map (·.2)).getD .null)
  let proofStates := inc.proofStates.filterMap fun (pos, s) =>
    proofStateChange? pos s (((cold.proofStates.find? (·.1 == pos)).map (·.2)).getD .null)
  let uses := inc.uses.flatMap fun u =>
    let c? := cold.uses.find? (·.position == u.position)
    json (.definition u.position) u.definition ((c?.map (·.definition)).getD .null) ++
      json (.highlight u.position) u.highlight ((c?.map (·.highlight)).getD .null)
  diagnosticChanges inc.diagnostics cold.diagnostics ++ inc.shownChanges cold ++
    json .symbols inc.symbols cold.symbols ++ json .folding inc.folding cold.folding ++ hovers ++
    proofStates ++ uses ++ (tokensChange? inc.tokens cold.tokens).toArray

/--
The differences between an observation of the re-elaborating server, {name}`inc`, and one of the
cold server, given the text that each server elaborated.
-/
public def Observation.differences (inc cold : Observation) (incText coldText : String) :
    Array Difference :=
  (inc.changes cold).map (Difference.of incText coldText (blockOutlines cold.diagnostics))

/--
The start of the last top-level block that starts before {name}`editPos`, or the start of the text
if there is none.
-/
public def commandStart (blocks : Array BlockOutline) (editPos : String.Pos.Raw) : String.Pos.Raw :=
  (blocks.filterMap (·.range?) |>.map (·.start) |>.filter (· < editPos)).max?.getD 0

/--
The top-level blocks of the outlines {name}`before` that the server must reuse after an edit whose
first change is at {name}`editPos`: those with a range that end before {name}`editPos`.

{name}`oneEdit` is true for an edit sequence of one LSP edit, after which the server elaborates the
new document right after the old one. Otherwise, the server may elaborate an intermediate state that
joins the block at {name}`commandStart` to the text after it, as an unclosed code block extends over
an inserted line break, so that block is left out.
-/
public def requiredReusedBlocks (before : Array BlockOutline) (editPos : String.Pos.Raw)
    (oneEdit : Bool) : Array BlockOutline :=
  -- The server reuses a block that ends before the edit even when the block's command changes,
  -- since the whitespace of the command after its block isn't part of the block's syntax.
  before.filter fun b => b.range?.isSome && b.stopPos < editPos &&
    (oneEdit || b.startPos < commandStart before editPos)

/--
Applies the reuse oracle after an edit sequence or one of its LSP edits, describing the violation if
there is one.

A violation is a block of {name}`requiredReusedBlocks` with the range of a block that a new trace
record reports: one that is in {name}`diags`, the diagnostics after the edit, and not in
{name}`prev`, those before it. {name}`before` are the top-level block outlines before the edit, and
{name}`text` is the text after it.
-/
public def reuseViolation? (text : String) (before : Array BlockOutline) (editPos : String.Pos.Raw)
    (oneEdit : Bool) (prev diags : Array TextDiagnostic) : Option String :=
  let required := requiredReusedBlocks before editPos oneEdit
  let early := blocksElaboratedAgain prev diags |>.filter fun b =>
    required.any fun r => r.startPos == b.startPos && r.stopPos == b.stopPos
  if early.isEmpty then none
  else
    let fileMap := FileMap.ofString text
    let lineCol (p : Lean.Position) := s!"{p.line}:{p.column}"
    let starts := early.map (lineCol <| fileMap.toPosition ·.startPos)
    some s!"top-level blocks at {starts.toList} were elaborated again, although the reuse oracle \
      requires them to be reused: they end before {lineCol (fileMap.toPosition editPos)}, the \
      first position that the edit changed."

/--
The step that an execution is at, for the verbose output and the liveness report. Edit sequences and
LSP edits are counted from 1.
-/
public inductive Step where
  /-- Starting the servers' processes, before either server is initialized. -/
  | starting
  /-- Initializing the server {name}`role`. -/
  | initializing (role : ServerRole)
  /-- Opening the base document in the re-elaborating server and waiting for its diagnostics. -/
  | opening
  /-- Sending LSP edit {name}`edit` of the {name}`count` LSP edits of an edit sequence. -/
  | sending (sequence edit count : Nat)
  /--
  Waiting for the diagnostics after LSP edit {name}`edit`, which isn't the sequence's last. The LSP
  edits of the reuse fault ({lit}`InjectedFault.reuse`) are sent at this step too.
  -/
  | waiting (sequence edit count : Nat)
  /--
  Waiting for the diagnostics after the last LSP edit of edit sequence {name}`sequence`. The reuse
  fault's LSP edits are sent at this step.
  -/
  | waitingAfterLast (sequence : Nat)
  /-- Observing the state after LSP edit {name}`edit` in the server {name}`role`. -/
  | observing (sequence edit : Nat) (role : ServerRole)
  /-- Applying the language server oracle after edit sequence {name}`sequence`. -/
  | checking (sequence : Nat)
  /-- Stopping the servers after the last of {name}`sequences` edit sequences. -/
  | stopping (sequences : Nat)
deriving Repr, Inhabited, ToJson, FromJson

/-- The edit sequence of a step, or 0 before the first edit sequence. -/
public def Step.sequence : Step → Nat
  | .starting | .initializing _ | .opening => 0
  | .sending i .. | .waiting i .. | .waitingAfterLast i | .observing i .. | .checking i
  | .stopping i => i

/-- Describes a step for the verbose output and for failure reports. -/
public def Step.description : Step → String
  | .starting => "starting the servers"
  | .initializing .reElaborating => "initializing the re-elaborating server"
  | .initializing .cold => "initializing the cold server"
  | .opening => "opening the base document"
  | .sending _ j n => s!"sending LSP edit {j} of {n}"
  | .waiting _ j n => s!"waiting after LSP edit {j} of {n}"
  | .waitingAfterLast _ => "waiting after the last LSP edit"
  | .observing _ k .reElaborating => s!"observing the re-elaborating server after LSP edit {k}"
  | .observing _ k .cold => s!"observing a cold elaboration after LSP edit {k}"
  | .checking _ => "checking the responses to LSP requests against the surface document"
  | .stopping _ => "stopping the servers"

/--
Whether two steps are of the same kind: they have the same constructor, and the same server where
the step names one. Edit sequences and LSP edits aren't compared.
-/
public def Step.sameKind : Step → Step → Bool
  | .starting, .starting | .opening, .opening | .sending .., .sending .. | .waiting .., .waiting ..
  | .waitingAfterLast _, .waitingAfterLast _ | .checking _, .checking _
  | .stopping _, .stopping _ => true
  | .initializing r, .initializing r' | .observing _ _ r, .observing _ _ r' => r == r'
  | _, _ => false

/-- What the fuzzer knows of a server whose file worker exited during an execution. -/
public structure ServerCrash where
  role : ServerRole
  /--
  Whether the server had shown that the file worker processed the document's header, by its
  {lit}`$/lean/fileProgress` notifications or by its response to a wait for diagnostics.
  -/
  headerProcessed : Bool
  /-- How the file worker exited, as the server reported it. -/
  exit : String
deriving Inhabited, ToJson, FromJson

/-- Says whether the file worker exited before or after the document's header was processed. -/
public def ServerCrash.when (c : ServerCrash) : String :=
  if c.headerProcessed then
    "the file worker exited after the server reported the document's header as processed"
  else "the file worker exited before the server reported the document's header as processed"

/-- A failure of an oracle, or of the server. -/
public inductive Failure where
  /--
  The observations of the re-elaborating server differ from those of a cold elaboration after LSP
  edit {name}`state` of the edit sequence, counted from 1. {name}`atEnd` is true when that LSP edit
  is the sequence's last. {name}`coldText?` is the text elaborated by the cold server if it differs.
  -/
  | semantic (sequence state : Nat) (atEnd : Bool) (text : String) (coldText? : Option String)
      (edits : Array Lsp.TextEdit) (differences : Array Difference)
  /--
  Blocks of {name}`requiredReusedBlocks` were elaborated again after edit sequence {name}`sequence`
  or after one of its LSP edits.

  {name}`detail` names the LSP edit when the reuse oracle found the violation by checking a single
  LSP edit. It gives the lines and columns of the blocks' starts and of the first position that the
  edit sequence or the LSP edit changed.
  -/
  | reuse (sequence : Nat) (detail : String)
  /-- The responses to LSP requests disagree with the surface document after the edit sequence. -/
  | languageServer (sequence : Nat) (report : String)
  /--
  The watchdog stopped the execution while the fuzzer waited for a server at {name}`step`.
  {name}`processing` are the server's last reported processing ranges, and {name}`messages` the
  first lines of its last 20 diagnostics.
  -/
  | liveness (sequence : Nat) (step : Step) (processing : Array Lsp.Range)
      (messages : Array String)
  /--
  A server's file worker exited during the execution, or an error ended the execution without the
  watchdog stopping it. A fuzz run also fails with a crash when its genre profile is unknown or its
  edit script can't be replayed.
  -/
  | crash (sequence : Nat) (detail : String) (server? : Option ServerCrash)
deriving Inhabited, ToJson, FromJson

/--
The edit sequence during or after which a failure happened. Zero stands for the time before the
first edit sequence, and {lit}`k` for the {lit}`k`th edit sequence.
-/
public def Failure.sequence : Failure → Nat
  | .semantic k .. | .reuse k _ | .languageServer k _ | .liveness k .. | .crash k .. => k

/-- The name of the oracle that failed, or the word {lit}`crash` for a {name}`Failure.crash`. -/
def Failure.kind : Failure → String
  | .semantic .. => "semantic"
  | .reuse .. => "reuse"
  | .languageServer .. => "language server"
  | .liveness .. => "liveness"
  | .crash .. => "crash"

def stateWords (atEnd : Bool) : String :=
  if atEnd then "at the end of an edit sequence" else "in an intermediate state"

/--
Describes a failure in a few words. A semantic failure's summary names the first LSP feature that
differs and says whether the state is at the end of an edit sequence.
-/
public def Failure.summary : Failure → String
  | .semantic (atEnd := atEnd) (differences := ds) .. =>
    let feature := (ds[0]?.map (·.feature.describe)).getD "nothing"
    s!"semantic failure in {feature}, {stateWords atEnd}"
  | .crash (server? := some c) .. => s!"crash failure: {c.when}"
  | f => s!"{f.kind} failure"

/-- The lines that describe a crashed server in a failure's report. -/
def ServerCrash.lines (c : ServerCrash) : List String :=
  [s!"{c.when}", s!"the {c.role.describe} server's file worker {c.exit}"]

/--
The name of the file to which the fuzzer saves the text of a semantic failure's state, starting with
{name}`filePrefix`. Other failures have none.
-/
public def Failure.stateFile? (f : Failure) (filePrefix : String := "") : Option String :=
  match f with
  | .semantic sequence state .. => some s!"{filePrefix}state-{sequence}-{state}.lean"
  | _ => none

/--
The name of the file to which the fuzzer saves the text elaborated by the cold server, starting with
{name}`filePrefix`. Only a semantic failure has one, and only when the cold server elaborated a
text other than the state's.
-/
public def Failure.coldStateFile? (f : Failure) (filePrefix : String := "") : Option String :=
  match f with
  | .semantic sequence state _ _ (some _) .. =>
    some s!"{filePrefix}state-{sequence}-{state}-cold.lean"
  | _ => none

/-- Describes a failure, with its details on the following lines. -/
public def Failure.describe (f : Failure) (filePrefix : String := "") : String :=
  let place :=
    if f.sequence == 0 then "before the first edit sequence" else s!"in edit sequence {f.sequence}"
  let head := s!"{f.kind} failure {place}"
  let indented (lines : List String) := "\n".intercalate (head :: lines.map ("  " ++ ·))
  match f with
  | .semantic sequence state _ text coldText? _ ds =>
    let render (d : Difference) :=
      match d.server, coldText?, f.coldStateFile? filePrefix with
      | .cold, some coldText, some coldFile => d.render coldText coldFile
      | _, _, _ => d.render text ((f.stateFile? filePrefix).getD "")
    "\n\n".intercalate <| s!"{f.summary}, after LSP edit {state} of edit sequence {sequence}" ::
      ds.toList.map render
  | .reuse _ d | .languageServer _ d => indented (d.splitOn "\n")
  | .crash _ d server? =>
    indented (d.splitOn "\n" ++ ((server?.map (·.lines)).getD []))
  | .liveness _ step processing messages =>
    let ranges :=
      if processing.isEmpty then "none" else ", ".intercalate (processing.toList.map showRange)
    indented ([s!"no response within the time limit while {step.description}",
      s!"last processing ranges: {ranges}", "last published diagnostics, at most 20:"] ++
      messages.toList.map ("  " ++ ·))
