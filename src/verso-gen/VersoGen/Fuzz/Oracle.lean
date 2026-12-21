/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Server.Reuse
public import VersoGen.Fuzz.Report
import Verso.SyntaxUtils
import Verso.Doc.PartialDirectiveView
import Verso.Doc.Elab.LeanCodeRecord
import Verso.Doc.Elab.ExtractionRecord

set_option doc.verso true

/-!
The fuzzer's oracles, which decide whether a fuzz run has failed. The semantic oracle compares the
re-elaborating server's observations with those of a cold elaboration of the same text. The reuse
oracle reads the trace records ({name}`Verso.Doc.Concrete.BlockElabOutline`) of the trace class
`Elab.Verso.blocks`, and fails when a block of {lit}`requiredReusedBlocks` was elaborated again or a
child of {lit}`requiredReusedChildren` wasn't reused. It also reads the trace records of
`Elab.Verso.leanCode`, and fails when Lean didn't reuse a command or tactic of a {lit}`lean` block
that {lit}`leanCodeViolations` requires. The language server oracle compares the
responses to LSP requests with the surface document. The liveness oracle fails when the watchdog of
an execution stops it.
-/

namespace VersoGen.Fuzz

open Lean Lean.Lsp

open VersoGen.Server Verso.Doc.Concrete.ReuseMeasure

open Verso.Doc.Concrete (BlockOutline BlockElabOutline OpeningLineOutline)
open VersoGen.Genre (GenreProfile)

open Verso.Doc (PartialDirectiveView)

open Verso.Doc.Elab (LeanCodeRecord CommandRecord TacticRecord leanCodeRecord? ExtractionRecord
  extractionRecord?)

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
  /-- The text of the document that the server elaborated. -/
  text : String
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

/-- The trace records of `Elab.Verso.leanCode` among the diagnostics {name}`diags`. -/
def leanCodeRecords (diags : Array TextDiagnostic) : Array LeanCodeRecord :=
  diags.filterMap (leanCodeRecord? ·.text)

/-- The byte positions where the code of the trace record {name}`r` starts and ends. -/
def codeRange? (r : LeanCodeRecord) : Option (Nat × Nat) := do
  return ((← r.commands[0]?).start, (← r.commands.back?).stop)

/--
Whether {name}`msg` has the form of a message of Lean's parser: {lit}`expected …` or
{lit}`unexpected …; expected …`.
-/
def isParseErrorMessage (msg : String) : Bool :=
  msg.startsWith "expected " || msg.startsWith "unexpected " && msg.contains "; expected "

/--
Whether a diagnostic is an error with the message of a parse error that starts in the code of a
{lit}`lean` block of the observation {name}`o`. The code blocks are those of the trace records among
the observation's diagnostics.
-/
def Observation.isLeanParseError (o : Observation) : TextDiagnostic → Bool :=
  let fileMap := FileMap.ofString o.text
  let code := (leanCodeRecords o.diagnostics).filterMap codeRange?
  fun d =>
    let pos := (fileMap.lspPosToUtf8Pos d.pos).byteIdx
    d.severity == "error" && isParseErrorMessage d.text &&
      code.any fun (start, stop) => start ≤ pos && pos ≤ stop

/--
The diagnostics {name}`ds` of an observation {name}`o` as the semantic oracle compares them between
the servers. A parse error of Lean code ({name}`Observation.isLeanParseError`) keeps its start and
severity, and its message and end are replaced by fixed ones.
-/
def Observation.comparedBetweenServers (o : Observation) (ds : Array TextDiagnostic) :
    Array TextDiagnostic :=
  let isLeanParseError := o.isLeanParseError
  ds.map fun d =>
    if isLeanParseError d then { d with text := "(a parse error of Lean code)", endPos := d.pos }
    else d

/--
The changes in the diagnostics that an editor shows: in each server, between the shown diagnostics
and the interactive ones, and then between the two servers' shown diagnostics.
-/
def Observation.shownChanges (inc cold : Observation) : Array Change :=
  let incShown := inc.comparedBetweenServers inc.shown
  let coldShown := cold.comparedBetweenServers cold.shown
  publishedChanges .reElaborating inc.shown inc.rendered ++
    publishedChanges .cold cold.shown cold.rendered ++
    (coldShown.foldl Array.erase incShown).map (.shown .reElaborating .otherServer) ++
    (incShown.foldl Array.erase coldShown).map (.shown .cold .otherServer)

/--
The changes between an observation of the re-elaborating server, {name}`inc`, and one of the cold
server, in the order diagnostics, published diagnostics, document symbols, folding ranges, hovers,
proof states, go to definition and highlights at each use, semantic tokens. Diagnostics are
compared as multisets, as {name}`Observation.comparedBetweenServers` gives them.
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
  diagnosticChanges (inc.comparedBetweenServers inc.diagnostics)
      (cold.comparedBetweenServers cold.diagnostics) ++ inc.shownChanges cold ++
    json .symbols inc.symbols cold.symbols ++ json .folding inc.folding cold.folding ++ hovers ++
    proofStates ++ uses ++ (tokensChange? inc.tokens cold.tokens).toArray

/--
The differences between an observation of the re-elaborating server, {name}`inc`, and one of the
cold server.
-/
public def Observation.differences (inc cold : Observation) : Array Difference :=
  (inc.changes cold).map (Difference.of inc.text cold.text (blockOutlines cold.diagnostics))

/--
Whether a response is an error that the protocol allows for a request that arrives while the server
elaborates: the content was modified, or the request was cancelled.
-/
def isAllowedEarlyError (response : Json) : Bool :=
  match response.getObjValD "error" |>.getObjValD "code" with
  | .num n => n == -32801 || n == -32800
  | _ => false

/-- The data of a response to {lit}`textDocument/semanticTokens/full`, if it has data. -/
def tokenData? (response : Json) : Option (Array Json) :=
  match response.getObjValD "data" with
  | .arr xs => some xs
  | _ => none

/--
Whether an early response to {lit}`textDocument/semanticTokens/full` agrees with the settled one:
its data is a prefix of the settled data. The server answers with the tokens of the commands that
are already elaborated, and the tokens' encoding gives each token's position relative to the one
before.
-/
def tokensAgree (early settled : Json) : Bool :=
  match tokenData? early, tokenData? settled with
  | some e, some s => e.size ≤ s.size && s.extract 0 e.size == e
  | _, _ => early == settled

/-- Whether a response is empty: {lit}`null` or an empty array. -/
def isEmptyResponse : Json → Bool
  | .null => true
  | .arr xs => xs.isEmpty
  | _ => false

/--
Whether an early response to {lit}`textDocument/documentHighlight` at a link or footnote agrees with
the settled one: each of its highlights is among the settled response's. Verso answers from the
top-level blocks that are elaborated so far.
-/
def highlightsAgree (early settled : Json) : Bool :=
  isEmptyResponse early || match early, settled with
    | .arr e, .arr s => e.all s.contains
    | _, _ => early == settled

/--
Whether an early response to {lit}`textDocument/definition` at a link or footnote agrees with the
settled one: it is empty or equal to the settled response.
-/
def definitionsAgree (early settled : Json) : Bool :=
  early == settled || isEmptyResponse early

/--
The disagreements between the responses to requests sent right after an edit sequence,
{name}`early`, and those to the same requests once the state is processed, {name}`settled`. Each is
the request's method, its position if it has one, and the two responses.

An early response agrees when it is an error that {name}`isAllowedEarlyError` allows or equals the
settled response. Semantic tokens agree as {name}`tokensAgree` says. At links and footnotes, Verso
answers from the part of the document that is elaborated so far, so highlights agree as
{name}`highlightsAgree` says and go to definition as {name}`definitionsAgree` says.
-/
public def Observation.earlyDisagreements (early settled : Observation) :
    Array (String × Option Lsp.Position × Json × Json) :=
  let check (method : String) (pos? : Option Lsp.Position) (agree : Json → Json → Bool)
      (e s : Json) : Array (String × Option Lsp.Position × Json × Json) :=
    if isAllowedEarlyError e || agree e s then #[] else #[(method, pos?, e, s)]
  let eq (e s : Json) : Bool := e == s
  check "textDocument/documentSymbol" none eq early.symbols settled.symbols ++
  check "textDocument/foldingRange" none eq early.folding settled.folding ++
  (early.hovers.zip settled.hovers).flatMap (fun ((p, e), (_, s)) =>
    check "textDocument/hover" (some p) eq e s) ++
  (early.uses.zip settled.uses).flatMap (fun (e, s) =>
    check "textDocument/definition" (some e.position) definitionsAgree e.definition
      s.definition ++
    check "textDocument/documentHighlight" (some e.position) highlightsAgree e.highlight
      s.highlight) ++
  (early.proofStates.zip settled.proofStates).flatMap (fun ((p, e), (_, s)) =>
    check "$/lean/plainGoal" (some p) eq e s) ++
  check "textDocument/semanticTokens/full" none tokensAgree early.tokens settled.tokens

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
Whether a directive with the opening line {name}`line` elaborates its children, according to the
genre profile {name}`profile`.
-/
def directiveRunsChildren (profile : GenreProfile) (line : OpeningLineOutline) : Bool :=
  match line.name? with
  | none => true
  | some name => profile.directives.any fun d =>
    d.name.toName == name && d.acceptsArgs line.completeArgs

/--
Whether the language server reuses the children of the block outline {name}`b` in a document of the
genre profile {name}`profile`.

The result assumes that lists, description lists and block quotes are elaborated by Verso's
built-in expanders.
-/
def runsChildren (profile : GenreProfile) (b : BlockOutline) : Bool :=
  b.kind == ``Lean.Doc.Parser.Block.ul || b.kind == ``Lean.Doc.Parser.Block.ol ||
    b.kind == ``Lean.Doc.Parser.Block.dl || b.kind == ``Lean.Doc.Parser.Block.blockquote ||
    b.openingLine?.any (directiveRunsChildren profile) ||
    b.kind == ``Lean.Doc.Parser.ListItem.item || b.kind == ``Lean.Doc.Parser.DescItem.item

/-- Whether a block outline has a range that contains {name}`pos`, after the outline's start. -/
def containsPos (pos : String.Pos.Raw) (b : BlockOutline) : Bool :=
  b.range?.isSome && b.startPos < pos && pos ≤ b.stopPos

/--
The end of the part of {name}`old` that differs from {name}`new`: the position in {name}`old` after
which both texts agree, and that isn't before their first difference.
-/
public def changeEnd (old new : String) : String.Pos.Raw := Id.run do
  let start := (old.firstDiffPos new).byteIdx
  let (o, n) := (old.toUTF8, new.toUTF8)
  let room := min o.size n.size - min start (min o.size n.size)
  let mut common := 0
  while common < room && o[o.size - 1 - common]! == n[n.size - 1 - common]! do
    common := common + 1
  return ⟨o.size - common⟩

/--
The children among the outlines {name}`before` that the server must reuse after an edit whose first
change is at {name}`editPos` in a document of the genre profile {name}`profile`, given the outlines
{name}`after` of the top-level blocks that were elaborated after the edit.

The result is the prefix of each node on a path inward from the top-level block that contains
{name}`editPos`. The prefix is the longest prefix of the node's children in {name}`order` that have
equal outlines in {name}`before` and {name}`after`, aren't {name}`excluded`, and end before
{name}`editPos` or start after {name}`changeEnd?`, the end of the change in the old text. The path
follows the nodes that contain {name}`editPos` as long as each satisfies {name}`runsChildren` and
{name}`onPath` and comes right after its parent's prefix in {name}`order`. It ends before a
directive in which {name}`editPos` comes before the first child, since a directive with an edited
opening line elaborates its children again. The path starts at the
top-level block of {name}`after` that contains {name}`editPos`, since a block with a child appended
at its end contains {name}`editPos` only after the edit, and it continues through the nodes that
contained {name}`editPos` before the edit too. When no block of {name}`after` contains
{name}`editPos`, the path's nodes are those of {name}`before`.

{name}`order` gives a node's children in the order of elaboration, as far as the server can reuse
them along it. By default it is source order.
-/
public def requiredReusedChildren (profile : GenreProfile) (before after : Array BlockOutline)
    (editPos : String.Pos.Raw)
    (excluded : BlockOutline → Bool := fun _ => false) (onPath : BlockOutline → Bool := fun _ => true)
    (order : BlockOutline → Array BlockOutline := (·.children))
    (changeEnd? : Option String.Pos.Raw := none) : Array BlockOutline :=
  (reusedAlongPath profile before after editPos excluded onPath order changeEnd?).1
where
  /--
  The children of {lit}`requiredReusedChildren`, and the child of the path's innermost node that
  comes right after its prefix in {name}`order`. That child is {name}`none` when the path is empty
  or when a node of the path doesn't come right after its parent's prefix.
  -/
  reusedAlongPath (profile : GenreProfile) (before after : Array BlockOutline)
      (editPos : String.Pos.Raw) (excluded onPath : BlockOutline → Bool)
      (order : BlockOutline → Array BlockOutline) (changeEnd? : Option String.Pos.Raw) :
      Array BlockOutline × Option BlockOutline := Id.run do
    let beforeNodes := before.flatMap (·.flatten)
    let afterNodes := after.flatMap (·.flatten)
    let outsideChange (k : BlockOutline) :=
      k.stopPos < editPos || changeEnd?.any (· < k.startPos)
    let required (k : BlockOutline) :=
      k.range?.isSome && outsideChange k && beforeNodes.contains k && afterNodes.contains k &&
        !excluded k
    let openingLineEdited (b : BlockOutline) :=
      b.openingLine?.isSome && b.children[0]?.all (editPos < ·.startPos)
    -- The nodes that contain the edit position, outermost first, as long as they run children.
    let pathIn (nodes : Array BlockOutline) := nodes.filter (containsPos editPos)
      |>.takeWhile fun b => runsChildren profile b && onPath b && !openingLineEdited b
    let containedBefore (b : BlockOutline) := beforeNodes.any fun o =>
      o.startPos == b.startPos && o.kind == b.kind && containsPos editPos o
    let inAfter := pathIn afterNodes
    let path := if inAfter.isEmpty then pathIn beforeNodes
      else inAfter.extract 0 1 ++ (inAfter.extract 1).takeWhile containedBefore
    let mut result := #[]
    for p in path, next? in path.map some |>.extract 1 |>.push none do
      let reused := (order p).takeWhile required
      result := result ++ reused
      -- The next node of the path is a child of this one, and it follows the reused children only
      -- when every child before it is reused.
      let some next := next? | return (result, (order p)[reused.size]?)
      unless (order p)[reused.size]?.any (·.startPos == next.startPos) do return (result, none)
    return (result, none)

/--
The trace record ({name}`BlockElabOutline`) among {name}`diags` of the top-level block that
contains {name}`editPos`, or {name}`none` when there is no such record.
-/
def blockRecordAt? (diags : Array TextDiagnostic) (editPos : String.Pos.Raw) :
    Option BlockElabOutline :=
  diags.findSome? fun d => do
    let record ← blockElabOutline? d.text
    if !record.nested && record.blocks.any (containsPos editPos) then some record else none

/--
The nodes that end at a parse error in the top-level block of the trace record {name}`record`:
the nodes that end where the last piece of the block's recovered syntax ends.

The result is empty when error recovery didn't give the block as a null node.
-/
def nodesAtParseError (record : BlockElabOutline) : Array BlockOutline :=
  if !record.recovered then #[]
  else match record.blocks.back? with
    | some last => last.flatten.filter (·.stopPos == last.stopPos)
    | none => #[]

/--
The trace record among {name}`diags` of the top-level block edited at {name}`editPos`, when
{name}`prev` doesn't contain it.

The record is that of a block that starts where the edited block's record in {name}`prev` starts,
or else that of a block that contains {name}`editPos`.
-/
def newBlockRecord? (prev diags : Array TextDiagnostic) (editPos : String.Pos.Raw) :
    Option BlockElabOutline :=
  let newRecords := diags.filter fun d => isBlocksTrace d && !prev.contains d
  -- Recovered syntax ends at the parse error, which can be before the edit, so the edited block's
  -- new record is found by where the block starts.
  let byStart? := ((blockRecordAt? prev editPos).bind (·.blocks[0]?)).bind fun first =>
    newRecords.findSome? fun d => do
      let record ← blockElabOutline? d.text
      if !record.nested && record.blocks[0]?.any (·.startPos == first.startPos) then some record
      else none
  byStart? <|> blockRecordAt? newRecords editPos

/--
The nodes of the block edited at {name}`editPos` that end at a parse error, before the edit
({name}`prev`) or after it ({name}`diags`), as given by {name}`nodesAtParseError`.
-/
def childrenAtParseError (prev diags : Array TextDiagnostic) (editPos : String.Pos.Raw) :
    Array BlockOutline :=
  ((blockRecordAt? prev editPos).map nodesAtParseError).getD #[] ++
    ((newBlockRecord? prev diags editPos).map nodesAtParseError).getD #[]

/-! # Directives With Extraction -/

/-- The trace records of `Elab.Verso.extraction` among the diagnostics {name}`diags`. -/
def extractionRecords (diags : Array TextDiagnostic) : Array ExtractionRecord :=
  diags.filterMap (extractionRecord? ·.text)

/--
The records among {name}`records` of the pieces of extracted syntax and the steps of the directive
{name}`p`, by place: the steps that start where {name}`p` starts and the pieces inside {name}`p`.
-/
def itemsOf (records : Array ExtractionRecord) (p : BlockOutline) : Array ExtractionRecord :=
  records.filter (fun r => match r.step? with
    | some _ => r.start == p.startPos.byteIdx
    | none => p.startPos.byteIdx ≤ r.start && r.start < p.stopPos.byteIdx)
  |>.qsort (·.place < ·.place)

/-- Whether the directive {name}`p` has steps of a directive with extraction among {name}`prev`. -/
def extracts (prev : Array TextDiagnostic) (p : BlockOutline) : Bool :=
  (itemsOf (extractionRecords prev) p).any (·.step?.isSome)

/--
Whether every piece and step of the directive {name}`p` that {name}`prev` records was reused in each
of the states {name}`later`: each state reports the same record, with its time, again.
-/
def itemsReusedIn (prev : Array TextDiagnostic) (later : Array (Array TextDiagnostic))
    (p : BlockOutline) : Bool :=
  let items := itemsOf (extractionRecords prev) p
  later.all fun state =>
    let now := itemsOf (extractionRecords state) p
    now.size == items.size && items.all now.contains

/--
Whether the trace record of the top-level block that starts where {name}`p` starts, among
{name}`diags`, shows a block without {name}`Lean.Syntax.missing` that error recovery didn't give as
a null node.
-/
def completeIn (diags : Array TextDiagnostic) (p : BlockOutline) : Bool :=
  diags.any fun d => match blockElabOutline? d.text with
    | some r => !r.nested && r.blocks[0]?.any (·.startPos == p.startPos) && !r.recovered &&
        !r.hasMissing
    | none => false

/--
The pieces and steps of the directive {name}`p` that the server must reuse after an edit whose first
change is at {name}`editPos`, as {name}`prev` records them before the edit.

They are those along the order of elaboration up to the first piece or step that overlaps the change
or that has another place or range in one of the states {name}`later`. A piece or step is outside
the change when its record ends before {name}`editPos` or starts after {name}`changeEnd?`, the end
of the change in the old text. The directive's top-level block must be complete before the edit and
in each of the states {name}`later`.
-/
def requiredItems (p : BlockOutline) (editPos : String.Pos.Raw) (prev : Array TextDiagnostic)
    (later : Array (Array TextDiagnostic)) (changeEnd? : Option String.Pos.Raw := none) :
    Array ExtractionRecord :=
  if !(completeIn prev p && later.all (completeIn · p)) then #[] else
  let key (r : ExtractionRecord) := { r with elaborated := "" }
  let laterKeys := later.map fun state => (itemsOf (extractionRecords state) p).map key
  let outsideChange (r : ExtractionRecord) :=
    r.stop < editPos.byteIdx || changeEnd?.any (·.byteIdx < r.start)
  (itemsOf (extractionRecords prev) p).zipIdx.toList.takeWhile (fun (r, i) =>
    r.place == i && outsideChange r && laterKeys.all fun keys => keys[i]? == some (key r))
    |>.map (·.1) |>.toArray

/--
Whether the reuse oracle may require the children of the body of the directive {name}`p`, as far as
its pieces and steps go. Each piece and step that {name}`prev` records is among {name}`required`, or
each was reused in every state of {name}`later`. A directive without steps among {name}`prev`
doesn't restrict its children.
-/
def bodyRequired (prev : Array TextDiagnostic) (later : Array (Array TextDiagnostic))
    (required : Array ExtractionRecord) (p : BlockOutline) : Bool :=
  !extracts prev p || itemsReusedIn prev later p ||
    required.size == (itemsOf (extractionRecords prev) p).size

/-! # Edit Sequences That the Fuzzer Doesn't Wait Between -/

/--
The top-level blocks of the text {name}`text` from {name}`start` on, as the block command parser of
a `#doc` document gives them. A block that error recovery gives is a null node.
-/
public def parseTopLevelBlocks (text : String) (start : String.Pos.Raw) : IO (Array Syntax) := do
  let env ← mkEmptyEnvironment
  let ictx := Parser.mkInputContext text "<input>"
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let mut pos := start
  let mut blocks := #[]
  while pos < text.rawEndPos do
    let s := Verso.Parser.blockCommandRecovery.run ictx pmctx (Parser.getTokenTable env)
      ((Parser.mkParserState text).setPos pos)
    if s.hasError || s.pos ≤ pos || s.stxStack.size == 0 then break
    blocks := blocks.push s.stxStack.back
    pos := s.pos
  return blocks

/-- The start of a block syntax node's text, as {name}`BlockOutline.blockTextRange?` gives it. -/
def syntaxStart? (stx : Syntax) : Option String.Pos.Raw :=
  (BlockOutline.blockTextRange? stx).map (·.start)

/-- The block syntax nodes in some syntax, itself included, outermost first. -/
def blockNodes : Syntax → Array Syntax
  | stx@(.node _ kind args) =>
    let inner := args.flatMap blockNodes
    if BlockOutline.isBlockKind kind then #[stx] ++ inner else inner
  | _ => #[]

/-- The syntax of a block syntax node without the block syntax nodes in it. -/
def withoutChildren : Syntax → Syntax
  | .node info kind args =>
    .node info kind <| args.filterMap fun a =>
      if BlockOutline.isBlockKind a.getKind then none else some (withoutChildren a)
  | stx => stx

/--
The syntax of a block syntax node that the language server compares before it reuses the node's
children: the syntax without its children and, for a directive, without the position of the closing
delimiter, which follows the children.
-/
def outsideChildren (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Doc.Parser.Block.directive then
    -- The closing delimiter is the fifth argument of a directive's node.
    (withoutChildren stx).modifyArg 4 (·.rewriteBottomUp (·.setInfo .none))
  else withoutChildren stx

/--
The node among {name}`candidates` that starts where {name}`b` starts, has its kind and has the same
syntax outside its children, as {name}`outsideChildren` gives it, if there is one.
-/
def keptIn (b : Syntax) (candidates : Array Syntax) : Option Syntax :=
  candidates.find? fun n => n.getKind == b.getKind && syntaxStart? n == syntaxStart? b &&
    (outsideChildren n).eqWithInfo (outsideChildren b)

/-- The block syntax nodes inside {name}`stx`, outermost first, without {name}`stx` itself. -/
def nodesInside (stx : Syntax) : Array Syntax :=
  (blockNodes stx).extract 1

/--
The nodes that keep the blocks of {name}`path` in a state given by its top-level blocks
{name}`blocks`, outermost first, as long as {name}`keptIn` finds them.

The first node is a top-level block, and each other node is inside the node before it.
-/
def keptNodes (path : Array Syntax) (blocks : Array Syntax) : Array Syntax := Id.run do
  let mut nodes := #[]
  let mut candidates := blocks
  for b in path do
    let some n := keptIn b candidates | break
    nodes := nodes.push n
    candidates := nodesInside n
  return nodes

/--
For each of the states {name}`states`, the nodes that keep the block syntax nodes that contain
{name}`editPos` in the first state, outermost first.

The path ends at the first block for which {name}`keptNodes` doesn't find a node in some state. Each
state is given by its top-level blocks. The arrays have the same size.
-/
def keptPath (states : Array (Array Syntax)) (editPos : String.Pos.Raw) : Array (Array Syntax) :=
  let contains (stx : Syntax) :=
    (BlockOutline.blockTextRange? stx).any fun r => r.start < editPos && editPos ≤ r.stop
  match states[0]? with
  | none => #[]
  | some first =>
    let path := ((first.find? fun b => BlockOutline.isBlockKind b.getKind && contains b).map
      fun top => (blockNodes top).filter contains).getD #[]
    let nodes := states.map (keptNodes path)
    let size := nodes.foldl (init := path.size) fun n ns => min n ns.size
    nodes.map (·.extract 0 size)

/--
The entries {name}`entries` by the kind of the syntax node that {name}`node` gives for each and by
the position where {name}`syntaxStart?` says that the node starts. For each kind and position, the
first entry counts.
-/
def byKindAndStart (entries : Array α) (node : α → Syntax) :
    Std.HashMap (SyntaxNodeKind × String.Pos.Raw) α :=
  entries.foldl (init := {}) fun m e =>
    match syntaxStart? (node e) with
    | some start => m.insertIfNew ((node e).getKind, start) e
    | none => m

/--
The children of the directive syntax node {name}`d`, each with its place in the order of
elaboration by the priorities that {name}`priority` gives them, or {name}`none` when
{name}`priority` throws on one of them.
-/
def placesIn (priority : Syntax → Option Nat) (d : Syntax) : Option (Array (Syntax × Nat)) := do
  let view ← PartialDirectiveView.of ⟨d⟩
  let prioritized ← view.content.zipIdx.mapM fun (c, i) => return (← priority c, i, c.raw)
  -- By descending priority, and in source order among equal priorities.
  let sorted := prioritized.qsort fun (p, i, _) (p', i', _) => p > p' || (p == p' && i < i')
  return sorted.zipIdx.map fun ((_, _, c), place) => (c, place)

/--
The priority function of the directive syntax node {name}`d`: that of the directive of its name in
the genre profile {name}`profile`, or priority 0 for every child when the profile doesn't have the
directive.
-/
def directivePriority (profile : GenreProfile) (d : Syntax) : Syntax → Option Nat :=
  let spec? : Option Genre.DirectiveSpec := do
    let .named name _ := (← PartialDirectiveView.of ⟨d⟩).openingLine | none
    profile.directives.find? (·.name.toName == name.getId)
  (spec?.map (·.priority)).getD fun _ => some 0

/--
The children of {name}`p` in the order of elaboration of the first of the states {name}`states`, up
to the first child whose place differs in a later state. Each state is given by its top-level
blocks.

The children of a directive are elaborated by the priorities of the function that
{name}`priorityOf` gives for the directive's syntax, and the children of other blocks in source
order. No child is in the result when the priority function throws on a child in one of the states.
-/
def orderAcross (priorityOf : Syntax → Syntax → Option Nat) (states : Array (Array Syntax))
    (p : BlockOutline) : Array BlockOutline :=
  if p.kind != ``Lean.Doc.Parser.Block.directive then p.children else
  let isAt (k : BlockOutline) (n : Syntax) :=
    n.getKind == k.kind && syntaxStart? n == some k.startPos
  let nodes := states.map fun blocks => (blocks.flatMap blockNodes).find? (isAt p)
  let placesInState (n? : Option Syntax) := n?.bind fun n => placesIn (priorityOf n) n
  let placeOf? (places : Std.HashMap (SyntaxNodeKind × String.Pos.Raw) (Syntax × Nat))
      (k : BlockOutline) :=
    places[(k.kind, k.startPos)]?.map (·.2)
  match nodes.mapM placesInState with
  | some inStates =>
    let all := inStates.map (byKindAndStart · (·.1))
    let ordered := match all[0]? with
      | some first => p.children.filterMap (fun k => (placeOf? first k).map (·, k))
          |>.qsort (·.1 < ·.1)
      | none => #[]
    ordered.zipIdx.takeWhile (fun ((place, k), i) =>
      place == i && all.all fun places => placeOf? places k == some i) |>.map (·.1.2)
  | none => #[]

/-- A piece of extracted syntax, without trailing whitespace, or a step, by its number. -/
inductive ExtractedItem where
  | piece (stx : Syntax)
  | step (i : Nat)

/-- Whether two pieces have equal syntax with equal positions, or two steps have equal numbers. -/
def ExtractedItem.same : ExtractedItem → ExtractedItem → Bool
  | .piece a, .piece b => a.eqWithInfo b
  | .step i, .step j => i == j
  | _, _ => false

/-- Whether {name}`r` is the trace record of {name}`item`, by its kind and range. -/
def ExtractedItem.recordedBy (item : ExtractedItem) (r : ExtractionRecord) : Bool :=
  match item with
  | .piece stx => r.step?.isNone && r.kind == stx.getKind &&
      stx.getPos?.any (·.byteIdx == r.start) && stx.getTailPos?.any (·.byteIdx == r.stop)
  | .step i => r.step? == some i

/--
The pieces of extracted syntax and the steps of the directive syntax node {name}`d` in the order of
elaboration, as {name}`spec` selects and orders them, or {name}`none` when {name}`d` isn't a
directive.

The pieces are the blocks and inlines of the contents at any depth, without
{name}`Lean.Syntax.missing`, that {name}`spec` gives a priority. The order is by descending priority.
Among equal priorities, the pieces come first in source order, and then the steps in their order.
-/
def itemsIn (spec : Genre.ExtractionSpec) (d : Syntax) : Option (Array ExtractedItem) := do
  let view ← PartialDirectiveView.of ⟨d⟩
  let pieces := view.content.flatMap (piecesIn spec ·.raw)
  let keyed := pieces.zipIdx.map (fun ((priority, stx), i) => ((priority, 0, i), .piece stx)) ++
    spec.steps.zipIdx.map fun (priority, i) => ((priority, 1, i), ExtractedItem.step i)
  let sorted := keyed.qsort fun ((p, k, i), _) ((p', k', i'), _) =>
    p > p' || (p == p' && (k < k' || (k == k' && i < i')))
  return sorted.map (·.2)
where
  /--
  The pieces in {name}`stx` with their priorities, in source order, each before the pieces inside
  it.
  -/
  piecesIn (spec : Genre.ExtractionSpec) (stx : Syntax) : Array (Nat × Syntax) :=
    match stx with
    | .node _ _ args =>
      let own := match spec.select stx.unsetTrailing with
        | some priority => if stx.hasMissing then #[] else #[(priority, stx.unsetTrailing)]
        | none => #[]
      own ++ args.flatMap (piecesIn spec)
    | _ => #[]

/--
The pieces and steps of {name}`requiredItems` for the top-level directive {name}`p` after an edit
sequence that the fuzzer didn't wait between, given the top-level blocks {name}`states` of the
sequence's states, from the state before it to the state after it.

They are those along the order of elaboration up to the first piece or step that has another place
or other syntax in one of the states, as {name}`itemsIn` gives them for the directive's extraction in
{name}`profile`. The directive is on the path of {name}`keptPath` in every state, and it doesn't
contain {name}`Lean.Syntax.missing` in any of them.
-/
def requiredItemsAcross (profile : GenreProfile) (p : BlockOutline) (editPos : String.Pos.Raw)
    (prev diags : Array TextDiagnostic) (states : Array (Array Syntax))
    (changeEnd? : Option String.Pos.Raw) : Array ExtractionRecord := Id.run do
  let spec? : Option Genre.ExtractionSpec := do
    let name ← (← p.openingLine?).name?
    (← profile.directives.find? (·.name.toName == name)).extraction?
  let some spec := spec? | return #[]
  let some tops := (keptPath states editPos).mapM (·[0]?) | return #[]
  unless tops[0]?.any fun top => top.getKind == p.kind && syntaxStart? top == some p.startPos do
    return #[]
  if tops.any (·.hasMissing) then return #[]
  let some inStates := tops.mapM (itemsIn spec) | return #[]
  let some first := inStates[0]? | return #[]
  return requiredItems p editPos prev #[diags] changeEnd? |>.zipIdx.toList.takeWhile (fun (r, i) =>
    first[i]?.any fun item => item.recordedBy r && inStates.all (·[i]?.any item.same))
    |>.map (·.1) |>.toArray

/--
The children that the reuse oracle requires to be reused after an edit sequence of several LSP edits
when the fuzzer didn't wait for the diagnostics between them. {name}`states` are the top-level
blocks of each state of the sequence, from the state before it to the state after it.

They are the children of {name}`requiredReusedChildren` on the path of {name}`keptPath`, along the
order of elaboration of {name}`orderAcross`, that have a trace record among {name}`prev`, the
diagnostics before the sequence. They include the children after {name}`changeEnd?`, the end of the
change in the old text. Each of them also has the same syntax in every state, inside the
node of its parent. A block whose syntax outside its children differs in some state may lose its
children's snapshots in that state, so it ends the path. A state in which error recovery gives the
top-level block as a null node ends the path too. So does a state that changes where the top-level
block starts. A child whose syntax differs in some state is elaborated again in that state, as when
it takes in the text after it.
-/
def requiredAcrossStates (profile : GenreProfile) (before : Array BlockOutline)
    (prev diags : Array TextDiagnostic)
    (editPos : String.Pos.Raw) (states : Array (Array Syntax))
    (changeEnd? : Option String.Pos.Raw := none) : Array BlockOutline :=
  let kept := keptPath states editPos
  let path := kept[0]?.getD #[]
  let recorded := prev.filter isBlocksTrace |>.flatMap (parseBlockChildTrace ·.text)
  -- A child is matched in each state inside the node of its parent, the innermost block of the path
  -- whose text contains the child's start.
  let pathRanges := path.map BlockOutline.blockTextRange?
  let inside := kept.map (·.map fun p => byKindAndStart (nodesInside p) id)
  let unchanged (r : BlockOutline) :=
    let parent? := pathRanges.zipIdx.filter (fun (t?, _) => t?.any fun t =>
      t.start ≤ r.startPos && r.startPos < t.stop) |>.back? |>.map (·.2)
    let child? (nodes : Array (Std.HashMap (SyntaxNodeKind × String.Pos.Raw) Syntax)) :=
      parent?.bind (nodes[·]?) |>.bind (·[(r.kind, r.startPos)]?)
    match inside[0]?.bind child? with
    | some first => inside.all fun nodes =>
      (child? nodes).any (·.unsetTrailing.eqWithInfo first.unsetTrailing)
    | none => false
  (reusedAcrossStates profile before prev diags editPos states changeEnd?).1.filter fun r =>
    recorded.any (sameChild r) && unchanged r
where
  /--
  The children of {name}`requiredReusedChildren` on the path of {name}`keptPath`, along the order of
  elaboration of {name}`orderAcross`, and the child of the path's innermost node that comes right
  after them, as {name}`requiredReusedChildren.reusedAlongPath` gives them.
  -/
  reusedAcrossStates (profile : GenreProfile) (before : Array BlockOutline)
      (prev diags : Array TextDiagnostic) (editPos : String.Pos.Raw)
      (states : Array (Array Syntax)) (changeEnd? : Option String.Pos.Raw) :
      Array BlockOutline × Option BlockOutline :=
    let path := (keptPath states editPos)[0]?.getD #[]
    let onPath (b : BlockOutline) :=
      path.any fun n => n.getKind == b.kind && syntaxStart? n == some b.startPos
    -- A directive with extraction reuses the children of its body only when it reuses every piece
    -- and step.
    let order (p : BlockOutline) :=
      if bodyRequired prev #[diags]
          (requiredItemsAcross profile p editPos prev diags states changeEnd?) p then
        orderAcross (directivePriority profile) states p
      else #[]
    requiredReusedChildren.reusedAlongPath profile before (blocksElaboratedAgain prev diags)
      editPos (fun _ => false) onPath order changeEnd?

/--
The blocks of {name}`requiredReusedBlocks` that were elaborated again, as new trace records show.

{name}`before` are the top-level block outlines before the edit, and {name}`prev` and {name}`diags`
are its diagnostics before and after.
-/
def blockViolations (before : Array BlockOutline) (editPos : String.Pos.Raw) (oneEdit : Bool)
    (prev diags : Array TextDiagnostic) : Array BlockOutline :=
  let required := requiredReusedBlocks before editPos oneEdit
  blocksElaboratedAgain prev diags |>.filter fun b =>
    required.any fun r => r.startPos == b.startPos && r.stopPos == b.stopPos

/--
The outlines of all block syntax nodes in the trace records of each of the diagnostics
{name}`intermediate`.
-/
def intermediateNodes (intermediate : Array (Array TextDiagnostic)) : Array (Array BlockOutline) :=
  intermediate.map fun state => (blockOutlines state).flatMap (·.flatten)

/--
Whether the block outline {name}`r` is missing from one of the arrays {name}`nodes`, as
{name}`intermediateNodes` gives them.
-/
def changedInIntermediate (nodes : Array (Array BlockOutline)) (r : BlockOutline) : Bool :=
  nodes.any fun state => !state.contains r

/--
The children of {name}`requiredReusedChildren` that no trace record unchanged from {name}`prev`
reports with their range and kind.

Children are required after a sequence of one LSP edit ({name}`oneEdit`), after a longer sequence
when the fuzzer waited for the diagnostics after each of its LSP edits ({name}`waited`), and after
an LSP edit of a longer sequence ({name}`lspEdit`) when trace records show the edited block before
and after it. Children of {name}`childrenAtParseError` aren't required, and neither are children
that differ in one of the intermediate diagnostics {name}`intermediate`. Children are required along
the order of elaboration in {name}`prev`, up to the first child whose place differs in {name}`diags`
or in an intermediate state, and they include the children after {name}`changeEnd?`, the end of
the change in the old text. After a longer sequence that the fuzzer didn't wait between, the
children of {name}`requiredAcrossStates` are required, given the top-level blocks {name}`states` of
the sequence's states.
-/
def childViolations (profile : GenreProfile) (before : Array BlockOutline)
    (editPos : String.Pos.Raw)
    (oneEdit waited lspEdit : Bool) (prev diags : Array TextDiagnostic)
    (intermediate : Array (Array TextDiagnostic)) (states : Array (Array Syntax))
    (changeEnd? : Option String.Pos.Raw := none) : Array BlockOutline :=
  let requiredChildren :=
    if childrenRequired editPos oneEdit waited lspEdit prev diags then
      requiredReusedChildren profile before (blocksElaboratedAgain prev diags) editPos
        (excluded := excludedChild (childrenAtParseError prev diags editPos)
          (intermediateNodes intermediate))
        (order := orderInStates editPos prev diags intermediate changeEnd?)
        (changeEnd? := changeEnd?)
    else requiredAcrossStates profile before prev diags editPos states changeEnd?
  let reusedChildren := childrenReused prev diags
  requiredChildren.filter fun r => !reusedChildren.any (sameChild r)
where
  /--
  Whether the children before the edit are required along the order of elaboration of the
  diagnostics: after a sequence of one LSP edit, after a longer sequence that the fuzzer waited
  between, and after an LSP edit of a longer sequence when trace records show the edited block
  before and after it.
  -/
  childrenRequired (editPos : String.Pos.Raw) (oneEdit waited lspEdit : Bool)
      (prev diags : Array TextDiagnostic) : Bool :=
    oneEdit || waited || lspEdit && (blockRecordAt? prev editPos).isSome &&
      (newBlockRecord? prev diags editPos).isSome
  /--
  Whether the child {name}`r` is left out of the required children: it is among the children at a
  parse error {name}`atParseError`, or it is missing from one of the intermediate states
  {name}`changed`.
  -/
  excludedChild (atParseError : Array BlockOutline) (changed : Array (Array BlockOutline))
      (r : BlockOutline) : Bool :=
    atParseError.any (sameChild r) || changedInIntermediate changed r
  /--
  The children of a node in the order of elaboration that the trace records give. A directive with
  extraction has none unless {name}`bodyRequired` is true for {name}`requiredItems` after an edit
  at {name}`editPos` that ends at {name}`changeEnd?`.
  -/
  orderInStates (editPos : String.Pos.Raw) (prev diags : Array TextDiagnostic)
      (intermediate : Array (Array TextDiagnostic)) (changeEnd? : Option String.Pos.Raw) :
      BlockOutline → Array BlockOutline := fun p =>
    -- A directive with extraction reuses the children of its body only when it reuses every piece
    -- and step.
    let later := intermediate.push diags
    if bodyRequired prev later (requiredItems p editPos prev later changeEnd?) p then
      childrenInOrder (childRecords prev) (later.map childRecords) p
    else #[]

/--
The required pieces of extracted syntax and steps that {name}`diags` doesn't report again, for the
top-level directives with extraction that contain {name}`editPos`. {name}`changeEnd?` is the end of
the change in the old text.

When {name}`childViolations.childrenRequired` is true for the same arguments, the required ones are
those of {name}`requiredItems`, and the states after the edit are the diagnostics
{name}`intermediate` and {name}`diags`. Otherwise they are those of {name}`requiredItemsAcross`,
given the top-level blocks {name}`states` of the sequence's states.
-/
def extractionViolations (profile : GenreProfile) (before : Array BlockOutline)
    (editPos : String.Pos.Raw) (oneEdit waited lspEdit : Bool) (prev diags : Array TextDiagnostic)
    (intermediate : Array (Array TextDiagnostic)) (states : Array (Array Syntax))
    (changeEnd? : Option String.Pos.Raw := none) : Array ExtractionRecord :=
  let required (p : BlockOutline) :=
    if childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags then
      requiredItems p editPos prev (intermediate.push diags) changeEnd?
    else requiredItemsAcross profile p editPos prev diags states changeEnd?
  let now := extractionRecords diags
  before.filter (fun p => containsPos editPos p && extracts prev p) |>.flatMap fun p =>
    required p |>.filter (!now.contains ·)

/-! # Lean Code -/

/--
The kinds of the tactic steps that can contain an edit while Lean reuses the tactics before it:
bullets and {lit}`have`, whose proof after {lit}`by` reuses its tactics.
-/
def tacticsKeepingReuse : List SyntaxNodeKind := [`Lean.cdot, ``Lean.Parser.Tactic.tacticHave__]

/--
Whether the reuse oracle requires the tactics before an edit inside the tactic step {name}`s`, which
contains the edit in the old or the new text.

The step's kind is one of {name}`tacticsKeepingReuse`. The old tactic steps {name}`oldSteps` and the
new ones {name}`newSteps` each have a step of that kind that starts where {name}`s` starts. The old
one ends at or after {name}`changeEnd`, the end of the change in the old text. The new one ends
later by as much as the code's end moves from {name}`oldEnd` to {name}`newEnd`.
-/
def keepsTacticReuse (oldSteps newSteps : Array TacticRecord) (changeEnd oldEnd newEnd : Nat)
    (s : TacticRecord) : Bool :=
  tacticsKeepingReuse.contains s.kind &&
    oldSteps.any fun o => o.start == s.start && o.kind == s.kind && changeEnd ≤ o.stop &&
      newSteps.any fun n =>
        n.start == s.start && n.kind == s.kind && n.stop + oldEnd == o.stop + newEnd

/--
The tactics of the command record {name}`cmd` that the reuse oracle requires to be reused after an
edit whose first change is at byte {name}`edit`. The old tactic steps of the command that contained
the edit are {name}`oldSteps`.

A required tactic ends before the edit. Each step of {name}`cmd` or {name}`oldSteps` that contains
both the tactic and the edit satisfies {name}`keepsTacticReuse` for the change's end
{name}`changeEnd` and the code's ends {name}`oldEnd` and {name}`newEnd`.

A required tactic also ends before every error in the command from its first tactic on, at the byte
positions {name}`errors`. Lean doesn't keep the result of a tactic that throws, and it doesn't run
the tactics after it. A parse error starts where the token before it ends, and the tactic that ends
there may have reached past the edit before it.
-/
def requiredTactics (cmd : CommandRecord) (oldSteps : Array TacticRecord)
    (edit changeEnd oldEnd newEnd : Nat) (errors : Array Nat) : Array TacticRecord :=
  let inCommand := errors.filter fun p => cmd.tactics[0]?.any (·.start ≤ p) && p < cmd.stop
  cmd.tactics.filter fun t => t.stop < edit && inCommand.all (t.stop < ·) &&
    (cmd.tactics ++ oldSteps).all fun s =>
      !(s.start < edit && edit ≤ s.stop && s.start ≤ t.start && t.stop ≤ s.stop) ||
        keepsTacticReuse oldSteps cmd.tactics changeEnd oldEnd newEnd s

/--
The commands and tactics of the {lit}`lean` code block edited at {name}`editPos` that the reuse
oracle requires and that Lean didn't reuse, as their byte ranges.

The commands are those of the code block's trace record in {name}`prev` whose text ends before
{name}`editPos`, which a new trace record in {name}`diags` gives with the same range. Lean
elaborates a command again when its text or the text before it changes, its trailing whitespace
and comments included. {name}`text` is the text after the edit, and the positions of the errors
among {name}`diags` are found in it. Nothing is required unless {name}`getsPrevious` is true for
the code block's outline among {name}`before`, so that Lean has the code block's previous
elaboration.

The tactics are those of {name}`requiredTactics` in the first command that Lean didn't reuse, when
{name}`tactics` is true. They are required only when the end of the change in the old text,
{name}`changeEnd?`, is known, and when the old record has tactic steps in the command that contained
the edit.

After a sequence that the fuzzer waited between, {name}`intermediate` are the diagnostics of its
intermediate states. A command is required only when the code block's trace record in each of them
has a command with the same range. A tactic is required only when each of these records has a tactic
step with the same range and kind. After a parse error, a command or tactic can reach past the edit
in an intermediate state.
-/
def leanCodeViolations (text : String) (before : Array BlockOutline) (editPos : String.Pos.Raw)
    (changeEnd? : Option String.Pos.Raw) (prev diags : Array TextDiagnostic)
    (intermediate : Array (Array TextDiagnostic)) (getsPrevious : BlockOutline → Bool)
    (tactics : Bool) :
    Array (Nat × Nat) := Id.run do
  let edit := editPos.byteIdx
  let prevRecords := leanCodeRecords prev
  let some old := prevRecords.find? fun r => (codeRange? r).any fun (s, e) => s ≤ edit && edit ≤ e
    | return #[]
  let some (codeStart, _) := codeRange? old | return #[]
  -- A trace record that is unchanged shows that the code block wasn't elaborated again.
  let some new := (leanCodeRecords diags).find? fun r =>
      !prevRecords.contains r && (codeRange? r).any (·.1 == codeStart)
    | return #[]
  let block? := (before.flatMap (·.flatten)).find? fun b =>
    b.kind == ``Lean.Doc.Parser.Block.codeblock && b.range?.isSome &&
      b.startPos.byteIdx < codeStart && codeStart ≤ b.stopPos.byteIdx
  unless block?.any getsPrevious do return #[]
  let between := intermediate.map fun state =>
    (leanCodeRecords state).find? fun r => (codeRange? r).any (·.1 == codeStart)
  let keptCommand (c : CommandRecord) := between.all (·.any (·.commands.any fun c' =>
    c'.start == c.start && c'.stop == c.stop))
  let keptTactic (t : TacticRecord) := between.all (·.any (·.commands.any (·.tactics.any fun t' =>
    t'.kind == t.kind && t'.start == t.start && t'.stop == t.stop)))
  let commands := old.commands.filter (·.stop < edit) |>.filterMap fun c =>
    new.commands.find? fun c' => c'.start == c.start && c'.stop == c.stop
  let fileMap := FileMap.ofString text
  let errors := diags.filter (·.severity == "error") |>.map fun d =>
    (fileMap.lspPosToUtf8Pos d.pos).byteIdx
  let oldSteps? := old.commands.find? (fun c => c.start < edit && edit ≤ c.stop)
    |>.map (·.tactics) |>.filter (!·.isEmpty)
  let tacticRanges := if !tactics then #[] else
    match new.commands.find? (fun c => !c.reused && c.start < edit && edit ≤ c.stop), oldSteps?,
      changeEnd?, codeRange? old, codeRange? new with
    | some cmd, some oldSteps, some changeEnd, some (_, oldEnd), some (_, newEnd) =>
      requiredTactics cmd oldSteps edit changeEnd.byteIdx oldEnd newEnd errors
        |>.filter (fun t => !t.reused && keptTactic t) |>.map fun t => (t.start, t.stop)
    | _, _, _, _, _ => #[]
  let commandRanges := commands.filter (fun c => !c.reused && keptCommand c) |>.map fun c =>
    (c.start, c.stop)
  return commandRanges ++ tacticRanges

/-- The code block syntax node among {name}`blocks` and inside them that starts at {name}`start`. -/
def codeBlockAt? (blocks : Array Syntax) (start : String.Pos.Raw) : Option Syntax :=
  (blocks.flatMap blockNodes).find? fun n =>
    n.isOfKind ``Lean.Doc.Parser.Block.codeblock && syntaxStart? n == some start

/--
Whether the code block {name}`b` has the same opening line in each of the states {name}`states` and
a closing fence in each of them. Each state is given by its top-level blocks, and there is at least
one.
-/
def sameCodeBlockIn (states : Array (Array Syntax)) (b : BlockOutline) : Bool :=
  -- The fence and the name with the arguments are the first two arguments of a code block's node,
  -- and the closing fence is the fourth.
  let opening (n : Syntax) := mkNullNode #[n[0], n[1]]
  match states.mapM (codeBlockAt? · b.startPos) with
  | some nodes => !nodes.isEmpty && nodes.all fun n => !n[3].isMissing &&
      nodes[0]?.any fun first => (opening n).eqWithInfo (opening first)
  | none => false

/--
Whether the language server elaborates the code block {name}`b`, which contains {name}`editPos`,
with its previous elaboration, given the conditions of {name}`childViolations`.

A top-level code block has it. A child has it when it comes right after the reused children of its
parent at the end of the path of {name}`requiredReusedChildren`. After a sequence that the fuzzer
didn't wait between, the reused children are those of {name}`requiredAcrossStates`, all children
before the code block must be among them, and {name}`sameCodeBlockIn` must be true for the sequence's
states. After a longer sequence that the fuzzer waited between, each intermediate state has a trace
record of the code block's commands.
-/
def getsPreviousCode (profile : GenreProfile) (before : Array BlockOutline)
    (editPos : String.Pos.Raw) (oneEdit waited lspEdit : Bool) (prev diags : Array TextDiagnostic)
    (intermediate : Array (Array TextDiagnostic)) (states : Array (Array Syntax))
    (changeEnd? : Option String.Pos.Raw) (b : BlockOutline) : Bool :=
  let isB (n : BlockOutline) := n.startPos == b.startPos && n.kind == b.kind
  let codeStarts := (leanCodeRecords prev).filterMap fun r => (codeRange? r).map (·.1) |>.filter
    fun s => b.startPos.byteIdx < s && s ≤ b.stopPos.byteIdx
  let inEachIntermediate := intermediate.all fun state =>
    (leanCodeRecords state).any fun r => (codeRange? r).any fun (s, _) => codeStarts.contains s
  if childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags then
    let (_, next?) := requiredReusedChildren.reusedAlongPath profile before
      (blocksElaboratedAgain prev diags) editPos
      (childViolations.excludedChild (childrenAtParseError prev diags editPos)
        (intermediateNodes intermediate)) (fun _ => true)
      (childViolations.orderInStates editPos prev diags intermediate changeEnd?) changeEnd?
    (before.contains b || next?.any isB) && inEachIntermediate
  else
    let (reused, next?) :=
      requiredAcrossStates.reusedAcrossStates profile before prev diags editPos states changeEnd?
    let required := requiredAcrossStates profile before prev diags editPos states changeEnd?
    (before.contains b || next?.any isB && reused.all required.contains) && sameCodeBlockIn states b

/--
Applies the reuse oracle after an edit sequence or one of its LSP edits, and describes the
violations of {name}`blockViolations`, {name}`childViolations`, {name}`leanCodeViolations` and
{name}`extractionViolations` if there are any.

{name}`profile` is the document's genre profile, {name}`before` are the top-level block outlines
before the edit, {name}`prev` and {name}`diags` are its diagnostics before and after, and
{name}`text` is the text after it. {name}`changeEnd?` is the end of the edit's change in the old
text, when it is known. {name}`oneEdit` is true
for an edit sequence of one LSP edit and {name}`lspEdit` for one LSP edit of a longer sequence, and
{name}`waited` is true for a longer sequence when the fuzzer waited for the diagnostics after each
of its LSP edits, and {name}`intermediate` are then the diagnostics after each LSP edit but the
last. For a longer sequence that the fuzzer didn't wait between, {name}`states` are the top-level
blocks of each of its states, as {name}`parseTopLevelBlocks` gives them. They go from the state
before the sequence to the state after it.
-/
public def reuseViolation? (profile : GenreProfile) (text : String) (before : Array BlockOutline)
    (editPos : String.Pos.Raw)
    (oneEdit : Bool) (prev diags : Array TextDiagnostic) (lspEdit : Bool := false)
    (waited : Bool := false) (intermediate : Array (Array TextDiagnostic) := #[])
    (states : Array (Array Syntax) := #[]) (changeEnd? : Option String.Pos.Raw := none) :
    Option String :=
  let early := blockViolations before editPos oneEdit prev diags
  let notReused := childViolations profile before editPos oneEdit waited lspEdit prev diags
    intermediate states changeEnd?
  let code := leanCodeViolations text before editPos changeEnd? prev diags intermediate
    (getsPreviousCode profile before editPos oneEdit waited lspEdit prev diags intermediate states
      changeEnd?)
    (childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags)
  let extracted := extractionViolations profile before editPos oneEdit waited lspEdit prev diags
    intermediate states changeEnd?
  if early.isEmpty && notReused.isEmpty && code.isEmpty && extracted.isEmpty then none
  else
    let fileMap := FileMap.ofString text
    let lineCol (p : Lean.Position) := s!"{p.line}:{p.column}"
    let starts (bs : Array BlockOutline) := bs.map (lineCol <| fileMap.toPosition ·.startPos)
    let ranges := code.map fun (s, e) =>
      s!"{lineCol (fileMap.toPosition ⟨s⟩)}-{lineCol (fileMap.toPosition ⟨e⟩)}"
    let what :=
      (if early.isEmpty then []
       else [s!"top-level blocks at {(starts early).toList} were elaborated again"]) ++
      (if notReused.isEmpty then []
       else [s!"children of lists, description lists, block quotes, directives, or items of \
         lists or description lists at {(starts notReused).toList} weren't reused"]) ++
      (if code.isEmpty then []
       else [s!"Lean commands or tactics at {ranges.toList} weren't reused"]) ++
      (if extracted.isEmpty then []
       else [s!"pieces of extracted syntax or steps of directives with extraction at \
         {(extracted.map (lineCol <| fileMap.toPosition ⟨·.start⟩)).toList} weren't reused"])
    some s!"{" and ".intercalate what}, although the reuse oracle requires them to be reused: \
      they end before {lineCol (fileMap.toPosition editPos)}, the first position that the edit \
      changed, or start after the change."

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
  /--
  Waiting for the responses to the requests that were sent right after the last LSP edit of edit
  sequence {name}`sequence`, once the server has published the diagnostics.
  -/
  | awaitingEarly (sequence : Nat)
  /--
  Waiting for a cold elaboration of a state of edit sequence {name}`sequence` to reach the block of
  the state's first change, before the LSP edit that gives the state is sent.
  -/
  | reachingCold (sequence : Nat)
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
  | .sending i .. | .waiting i .. | .waitingAfterLast i | .awaitingEarly i | .reachingCold i
  | .observing i ..
  | .checking i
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
  | .awaitingEarly _ =>
    "waiting for the responses to the requests sent right after the last LSP edit"
  | .reachingCold _ => "waiting for a cold elaboration to reach the block of the edit"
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
  | .waitingAfterLast _, .waitingAfterLast _ | .awaitingEarly _, .awaitingEarly _
  | .reachingCold _, .reachingCold _
  | .checking _, .checking _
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

/--
The factor, in percent, by which the re-elaborating server may take longer for a state than the
rest of its cold elaboration.
-/
public def stallFactorPercent : Nat := 200

/-- The milliseconds that a state may take beyond the factor of the cold elaboration's rest. -/
public def stallFloorMs : Nat := 500

/--
Whether the re-elaborating server took too long for a state: {name}`incMs` milliseconds from the
LSP edit to the end of processing, when the cold elaboration's rest took {name}`coldRestMs`
milliseconds. The rest of a cold elaboration starts when the blocks before the edited top-level
block are processed, and ends with the processing of the text.
-/
public def isStall (incMs coldRestMs : Nat) : Bool :=
  incMs * 100 > stallFactorPercent * coldRestMs + stallFloorMs * 100

/-- The processing ranges that a server had reported at a time during a wait. -/
public structure ProgressSample where
  /-- The milliseconds since the wait started. -/
  ms : Nat
  ranges : Array Lsp.Range
deriving Inhabited, ToJson, FromJson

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
  Blocks of {name}`requiredReusedBlocks` were elaborated again, or children of
  {name}`requiredReusedChildren` or commands and tactics of {name}`leanCodeViolations` weren't
  reused, after edit sequence {name}`sequence` or after one of its LSP edits.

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
  The re-elaborating server took {name}`incMs` milliseconds for the state after LSP edit
  {name}`state` of the edit sequence, which {name}`isStall` finds too long when the rest of the cold
  elaboration, from the top-level block on line {name}`blockLine` (counted from 0), took
  {name}`coldRestMs` milliseconds. The whole cold elaboration took
  {name}`coldMs` milliseconds. {name}`progress` are the re-elaborating server's processing ranges at
  intervals during its wait.
  -/
  | stall (sequence state : Nat) (atEnd : Bool) (blockLine incMs coldRestMs coldMs : Nat)
      (progress : Array ProgressSample)
  /--
  A response to a request of {name}`method`, sent right after the last LSP edit of the edit
  sequence, disagrees with the response once the state is processed, as
  {name}`Observation.earlyDisagreements` says.
  -/
  | early (sequence : Nat) (method : String) (detail : String)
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
  | .semantic k .. | .reuse k _ | .languageServer k _ | .liveness k .. | .stall k .. | .early k ..
  | .crash k .. => k

/-- The name of the oracle that failed, or the word {lit}`crash` for a {name}`Failure.crash`. -/
def Failure.kind : Failure → String
  | .semantic .. => "semantic"
  | .reuse .. => "reuse"
  | .languageServer .. => "language server"
  | .liveness .. => "liveness"
  | .stall .. => "stall"
  | .early .. => "early request"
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
  | .stall (atEnd := atEnd) .. => s!"stall failure {stateWords atEnd}"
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
  | .reuse _ d | .languageServer _ d | .early _ _ d => indented (d.splitOn "\n")
  | .crash _ d server? =>
    indented (d.splitOn "\n" ++ ((server?.map (·.lines)).getD []))
  | .liveness _ step processing messages =>
    let ranges :=
      if processing.isEmpty then "none" else ", ".intercalate (processing.toList.map showRange)
    indented ([s!"no response within the time limit while {step.description}",
      s!"last processing ranges: {ranges}", "last published diagnostics, at most 20:"] ++
      messages.toList.map ("  " ++ ·))
  | .stall _ state _ blockLine incMs coldRestMs coldMs progress =>
    let sample (p : ProgressSample) :=
      let ranges := if p.ranges.isEmpty then "none"
        else ", ".intercalate (p.ranges.toList.map showRange)
      s!"  {p.ms} ms: {ranges}"
    indented ([s!"after LSP edit {state}, the re-elaborating server took {incMs} ms",
      s!"the cold elaboration of the same text took {coldRestMs} ms from the edited top-level \
        block on line {blockLine + 1} on, and {coldMs} ms in all",
      s!"allowed: {stallFactorPercent} percent of the time from the edited block on plus \
        {stallFloorMs} ms",
      "the re-elaborating server's processing ranges during its wait:"] ++
      (if progress.isEmpty then ["  none reported before the end"] else progress.toList.map sample))
