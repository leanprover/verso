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

set_option doc.verso true

/-!
The fuzzer's oracles, which decide whether a fuzz run has failed. The semantic oracle compares the
re-elaborating server's observations with those of a cold elaboration of the same text. The reuse
oracle reads the trace records ({name}`Verso.Doc.Concrete.BlockElabOutline`) of the trace class
`Elab.Verso.blocks`, and fails when a block of {lit}`requiredReusedBlocks` was elaborated again or a
child of {lit}`requiredReusedChildren` wasn't reused. The language server oracle compares the
responses to LSP requests with the surface document. The liveness oracle fails when the watchdog of
an execution stops it.
-/

namespace VersoGen.Fuzz

open Lean Lean.Lsp

open VersoGen.Server Verso.Doc.Concrete.ReuseMeasure

open Verso.Doc.Concrete (BlockOutline BlockElabOutline OpeningLineOutline)

open Verso.Doc (PartialDirectiveView)

open VersoGen.Edit (profiles)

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
Whether a directive with the opening line {name}`line` elaborates its children, according to the
genre profiles.
-/
def directiveRunsChildren (line : OpeningLineOutline) : Bool :=
  match line.name? with
  | none => true
  | some name => profiles.any fun profile => profile.directives.any fun d =>
    d.name.toName == name && d.acceptsArgs line.completeArgs

/-- Whether the language server reuses the children of the block outline {name}`b`. -/
def runsChildren (b : BlockOutline) : Bool :=
  b.kind == ``Lean.Doc.Parser.Block.ul || b.kind == ``Lean.Doc.Parser.Block.ol ||
    b.kind == ``Lean.Doc.Parser.Block.dl || b.kind == ``Lean.Doc.Parser.Block.blockquote ||
    b.openingLine?.any directiveRunsChildren ||
    b.kind == ``Lean.Doc.Parser.ListItem.item || b.kind == ``Lean.Doc.Parser.DescItem.item

/-- Whether a block outline has a range that contains {name}`pos`, after the outline's start. -/
def containsPos (pos : String.Pos.Raw) (b : BlockOutline) : Bool :=
  b.range?.isSome && b.startPos < pos && pos ≤ b.stopPos

/--
The children among the outlines {name}`before` that the server must reuse after an edit whose first
change is at {name}`editPos`, given the outlines {name}`after` of the top-level blocks that were
elaborated after the edit.

The result is the prefix of each node on a path inward from the top-level block that contains
{name}`editPos`. The prefix is the longest prefix of the node's children in {name}`order` that end
before {name}`editPos`, have an equal outline in {name}`after` and aren't {name}`excluded`. The path
follows the nodes that contain {name}`editPos` as long as each satisfies {name}`runsChildren` and
{name}`onPath` and comes right after its parent's prefix in {name}`order`.

{name}`order` gives a node's children in the order of elaboration, as far as the server can reuse
them along it. By default it is source order.
-/
public def requiredReusedChildren (before after : Array BlockOutline) (editPos : String.Pos.Raw)
    (excluded : BlockOutline → Bool := fun _ => false) (onPath : BlockOutline → Bool := fun _ => true)
    (order : BlockOutline → Array BlockOutline := (·.children)) : Array BlockOutline := Id.run do
  let afterNodes := after.flatMap (·.flatten)
  let required (k : BlockOutline) :=
    k.range?.isSome && k.stopPos < editPos && afterNodes.contains k && !excluded k
  -- The nodes that contain the edit position, outermost first, as long as they run children.
  let path := before.flatMap (·.flatten) |>.filter (containsPos editPos)
    |>.takeWhile fun b => runsChildren b && onPath b
  let mut result := #[]
  for p in path, next? in path.map some |>.extract 1 |>.push none do
    let reused := (order p).takeWhile required
    result := result ++ reused
    -- The next node of the path is a child of this one, and it follows the reused children only
    -- when every child before it is reused.
    let some next := next? | break
    unless (order p)[reused.size]?.any (·.startPos == next.startPos) do break
  return result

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

/--
Whether two block outlines have the same range and kind. A list with one item has the item's
range, so children are matched by kind as well.
-/
def sameChild (r b : BlockOutline) : Bool :=
  r.startPos == b.startPos && r.stopPos == b.stopPos && r.kind == b.kind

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
The priority function of the directive syntax node {name}`d`: that of the genre profiles' directive
of its name, or priority 0 for every child when no profile has the directive.
-/
def directivePriority (d : Syntax) : Syntax → Option Nat :=
  let spec? : Option Genre.DirectiveSpec := do
    let .named name _ := (← PartialDirectiveView.of ⟨d⟩).openingLine | none
    profiles.findSome? fun profile => profile.directives.find? (·.name.toName == name.getId)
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
  let placeOf? (places : Array (Syntax × Nat)) (k : BlockOutline) :=
    places.findSome? fun (c, place) => if isAt k c then some place else none
  match nodes.mapM placesInState with
  | some all =>
    let ordered := match all[0]? with
      | some first => p.children.filterMap (fun k => (placeOf? first k).map (·, k))
          |>.qsort (·.1 < ·.1)
      | none => #[]
    ordered.zipIdx.takeWhile (fun ((place, k), i) =>
      place == i && all.all fun places => placeOf? places k == some i) |>.map (·.1.2)
  | none => #[]

/--
The children that the reuse oracle requires to be reused after an edit sequence of several LSP edits
when the fuzzer didn't wait for the diagnostics between them. {name}`states` are the top-level
blocks of each state of the sequence, from the state before it to the state after it.

They are the children of {name}`requiredReusedChildren` on the path of {name}`keptPath`, along the
order of elaboration of {name}`orderAcross`, that have a trace record among {name}`prev`, the
diagnostics before the sequence. Each of them also has the same syntax in every state, inside the
node of its parent. A block whose syntax outside its children differs in some state may lose its
children's snapshots in that state, so it ends the path. A state in which error recovery gives the
top-level block as a null node ends the path too. So does a state that changes where the top-level
block starts. A child whose syntax differs in some state is elaborated again in that state, as when
it takes in the text after it.
-/
def requiredAcrossStates (before : Array BlockOutline) (prev diags : Array TextDiagnostic)
    (editPos : String.Pos.Raw) (states : Array (Array Syntax)) : Array BlockOutline :=
  let kept := keptPath states editPos
  let path := kept[0]?.getD #[]
  let recorded := prev.filter isBlocksTrace |>.flatMap (parseBlockChildTrace ·.text)
  -- A child is matched in each state inside the node of its parent, the innermost block of the path
  -- whose text contains the child's start.
  let unchanged (r : BlockOutline) :=
    let parent? := path.zipIdx.filter (fun (n, _) => (BlockOutline.blockTextRange? n).any fun t =>
      t.start ≤ r.startPos && r.startPos < t.stop) |>.back? |>.map (·.2)
    let child? (nodes : Array Syntax) := parent?.bind (nodes[·]?) |>.bind fun p =>
      (nodesInside p).find? fun n => n.getKind == r.kind && syntaxStart? n == some r.startPos
    match kept[0]?.bind child? with
    | some first => kept.all fun nodes =>
      (child? nodes).any (·.unsetTrailing.eqWithInfo first.unsetTrailing)
    | none => false
  let onPath (b : BlockOutline) :=
    path.any fun n => n.getKind == b.kind && syntaxStart? n == some b.startPos
  requiredReusedChildren before (blocksElaboratedAgain prev diags) editPos (onPath := onPath)
    (order := orderAcross directivePriority states)
    |>.filter fun r => recorded.any (sameChild r) && unchanged r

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
Whether the block outline {name}`r` is missing from the trace records of one of the diagnostics
{name}`intermediate`.
-/
def changedInIntermediate (intermediate : Array (Array TextDiagnostic)) (r : BlockOutline) : Bool :=
  intermediate.any fun state => !((blockOutlines state).flatMap (·.flatten)).contains r

/-- The trace records of children among {name}`diags`. -/
def childRecords (diags : Array TextDiagnostic) : Array BlockElabOutline :=
  diags.filterMap (blockElabOutline? ·.text) |>.filter (·.nested)

/--
The place in the order of elaboration that one of the trace records {name}`records` gives a child
for which {name}`same` is true.
-/
def placeOf? (records : Array BlockElabOutline) (same : BlockOutline → Bool) : Option Nat :=
  records.findSome? fun r => if r.blocks[0]?.any same then r.place? else none

/--
The children of {name}`p` in the order of elaboration given by the trace records {name}`before`, up
to the first child whose place differs in one of the states whose trace records are {name}`later`.

A child without a place in {name}`before` is at its index in source order. In a state of
{name}`later`, a child's record is the one with the child's start and kind, since a child that
contains the edit ends elsewhere there. A child without a record in a state of {name}`later` keeps
its place there.
-/
def childrenInOrder (before : Array BlockElabOutline) (later : Array (Array BlockElabOutline))
    (p : BlockOutline) : Array BlockOutline :=
  let placed := p.children.zipIdx.map fun (k, i) => ((placeOf? before (sameChild k)).getD i, k)
  let ordered := placed.qsort (·.1 < ·.1)
  let sameStart (k b : BlockOutline) := b.startPos == k.startPos && b.kind == k.kind
  ordered.zipIdx.takeWhile (fun ((place, k), i) =>
    place == i && later.all fun records => (placeOf? records (sameStart k)).all (· == i))
    |>.map (·.1.2)

/--
The children of {name}`requiredReusedChildren` that no trace record unchanged from {name}`prev`
reports with their range and kind.

Children are required after a sequence of one LSP edit ({name}`oneEdit`), after a longer sequence
when the fuzzer waited for the diagnostics after each of its LSP edits ({name}`waited`), and after
an LSP edit of a longer sequence ({name}`lspEdit`) when trace records show the edited block before
and after it. Children of {name}`childrenAtParseError` aren't required, and neither are children
that differ in one of the intermediate diagnostics {name}`intermediate`. Children are required along
the order of elaboration in {name}`prev`, up to the first child whose place differs in {name}`diags`
or in an intermediate state. After a longer sequence that the fuzzer didn't wait between, the
children of {name}`requiredAcrossStates` are required, given the top-level blocks {name}`states` of
the sequence's states.
-/
def childViolations (before : Array BlockOutline) (editPos : String.Pos.Raw)
    (oneEdit waited lspEdit : Bool) (prev diags : Array TextDiagnostic)
    (intermediate : Array (Array TextDiagnostic)) (states : Array (Array Syntax)) :
    Array BlockOutline :=
  let childrenRequired := oneEdit || waited || lspEdit && (blockRecordAt? prev editPos).isSome &&
    (newBlockRecord? prev diags editPos).isSome
  let atParseError := childrenAtParseError prev diags editPos
  let requiredChildren :=
    if childrenRequired then
      requiredReusedChildren before (blocksElaboratedAgain prev diags) editPos
        (excluded := fun r =>
          atParseError.any (sameChild r) || changedInIntermediate intermediate r)
        (order := childrenInOrder (childRecords prev) ((intermediate.push diags).map childRecords))
    else requiredAcrossStates before prev diags editPos states
  let reusedChildren := childrenReused prev diags
  requiredChildren.filter fun r => !reusedChildren.any (sameChild r)

/--
Applies the reuse oracle after an edit sequence or one of its LSP edits, and describes the
violations of {name}`blockViolations` and {name}`childViolations` if there are any.

{name}`before` are the top-level block outlines before the edit, {name}`prev` and {name}`diags` are
its diagnostics before and after, and {name}`text` is the text after it. {name}`oneEdit` is true
for an edit sequence of one LSP edit and {name}`lspEdit` for one LSP edit of a longer sequence, and
{name}`waited` is true for a longer sequence when the fuzzer waited for the diagnostics after each
of its LSP edits, and {name}`intermediate` are then the diagnostics after each LSP edit but the
last. For a longer sequence that the fuzzer didn't wait between, {name}`states` are the top-level
blocks of each of its states, as {name}`parseTopLevelBlocks` gives them. They go from the state
before the sequence to the state after it.
-/
public def reuseViolation? (text : String) (before : Array BlockOutline) (editPos : String.Pos.Raw)
    (oneEdit : Bool) (prev diags : Array TextDiagnostic) (lspEdit : Bool := false)
    (waited : Bool := false) (intermediate : Array (Array TextDiagnostic) := #[])
    (states : Array (Array Syntax) := #[]) : Option String :=
  let early := blockViolations before editPos oneEdit prev diags
  let notReused :=
    childViolations before editPos oneEdit waited lspEdit prev diags intermediate states
  if early.isEmpty && notReused.isEmpty then none
  else
    let fileMap := FileMap.ofString text
    let lineCol (p : Lean.Position) := s!"{p.line}:{p.column}"
    let starts (bs : Array BlockOutline) := bs.map (lineCol <| fileMap.toPosition ·.startPos)
    let what :=
      (if early.isEmpty then []
       else [s!"top-level blocks at {(starts early).toList} were elaborated again"]) ++
      (if notReused.isEmpty then []
       else [s!"children of lists, description lists, block quotes, directives, or items of \
         lists or description lists at {(starts notReused).toList} weren't reused"])
    some s!"{" and ".intercalate what}, although the reuse oracle requires them to be reused: \
      they end before {lineCol (fileMap.toPosition editPos)}, the first position that the edit \
      changed."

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
  Blocks of {name}`requiredReusedBlocks` were elaborated again, or children of
  {name}`requiredReusedChildren` weren't reused, after edit sequence {name}`sequence` or after one
  of its LSP edits.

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
