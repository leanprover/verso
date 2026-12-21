/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Position
public import Verso.Doc.Concrete.BlockOutline
import Std.Data.HashMap

set_option doc.verso true

/-!
A measure of how much of a Verso document the language server reuses after an edit, for the language
server tests and the benchmarks. It reads the _trace records_
({name}`Verso.Doc.Concrete.BlockElabOutline`) of the trace class `Elab.Verso.blocks`, which give the
time at which a top-level block, or a child of a list, a description list, a block quote, or an item
of a list or a description list, was elaborated and the outline of its syntax. It also reads the
{lit}`reuse stopped` messages of {option}`trace.Elab.reuse`, and computes the reused size and the
reusable size.

The block size of a block syntax node is the number of block syntax nodes in its syntax, including
itself. List items and description list items count as blocks. Reuse is prefix-based at every
level. The reused size is the total size of the largest block syntax nodes that end at or before
the reuse boundary. The reusable size is the total size of the largest block syntax nodes that the
edit leaves unchanged. Children elaborated out of source order, such as those of a directive with
priorities, are measured along the order of elaboration that their trace records give.
-/

namespace Verso.Doc.Concrete.ReuseMeasure

open Lean

open Verso.Doc.Concrete (BlockOutline BlockElabOutline)

/-- The prefix of an `Elab.Verso.blocks` trace message. -/
public def tracePrefix : String := "[Elab.Verso.blocks] "

/--
The {name}`BlockElabOutline` that the text of an `Elab.Verso.blocks` trace message gives, or
{name}`none` for any other message.
-/
public def blockElabOutline? (msg : String) : Option BlockElabOutline := do
  let value ← msg.dropPrefix? tracePrefix
  (Json.parse value.copy >>= fromJson?).toOption

/--
Removes the time at which a block was elaborated from the text of an `Elab.Verso.blocks` trace
message. Other messages are unchanged.
-/
public def stripElaborationTime (msg : String) : String :=
  match blockElabOutline? msg with
  | some trace => tracePrefix ++ (toJson { trace with elaborated := "" }).pretty
  | none => msg

/--
The outlines of the outermost block syntax nodes reported for a top-level block by an
`Elab.Verso.blocks` trace message, or an empty array for any other message.
-/
public def parseBlocksTrace (msg : String) : Array BlockOutline :=
  (blockElabOutline? msg).filter (!·.nested) |>.map (·.blocks) |>.getD #[]

/--
The outline reported by an `Elab.Verso.blocks` trace message for a child of a list, a description
list, a block quote, or an item of a list or a description list, in an array, or an empty array for
any other message.
-/
public def parseBlockChildTrace (msg : String) : Array BlockOutline :=
  (blockElabOutline? msg).filter (·.nested) |>.map (·.blocks) |>.getD #[]

/-- The total size of block syntax nodes. -/
public def totalSize (blocks : Array BlockOutline) : Nat := blocks.foldl (· + ·.size) 0

/--
Whether two block outlines have the same range and kind. A list with one item has the item's
range, so children are matched by kind as well.
-/
@[expose] public def sameChild (r b : BlockOutline) : Bool :=
  r.startPos == b.startPos && r.stopPos == b.stopPos && r.kind == b.kind

/--
The place in the order of elaboration that one of the trace records {name}`records` gives a child
for which {name}`same` is true.
-/
public def placeOf? (records : Array BlockElabOutline) (same : BlockOutline → Bool) :
    Option Nat :=
  records.findSome? fun r => if r.blocks[0]?.any same then r.place? else none

/--
The places in the order of elaboration that the trace records {name}`records` give, by the
{name}`key` of each record's first block. For each key, the first record with a place counts.
-/
def placesBy [BEq α] [Hashable α] (key : BlockOutline → α)
    (records : Array BlockElabOutline) : Std.HashMap α Nat :=
  records.foldl (init := {}) fun places r =>
    match r.blocks[0]?, r.place? with
    | some b, some place => places.insertIfNew (key b) place
    | _, _ => places

/-- The range and kind of a block outline, which {name}`sameChild` compares. -/
def rangeKey (b : BlockOutline) : String.Pos.Raw × String.Pos.Raw × Name :=
  (b.startPos, b.stopPos, b.kind)

/--
The children of {name}`p` in the order of elaboration given by the trace records {name}`before`, up
to the first child whose place differs in one of the states whose trace records are {name}`later`.

A child without a place in {name}`before` is at its index in source order. In a state of
{name}`later`, a child's record is the one with the child's start and kind, since a child that
contains the edit ends elsewhere there. A child without a record in a state of {name}`later` keeps
its place there.
-/
public def childrenInOrder (before : Array BlockElabOutline)
    (later : Array (Array BlockElabOutline)) (p : BlockOutline) : Array BlockOutline :=
  let places := placesBy rangeKey before
  let placed := p.children.zipIdx.map fun (k, i) => (places.getD (rangeKey k) i, k)
  let ordered := placed.qsort (·.1 < ·.1)
  let startKey (b : BlockOutline) := (b.startPos, b.kind)
  let laterPlaces := later.map (placesBy startKey)
  ordered.zipIdx.takeWhile (fun ((place, k), i) =>
    place == i && laterPlaces.all fun places => places[startKey k]?.all (· == i))
    |>.map (·.1.2)

/--
Whether the trace records {name}`records` show that the children of {name}`p` are elaborated in an
order other than source order.
-/
def elaboratedOutOfOrder (records : Array BlockElabOutline) (p : BlockOutline) : Bool :=
  p.children.zipIdx.any fun (k, i) => (placeOf? records (sameChild k)).any (· != i)

/--
The total size of the largest block syntax nodes among {name}`blocks` that are among the reused
children {name}`reusedChildren`.
-/
def recordedReusedSize (blocks reusedChildren : Array BlockOutline) : Nat :=
  blocks.foldl (init := 0) fun acc b =>
    if reusedChildren.any (sameChild b) then acc + b.size
    else acc + recordedReusedSize b.children reusedChildren
decreasing_by have := Array.sizeOf_lt_of_mem ‹b ∈ blocks›; cases b; grind

/--
The total size of the largest block syntax nodes that end at or before a position. Nodes without a
range are left out, but their children are counted.

When the trace records {name}`records` show that a node's children are elaborated out of source
order, the children are counted by {name}`recordedReusedSize` with the reused children
{name}`reusedChildren`.
-/
def reusedSize (blocks : Array BlockOutline) (boundary : String.Pos.Raw)
    (records : Array BlockElabOutline) (reusedChildren : Array BlockOutline) : Nat :=
  blocks.foldl (init := 0) fun acc b =>
    if b.range?.isSome && b.stopPos ≤ boundary then acc + b.size
    else if elaboratedOutOfOrder records b then acc + recordedReusedSize b.children reusedChildren
    else acc + reusedSize b.children boundary records reusedChildren
decreasing_by have := Array.sizeOf_lt_of_mem ‹b ∈ blocks›; cases b; grind

/--
Whether an edit from {name}`editPos` leaves the block syntax node {name}`b` unchanged, judged by the
block syntax nodes {name}`after` the edit. A node that ends at {name}`lastStop`, where the last
top-level block ends, or at {name}`editPos` is unchanged when it ends at or before {name}`editPos`
and a node in {name}`after` has the same range, size and digest. Another node with a range is
unchanged when it ends before {name}`editPos` and every node in {name}`after` with the same start
and {name}`BlockOutline.kind` has the same range, size and digest.
-/
def unchangedBy (editPos : String.Pos.Raw) (after : Array BlockOutline)
    (lastStop : Option String.Pos.Raw) (b : BlockOutline) : Bool :=
  let same (a : BlockOutline) :=
    a.startPos == b.startPos && a.stopPos == b.stopPos && a.size == b.size && a.digest == b.digest
  -- Syntax from the parser's error recovery that has no token positions has an outline without a
  -- range. Such a node always counts as changed.
  if b.range?.isNone then false
  -- The last top-level block is parsed as an `addLastBlockCmd` command and the blocks before it as
  -- `addBlockCmd` commands. Text added after the last block makes its command an `addBlockCmd`, and
  -- the server then reuses the block only if its syntax is unchanged.
  else if lastStop == some b.stopPos then b.stopPos ≤ editPos && after.any same
  -- An edit that adds an item to a list changes the list here, for example.
  else if b.stopPos < editPos then
    after.all fun a => a.startPos != b.startPos || a.kind != b.kind || same a
  -- Text typed at the end of a block usually extends it.
  else b.stopPos == editPos && after.any same

/-- The end of the last of the top-level block syntax nodes {name}`blocks`. -/
def lastStop? (blocks : Array BlockOutline) : Option String.Pos.Raw :=
  (blocks.getMax? fun last b => last.startPos < b.startPos).map (·.stopPos)

/--
The total size of the largest block syntax nodes that {name}`unchangedBy` finds unchanged.

When the trace records {name}`records` show that a node's children are elaborated out of source
order, the children are reusable along the order of {name}`childrenInOrder`, with the trace records
{name}`later` after the edit. The reusable children are the unchanged ones before the first changed
child in that order, and a child with an equal outline after the edit is unchanged. The first
changed child's own reusable nodes count too.
-/
def reusableSize (blocks : Array BlockOutline) (editPos : String.Pos.Raw)
    (after : Array BlockOutline) (lastStop : Option String.Pos.Raw)
    (records later : Array BlockElabOutline) : Nat :=
  blocks.foldl (init := 0) fun acc b =>
    if unchangedBy editPos after lastStop b then acc + b.size
    else if elaboratedOutOfOrder records b then
      let ordered := childrenInOrder records #[later] b
      let kept := ordered.takeWhile fun k =>
        unchangedBy editPos after lastStop k || after.contains k
      let next? := ordered[kept.size]?
      acc + b.children.foldl (init := 0) fun acc k =>
        if kept.contains k then acc + k.size
        else if next? == some k then
          acc + reusableSize k.children editPos after lastStop records later
        else acc
    else acc + reusableSize b.children editPos after lastStop records later
decreasing_by
  all_goals have := Array.sizeOf_lt_of_mem ‹b ∈ blocks›
  · have := Array.sizeOf_lt_of_mem ‹k ∈ b.children›; cases b; cases k; grind
  · cases b; grind

/-- Where a reuse boundary came from. -/
public inductive BoundarySource where
  /-- A {lit}`reuse stopped` message of {option}`trace.Elab.reuse`. -/
  | reuseStopped
  /--
  The start of the first top-level block whose trace record is new since before the edit, or the
  edit position if that block starts after it.
  -/
  | traceRecord
  /-- The edit position, when no top-level block with a range was elaborated again. -/
  | nothingElaborated
  /-- The start of the top-level block that contains the edit. -/
  | enclosingBlock
deriving Repr, BEq, Inhabited

/-- The reuse after an edit. -/
public structure ReuseResult where
  reused : Nat
  reusable : Nat
  total : Nat
  boundarySource : BoundarySource
deriving Repr, BEq, Inhabited

/--
Measures reuse after an edit that changes the text from the byte {name}`editPos` on, given the
top-level block syntax nodes {name}`blocks` before the edit and {name}`after` it. {name}`newStops`
are the positions of the {lit}`reuse stopped` messages that are new since before the edit.
{name}`newBlocks?`, if it is given, lists the top-level blocks whose trace records are new since
before the edit, which shows that they were elaborated after it.

{name}`childRecords` and {name}`childRecordsAfter` are the trace records of children before and
after the edit. A child whose record is unchanged was reused. They give the reuse inside nodes whose
children are elaborated out of source order.
-/
public def measure (blocks : Array BlockOutline) (editPos : String.Pos.Raw)
    (newStops : Array String.Pos.Raw) (after : Array BlockOutline := #[])
    (newBlocks? : Option (Array BlockOutline) := none)
    (childRecords childRecordsAfter : Array BlockElabOutline := #[]) : ReuseResult :=
  let fallback : String.Pos.Raw := (blocks.map (·.startPos) |>.filter (· ≤ editPos)).max?.getD 0
  -- The new `reuse stopped` messages give a boundary: the latest one at or before the edit, or else
  -- the earliest one after it. An edit in the whitespace after a block can lead to a message after
  -- the edit.
  let stopBoundary? :=
    (newStops.filter (· ≤ editPos)).max? <|> (newStops.filter (· > editPos)).min?
  -- A new trace record of a block without a range gives no boundary.
  let firstNew? := newBlocks?.bind fun bs =>
    (bs.filter (·.range?.isSome)).getMax? fun first b => b.startPos < first.startPos
  let enclosing? := blocks.find? fun b => b.startPos < editPos && editPos < b.stopPos
  -- A boundary that doesn't come from `reuse stopped` messages can be later than the start of the
  -- top-level block that contains the edit, for example when the edited text doesn't parse as a
  -- block and so has no trace record. Such a boundary is moved back to that block's start.
  let capped (b : String.Pos.Raw) (source : BoundarySource) : String.Pos.Raw × BoundarySource :=
    match enclosing? with
    | some e => if e.startPos < b then (e.startPos, .enclosingBlock) else (b, source)
    | none => (b, source)
  let fromTraceRecord (f : BlockOutline) := capped (min f.startPos editPos) .traceRecord
  let (boundary, source) : String.Pos.Raw × BoundarySource :=
    match stopBoundary?, firstNew? with
    -- A `reuse stopped` message inside the first block that was elaborated again shows reuse within
    -- that block, which the block's trace record can't show. When the server reuses a block whose
    -- command changed, Lean doesn't report a `reuse stopped` message, so a message at or after the
    -- end of the first block that was elaborated again leaves the boundary to its trace record.
    | some m, some f => if m < f.stopPos then (m, .reuseStopped) else fromTraceRecord f
    | some m, none => (m, .reuseStopped)
    | none, some f => fromTraceRecord f
    -- Without trace records, the boundary is the start of the last top-level block that starts at
    -- or before the edit, or the start of the document.
    | none, none => if newBlocks?.isSome then capped editPos .nothingElaborated
      else (fallback, .enclosingBlock)
  let after := after.flatMap BlockOutline.flatten
  let reusedChildren := childRecordsAfter.filter childRecords.contains |>.flatMap (·.blocks)
  { reused := reusedSize blocks boundary childRecords reusedChildren,
    reusable := reusableSize blocks editPos after (lastStop? blocks) childRecords childRecordsAfter,
    total := totalSize blocks, boundarySource := source }

/-- A size as a percentage of a total, with one decimal. -/
public def percent (part whole : Nat) : String :=
  if whole == 0 then "-" else
  let tenths := (part * 1000 + whole / 2) / whole
  s!"{tenths / 10}.{tenths % 10}%"

/-- Describes where a reuse boundary came from, in the words of reuse reports. -/
public def BoundarySource.describe : BoundarySource → String
  | .reuseStopped => "reuse stopped"
  | .traceRecord => "trace record"
  | .nothingElaborated => "nothing elaborated"
  | .enclosingBlock => "enclosing block"

/-- Describes a reuse result on one line. -/
public def ReuseResult.describe (r : ReuseResult) : String :=
  s!"reused {r.reused} ({percent r.reused r.total}) reusable {r.reusable} \
    ({percent r.reusable r.total}) total {r.total} boundary {r.boundarySource.describe}"
