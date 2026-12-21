/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Position
public import Verso.Doc.Concrete.BlockOutline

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
edit leaves unchanged.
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
The total size of the largest block syntax nodes that end at or before a position. Nodes without a
range are left out, but their children are counted.
-/
def reusedSize (blocks : Array BlockOutline) (boundary : String.Pos.Raw) : Nat :=
  blocks.foldl (init := 0) fun acc b =>
    if b.range?.isSome && b.stopPos ≤ boundary then acc + b.size
    else acc + reusedSize b.children boundary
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

/-- The total size of the largest block syntax nodes that {name}`unchangedBy` finds unchanged. -/
def reusableSize (blocks : Array BlockOutline) (editPos : String.Pos.Raw)
    (after : Array BlockOutline) (lastStop : Option String.Pos.Raw := none) : Nat :=
  blocks.foldl (init := 0) fun acc b =>
    if unchangedBy editPos after lastStop b then acc + b.size
    else acc + reusableSize b.children editPos after lastStop
decreasing_by have := Array.sizeOf_lt_of_mem ‹b ∈ blocks›; cases b; grind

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
-/
public def measure (blocks : Array BlockOutline) (editPos : String.Pos.Raw)
    (newStops : Array String.Pos.Raw) (after : Array BlockOutline := #[])
    (newBlocks? : Option (Array BlockOutline) := none) : ReuseResult :=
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
  { reused := reusedSize blocks boundary,
    reusable := reusableSize blocks editPos after (lastStop? blocks),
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
