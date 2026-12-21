/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json.FromToJson
public import Lean.Data.Position
public import Lean.DocString.Syntax
public import Std.Time.Zoned
public import Std.Time.Format
public import Verso.Doc.PartialDirectiveView
import Lean.DocString.View

set_option doc.verso true

/-!
The block outline of a top-level block, which the trace class `Elab.Verso.blocks` reports as JSON
for each top-level block of a `#doc` document. The outline describes the block syntax nodes of the
block, nested as the nodes are, with enough about each one to tell whether an edit left it
unchanged. The language server tests and the reuse measure read the trace to see which blocks were
elaborated again after an edit.
-/

namespace Verso.Doc.Concrete

open Lean

/--
The source range of a block syntax node's text, as byte positions and as lines and columns. Programs
that read the trace use the byte positions. The lines and columns are for people.
-/
public structure BlockRange where
  /-- The position of the node's first character. -/
  start : String.Pos.Raw
  /-- The position after the node's last character. -/
  stop : String.Pos.Raw
  /-- The line and column of {name}`BlockRange.start`. -/
  startPosition : Position
  /-- The line and column of {name}`BlockRange.stop`. -/
  stopPosition : Position
deriving Inhabited, Repr, BEq

public instance : ToJson BlockRange where
  toJson r := Json.mkObj [
    ("start", r.start.byteIdx), ("stop", r.stop.byteIdx),
    ("startPosition", toJson r.startPosition), ("stopPosition", toJson r.stopPosition)
  ]

public instance : FromJson BlockRange where
  fromJson? j := do
    return {
      start := ⟨← j.getObjValAs? Nat "start"⟩, stop := ⟨← j.getObjValAs? Nat "stop"⟩,
      startPosition := ← j.getObjValAs? Position "startPosition",
      stopPosition := ← j.getObjValAs? Position "stopPosition"
    }

namespace BlockOutline

/--
The range of a block syntax node's text, from its first token to its last. Tokens without positions,
empty tokens and line break nodes are left out. Tokens' ranges end before the line breaks at their
ends. The range therefore ends before any line break that ends the node.
-/
public def blockTextRange? : Syntax → Option Syntax.Range
  | .atom info val => do
    let start ← info.getPos?
    let stop := min (← info.getTailPos?) (start + val.dropEndWhile '\n')
    let r : Syntax.Range := ⟨start, stop⟩
    if r.start < r.stop then some r else none
  | .ident info .. => do
    let r : Syntax.Range := ⟨← info.getPos?, ← info.getTailPos?⟩
    if r.start < r.stop then some r else none
  | .node _ k args =>
    if k == ``Lean.Doc.Parser.Inline.linebreak then none
    else args.foldl (init := none) fun acc a =>
      match acc, blockTextRange? a with
      | some r, some r' => some ⟨min r.start r'.start, max r.stop r'.stop⟩
      | r, none | none, r => r
  | .missing => none

def hashSourceInfo : SourceInfo → UInt64
  | .original leading pos trailing endPos =>
    mixHash 1 (hash (leading.toString, pos, trailing.toString, endPos))
  | .synthetic pos endPos canonical => mixHash 2 (hash (pos, endPos, canonical))
  | .none => 3

def hashPreresolved : Syntax.Preresolved → UInt64
  | .namespace ns => mixHash 4 (hash ns)
  | .decl n fields => mixHash 5 (hash (n, fields))

/--
A hash of syntax. Syntax trees that {name}`Syntax.eqWithInfo` finds equal have the same hash.
-/
def hashSyntax : Syntax → UInt64
  | .missing => 6
  | .node info kind args =>
    args.foldl (init := mixHash 7 (hash (hashSourceInfo info, kind, args.size)))
      fun h arg => mixHash h (hashSyntax arg)
  | .atom info val => mixHash 8 (hash (hashSourceInfo info, val))
  | .ident info rawVal val preresolved =>
    preresolved.foldl (init := mixHash 9 (hash (hashSourceInfo info, rawVal.toString, val)))
      fun h p => mixHash h (hashPreresolved p)

/--
Replaces the leading whitespace of the syntax's first token and the trailing whitespace of its last
token with empty substrings.
-/
def withoutOuterWhitespace (stx : Syntax) : Syntax :=
  let stx := match stx.getHeadInfo with
    | .original leading pos trailing endPos =>
      stx.setHeadInfo (.original { leading with startPos := leading.stopPos } pos trailing endPos)
    | _ => stx
  stx.unsetTrailing

/--
A digest of a block syntax node, as 16 hexadecimal digits. It is a hash of the node's syntax
{name}`stx` and of {name}`range?`, the range of the node's text.

The hash covers everything that {name}`Syntax.eqWithInfo` compares: syntax kinds, the values of
atoms and identifiers, and each token's positions and whitespace. The leading whitespace of the
node's first token and the trailing whitespace of its last token are left out. Nodes that
{name}`Syntax.eqWithInfo` finds equal and that have the same range have the same digest. Lean reuses
a command whose syntax is equal in this sense, together with its messages. Source text that is in no
token, such as text that the parser's error recovery skips, is left out.
-/
public def digestOf (stx : Syntax) (range? : Option Syntax.Range) : String :=
  (mixHash (hashSyntax (withoutOuterWhitespace stx)) (hash range?)).toBitVec.toHex

/--
Whether a syntax kind is the kind of a block syntax node: a block, a list item or a description
list item.

The block syntax kinds are those in the namespace `Lean.Doc.Parser.Block`.
-/
public def isBlockKind (k : SyntaxNodeKind) : Bool :=
  k.getPrefix == `Lean.Doc.Parser.Block ||
    k == ``Lean.Doc.Parser.ListItem.item || k == ``Lean.Doc.Parser.DescItem.item

end BlockOutline

open Lean.Doc (ArgView ArgValView)

/-- The kind of an argument's value. -/
public inductive ArgValKind where
  /-- A string literal. -/
  | str
  /-- An identifier. -/
  | name
  /-- A numeric literal. -/
  | num
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- An argument on a directive's opening line, with the kind of its value. -/
public inductive ArgOutline where
  /-- A positional argument. -/
  | anon (val : ArgValKind)
  /-- A named argument. -/
  | named (name : Name) (val : ArgValKind)
  /-- A flag, which is on when it is written with {lit}`+`. -/
  | flag (name : Name) (isOn : Bool)
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The outline of an argument, or {name}`none` when parse error recovery left out a piece of it. -/
public def ArgOutline.of? (arg : TSyntax ``Lean.Doc.Parser.arg) : Option ArgOutline := do
  let kind (val : TSyntax ``Lean.Doc.Parser.argVal) : Option ArgValKind :=
    ArgValView.of val |>.map fun
      | .str .. => .str
      | .name .. => .name
      | .num .. => .num
  if arg.raw.hasMissing then none
  match ← ArgView.of arg with
  | .anon (val := val) .. => return .anon (← kind val)
  | .named (name := x) (val := val) .. => return .named x.getId (← kind val)
  | .flag (name := x) (isOn := isOn) .. => return .flag x.getId isOn

/-- The outline of a directive's opening line. -/
public structure OpeningLineOutline where
  /-- The directive's name, or {name}`none` when parse error recovery left it out. -/
  name? : Option Name
  /-- The complete arguments, in order. -/
  completeArgs : Array ArgOutline
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The outline of the opening line of the directive {name}`v`. -/
public def OpeningLineOutline.of (v : PartialDirectiveView) : OpeningLineOutline :=
  match v.openingLine with
  | .named name args =>
    { name? := some name.getId, completeArgs := args.filterMap ArgOutline.of? }
  | .nameMissing => { name? := none, completeArgs := #[] }

/--
The outline of a block syntax node: its kind, source range, block size, digest, whether it contains
{name}`Syntax.missing`, a directive's opening line, and the outlines of the outermost block syntax
nodes in it.
-/
public structure BlockOutline where
  /-- The node's syntax kind. -/
  kind : SyntaxNodeKind
  /--
  The range of the node's text, as {name}`BlockOutline.blockTextRange?` gives it. A node of partial
  syntax whose tokens have no positions has none.
  -/
  range? : Option BlockRange
  /--
  The node's block size: the number of block syntax nodes in its syntax, including itself. List
  items and description list items count as blocks.
  -/
  size : Nat
  /--
  The digest of the node's syntax and range, as {name}`BlockOutline.digestOf` gives it. The
  whitespace before the node's first token and after its last token is left out.
  -/
  digest : String
  /-- Whether the node's syntax contains {name}`Syntax.missing`. -/
  hasMissing : Bool
  /-- The opening line of a directive, or {name}`none` for a node that isn't a directive. -/
  openingLine? : Option OpeningLineOutline := none
  /-- The outlines of the outermost block syntax nodes in the node. -/
  children : Array BlockOutline := #[]
deriving Inhabited, Repr, BEq, ToJson, FromJson

namespace BlockOutline

/--
The outermost block syntax nodes in some syntax. {name}`text` is the source text of the syntax.

A block syntax node is syntax whose kind satisfies {name}`isBlockKind`. The children of its outline
are the outlines of the outermost block syntax nodes in its arguments. Complete blocks and the
partial syntax of a block that the parser left unfinished are outlined alike. Other syntax, such as
the null node that groups partial block syntax in recovered syntax, has the outlines of the block
syntax nodes inside it.
-/
public def ofSyntax (text : FileMap) (stx : Syntax) : Array BlockOutline :=
  let children := if let .node _ _ args := stx then args.flatMap (ofSyntax text) else #[]
  if isBlockKind stx.getKind then #[node stx children] else children
where
  /--
  The outline of a block syntax node, given the outlines of the outermost block syntax nodes in it.
  -/
  node (stx : Syntax) (children : Array BlockOutline) : BlockOutline :=
    let textRange? := blockTextRange? stx
    let range? := textRange? |>.map fun r => {
      start := r.start, stop := r.stop,
      startPosition := text.toPosition r.start, stopPosition := text.toPosition r.stop
    }
    { kind := stx.getKind, range?, size := 1 + children.foldl (· + ·.size) 0,
      digest := digestOf stx textRange?, hasMissing := stx.hasMissing,
      openingLine? := (PartialDirectiveView.of ⟨stx⟩).map OpeningLineOutline.of, children }

/-- The position of the node's first character, or 0 if it has no range. -/
public def startPos (b : BlockOutline) : String.Pos.Raw := (b.range?.map (·.start)).getD 0

/-- The position after the node's last character, or 0 if it has no range. -/
public def stopPos (b : BlockOutline) : String.Pos.Raw := (b.range?.map (·.stop)).getD 0

/-- The node and all the block syntax nodes in it, in document order. -/
public def flatten (b : BlockOutline) : Array BlockOutline :=
  #[b] ++ b.children.flatMap flatten
decreasing_by have := Array.sizeOf_lt_of_mem ‹_ ∈ b.children›; cases b; grind

end BlockOutline

/-!
# The Trace Message
-/

/--
The trace record of a top-level block, or of a child of a list, a description list, a block quote,
or an item of a list or a description list.

The record gives the time at which the block was elaborated, whether its syntax contains
{name}`Syntax.missing`, and the block outline of its syntax. The trace class `Elab.Verso.blocks`
reports it as JSON.
-/
public structure BlockElabOutline where
  /--
  The date and time at which the block was elaborated, to the microsecond, in local time. When the
  local time zone is unknown, the time is in UTC and ends with ` UTC`.
  -/
  elaborated : String
  /--
  Whether the syntax of the top-level block contains {name}`Syntax.missing`. The error recovery of
  the `#doc` command can place {name}`Syntax.missing` beside a block syntax node, outside every
  node of the outline.
  -/
  hasMissing : Bool := false
  /--
  Whether the record describes a child of a list, a description list, a block quote, or an item of
  a list or a description list, which the language server reports through a snapshot of its own.
  -/
  nested : Bool := false
  /-- Whether the top-level block is a null node given by error recovery. -/
  recovered : Bool := false
  /--
  The place of the child in the order in which its parent's children are elaborated, counted from
  0, or {name}`none` for a top-level block.
  -/
  place? : Option Nat := none
  /--
  The outlines of the outermost block syntax nodes in the syntax of the top-level block or child
  that the record describes.
  -/
  blocks : Array BlockOutline
deriving Inhabited, Repr, BEq, ToJson, FromJson

/--
The current date and time, to the microsecond, in local time. When the local time zone can't be
found, it is the time in UTC followed by ` UTC`.
-/
public def elaborationTime : IO String := do
  let format := "uuuu-MM-dd HH:mm:ss.SSSSSS"
  try
    return (← Std.Time.PlainDateTime.now).format format
  catch _ =>
    let now ← Std.Time.Timestamp.now
    let time := Std.Time.PlainDateTime.ofWallTime (Std.Time.WallTime.ofTimestamp now .zero)
    return time.format format ++ " UTC"

/--
The text of the `Elab.Verso.blocks` message for a top-level block, or for a child of a list, a
description list, a block quote, or an item of a list or a description list.

The text is the block's trace record ({name}`BlockElabOutline`) as a pretty-printed JSON value.
{name}`text` is the source text of the syntax. {name}`blockChild` says whether the syntax is such a
child, and {name}`recovered` says whether it is a null node given by error recovery. {name}`place?`
is a child's place in the order of elaboration.
-/
public def BlockOutline.describeElaborated (text : FileMap) (stx : Syntax) (blockChild := false)
    (recovered := false) (place? : Option Nat := none) : IO String := do
  let trace : BlockElabOutline := {
    elaborated := ← elaborationTime, hasMissing := stx.hasMissing, nested := blockChild, recovered,
    place?, blocks := BlockOutline.ofSyntax text stx
  }
  return (toJson trace).pretty
