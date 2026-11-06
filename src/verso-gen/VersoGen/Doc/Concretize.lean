/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Genre.Basic
import VersoGen.WfPreprocess

set_option doc.verso true

/-!
Concretization turns a surface document into the text of a Lean module. Concretization also reports
the lines of the text that each node occupies.
-/

namespace VersoGen.Doc

open SurfaceDoc VersoGen.Genre

attribute [local grind →] Array.sizeOf_lt_of_mem
attribute [local grind! .] ItemOf.sizeOf_blocks_lt DescItemOf.sizeOf_blocks_lt

mutual
  def concretizeInline : Inline ι → String
    | .text _ s => s
    | .emph _ c => "_" ++ concretizeInlines c ++ "_"
    | .bold _ c => "*" ++ concretizeInlines c ++ "*"
    | .link _ c (.url u) => "[" ++ concretizeInlines c ++ "](" ++ u ++ ")"
    | .link _ c (.ref n) => "[" ++ concretizeInlines c ++ "][" ++ n ++ "]"
    | .role _ name args c =>
      let head := "{" ++ (if args.isEmpty then name else name ++ " " ++ args) ++ "}"
      let bracketed (_ : Unit) := head ++ "[" ++ concretizeInlines c ++ "]"
      if h : c.size = 1 then
        match c[0] with
        | .code _ s => head ++ "`" ++ s ++ "`"
        | _ => bracketed ()
      else bracketed ()
    | .image _ alt url => "![" ++ alt ++ "](" ++ url ++ ")"
    | .code _ s => "`" ++ s ++ "`"
    | .footnote _ n => "[^" ++ n ++ "]"
  termination_by i => sizeOf i

  /-- Concretizes inlines, separated by spaces. -/
  def concretizeInlines (xs : Array (Inline ι)) : String := Id.run do
    let mut out := ""
    for x in xs, i in 0...xs.size do
      if i > 0 then out := out ++ " "
      out := out ++ concretizeInline x
    return out
  termination_by sizeOf xs
end

/-- The length of the sequence of back-ticks that starts a line, after its leading spaces. -/
def leadingBackticks (line : String) : Nat :=
  ((line.dropWhile (· == ' ')).takeWhile (· == '`')).positions.length

/-- The length of the fences of a code block with the given lines. -/
def fenceLength (lines : Array (Line ι)) : Nat :=
  lines.foldl (fun acc l => Nat.max acc (leadingBackticks l.text + 1)) 3

/-- The number of colons in a directive's delimiters. -/
def delimiterLength (b : Block ι) : Nat := 3 + b.directiveDepth

/--
Which of some sibling blocks are lists that use the other marker. Lists use the other marker when
they follow a list of the same kind that uses the usual one.
-/
def otherMarkers (bs : Array (Block ι)) : Array Bool := Id.run do
  let mut out := #[]
  let mut prev? : Option BlockKind := none
  let mut prevOther := false
  for b in bs do
    let other := match prev?, b.kind with
      | some .ul, .ul | some .ol, .ol => !prevOther
      | _, _ => false
    out := out.push other
    prev? := some b.kind
    prevOther := other
  return out

/--
The range of lines that a node's text occupies in the concretized text, with the node's depth.
Parts' metadata blocks have ranges of their own.
-/
public structure LineRange (ι : Type) where
  node : Node ι
  /-- The first line, counted from 0. For a part, this is its header, or the `#doc` line. -/
  first : Nat
  /-- The last line, counted from 0. -/
  last : Nat
  /-- The node's depth: 0 for the document and one more for each enclosing node. -/
  depth : Nat
  /-- Whether the line range is a part's metadata block rather than the node. -/
  isMetadata : Bool := false
  /-- Whether the node is a top-level block: a block directly in a part. -/
  topLevel : Bool := false
deriving Inhabited

/-- The lines of a concretized text and the line ranges of its nodes, in document order. -/
structure Concretized (ι : Type) where
  lines : Array String := #[]
  ranges : Array (LineRange ι) := #[]

/--
The monad of concretization. Its state is the lines emitted so far and the line ranges recorded for
them.
-/
abbrev ConcretizeM (ι : Type) := StateM (Concretized ι)

def emit (line : String) : ConcretizeM ι Unit :=
  modify fun c => { c with lines := c.lines.push line }

def lineCount : ConcretizeM ι Nat := return (← get).lines.size

/--
Emits a node's lines with {name}`act` and records the node's line range, which spans the lines that
{name}`act` emits. The range comes before the ranges that are recorded by {name}`act`.
-/
def recordRange (node : Node ι) (depth : Nat) (act : ConcretizeM ι Unit)
    (isMetadata topLevel : Bool := false) : ConcretizeM ι Unit := do
  let first ← lineCount
  let index := (← get).ranges.size
  modify fun c =>
    { c with ranges := c.ranges.push { node, first, last := first, depth, isMetadata, topLevel } }
  act
  let last := (← lineCount) - 1
  modify fun c => { c with ranges := c.ranges.modify index ({ · with last }) }

/--
Emits groups of lines, with a blank line before each group that follows lines of the earlier
groups.
-/
def separated (groups : Array (ConcretizeM ι Unit)) : ConcretizeM ι Unit := do
  let start ← lineCount
  for g in groups do
    if (← lineCount) > start then emit ""
    g

mutual
  /--
  Concretizes a block at {name}`depth`, recording the line ranges of the block and of the blocks in
  it. The first line starts with {name}`first`, and the other lines that aren't empty start with
  {name}`rest`. With {name}`otherMarker`, a list uses {lit}`-` or {lit}`1)` as its marker. Each
  line break in a paragraph starts a new line.
  -/
  def concretizeBlock (first rest : String) (depth : Nat) (b : Block ι)
      (otherMarker topLevel : Bool := false) : ConcretizeM ι Unit :=
    recordRange (.block b) depth (topLevel := topLevel) do
      match b with
      | .para _ c =>
        -- The lines after the paragraph's line breaks start with `rest`.
        let mut start := first
        for line in (concretizeInlines c).split '\n' do
          emit (start ++ line)
          start := rest
      | .ul _ items =>
        concretizeItems first rest depth (fun _ => if otherMarker then "-" else "*") items
      | .ol _ items =>
        concretizeItems first rest depth
          (fun i => s!"{i + 1}" ++ if otherMarker then ")" else ".") items
      | .dl _ items =>
        separated <| items.attach.mapIdx fun i ⟨⟨_, term, bs⟩, _⟩ => do
          emit ((if i == 0 then first else rest) ++ ": " ++ concretizeInlines term)
          emit ""
          concretizeBlocks (rest ++ "  ") (rest ++ "  ") (depth + 2) bs
      | .blockquote _ bs => concretizeBlocks (first ++ "> ") (rest ++ "  ") (depth + 1) bs
      | .directive _ name args bs =>
        let delim := "".pushn ':' (delimiterLength b)
        emit (first ++ delim ++ if args.isEmpty then name else name ++ " " ++ args)
        concretizeBlocks rest rest (depth + 1) bs
        emit (rest ++ delim)
      | .code _ name args lines =>
        let fence := "".pushn '`' (fenceLength lines)
        emit (first ++ fence ++ if args.isEmpty then name else name ++ " " ++ args)
        for line in lines do
          emit (if line.text.isEmpty then line.text else rest ++ line.text)
        emit (rest ++ fence)
      | .command _ name args =>
        emit (first ++ "{" ++ (if args.isEmpty then name else name ++ " " ++ args) ++ "}")
      | .linkDef _ label url => emit (first ++ "[" ++ label ++ "]: " ++ url)
      | .footnoteDef _ label c => emit (first ++ "[^" ++ label ++ "]: " ++ concretizeInlines c)
  termination_by sizeOf b
  decreasing_by all_goals grind

  /--
  Concretizes blocks at {name}`depth`, separated by blank lines. The first line starts with
  {name}`first`, and the other lines that aren't empty start with {name}`rest`.
  -/
  def concretizeBlocks (first rest : String) (depth : Nat) (bs : Array (Block ι)) :
      ConcretizeM ι Unit :=
    separated <| (bs.attach.zip (otherMarkers bs)).mapIdx fun i (⟨b, _⟩, other) =>
      concretizeBlock (if i == 0 then first else rest) rest depth b other
  termination_by sizeOf bs

  /-- Concretizes the items of a list at {name}`depth`, each with its marker. -/
  def concretizeItems (first rest : String) (depth : Nat) (marker : Nat → String)
      (items : Array (Item ι)) : ConcretizeM ι Unit :=
    separated <| items.mapIdx fun i item =>
      let m := marker i ++ " "
      concretizeBlocks ((if i == 0 then first else rest) ++ m) (rest.pushn ' ' m.length)
        (depth + 2) item.blocks
  termination_by sizeOf items
  decreasing_by grind
end

/--
The actions that concretize the metadata, the blocks and the sub-parts of a part at {name}`depth`,
one for each group of lines. Each action records the line ranges of the nodes that it emits. A
part's own line range is only its header.
-/
def partBody (depth : Nat) (part : Part ι) : Array (ConcretizeM ι Unit) :=
  (if part.metadata.isEmpty then #[] else #[metadata]) ++
  (part.blocks.zip (otherMarkers part.blocks)).map
    (fun (b, other) => concretizeBlock "" "" (depth + 1) b other (topLevel := true)) ++
  part.subParts.map fun sub =>
    let header := "".pushn '#' (depth + 1) ++ " " ++ sub.title
    separated <| #[recordRange (.part sub) (depth + 1) (emit header)] ++ partBody (depth + 1) sub
termination_by part
decreasing_by cases part; grind
where
  metadata : ConcretizeM ι Unit :=
    recordRange (.part part) depth (isMetadata := true) do
      emit "%%%"
      for (f, v) in part.metadata do emit (f ++ " := " ++ v)
      emit "%%%"

/-- Concretizes a document into its lines and the line ranges of its nodes. -/
def concretize (p : GenreProfile) (doc : Part ι) : Concretized ι :=
  let act : ConcretizeM ι Unit := do
    for line in p.header do emit line
    recordRange (.part doc) 0 (emit (p.docLine doc.title))
    emit ""
    separated (partBody 0 doc)
  (act.run {}).2

/--
Concretizes a document: the imports and options of the profile, the {lit}`#doc` line and the
document's body.
-/
public def concretizeDocument (p : GenreProfile) (doc : Part ι) : String := Id.run do
  let mut out := ""
  for line in (concretize p doc).lines do
    out := out ++ line ++ "\n"
  return out

/-! # Layout -/

/-- The line ranges of a document's parts and nodes in its concretized text, in document order. -/
public def layout (p : GenreProfile) (doc : Part ι) : Array (LineRange ι) :=
  (concretize p doc).ranges
