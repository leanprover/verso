/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import VersoTests.Incremental.ChildDefinitions.Documents

set_option doc.verso true

/-!
Tests that the chunks made of the children of blocks and of the top-level blocks of a document
leave the document's value unchanged. The tests compare a block's value with its value in the
directive {lit}`discarded`, where its children don't have chunks.

A failure means that the chunks lose, repeat or reorder content. The tests elaborate
{lit}`#docs` documents with Lean's incremental processing of commands under the options of the
language server.
-/

namespace Verso.Tests.Incremental.ChildDefinitions.Values

open Lean Elab Command
open Verso.Tests.Incremental.ChildDefinitions

/--
Whether {name}`block` has the same value in the directive {lit}`kept`, where the children of its
blocks have chunks, as in the directive {lit}`discarded`, where they don't.
-/
meta def sameValue (block : String) : CommandElabM Bool := do
  let withChunks ← partOf (← elabDocs s!":::kept\n{block}:::\n")
  let withoutChunks ← partOf (← elabDocs s!":::discarded\n{block}:::\n")
  return withChunks == withoutChunks

/-- {name}`n` list items with the marker {name}`marker`, each a paragraph. -/
meta def items (n : Nat) (marker : Nat → String) : String :=
  String.join <| (List.range n).map fun i => s!"{marker i} Tree number {i} grows.\n\n"

/-
A block's value is the same whether its children have chunks or not, for each kind of block with
children. Most blocks have 150 children, which make two chunks of 64 children and 22 children after
them. The last block has 4160 children, so it also has a chunk of 64 of those chunks.
-/
/--
info: list: true
ordered list: true
description list: true
block quote: true
directive: true
list item: true
description: true
list of lists: true
directive with priorities: true
directive with alternating priorities: true
non-incremental directive with three lists: true
directive with 4160 children: true
-/
#test_msgs in
run_cmd do
  let directive := s!":::kept\n{paragraphs 150}:::\n"
  let descriptions := String.join <| (List.range 150).map fun i =>
    s!": Tree {i}\n\n  Oaks grow.\n\n"
  let nested := String.join <| (List.range 150).map fun i =>
    s!"* * Leaf {i} grows.\n  * Leaf {i} falls.\n\n"
  let ranked := String.join <| (List.range 150).map fun i =>
    if i % 7 == 3 then s!"Pines number {i} grow.\n\n" else s!"Tree number {i} grows.\n\n"
  let alternating := String.join <| (List.range 150).map fun i =>
    if i % 2 == 1 then s!"Pines number {i} grow.\n\n" else s!"Tree number {i} grows.\n\n"
  let cases := [
    ("list", items 150 fun _ => "*"),
    ("ordered list", items 150 fun i => s!"{i + 1}."),
    ("description list", descriptions),
    ("block quote", paragraphs 150 (first := "> ") (rest := "  ")),
    ("directive", directive),
    ("list item", paragraphs 150 (first := "* ") (rest := "  ")),
    ("description", ": Trees\n\n" ++ paragraphs 150 (first := "  ") (rest := "  ")),
    ("list of lists", nested),
    ("directive with priorities", s!":::ranked\n{ranked}:::\n"),
    ("directive with alternating priorities", s!":::ranked\n{alternating}:::\n"),
    ("non-incremental directive with three lists", s!":::sequence\n{items 100 fun _ => "*"}\n\n\
      {items 100 fun _ => "-"}\n\n{items 100 fun i => s!"{i + 1}."}:::\n"),
    ("directive with 4160 children", s!":::kept\n{paragraphs 4160}:::\n")]
  let mut lines := #[]
  for (name, block) in cases do
    lines := lines.push s!"{name}: {← sameValue block}"
  logInfo ("\n".intercalate lines.toList)

/-- The blocks that a block concatenates, at any depth, or the block itself. -/
meta partial def concatenated : Verso.Doc.Block Verso.Doc.Genre.none →
    Array (Verso.Doc.Block Verso.Doc.Genre.none)
  | .concat xs => xs.flatMap concatenated
  | b => #[b]

/-- The part {name}`p` with each block replaced by the blocks that it concatenates. -/
meta partial def unwrap (p : Verso.Doc.Part Verso.Doc.Genre.none) :
    Verso.Doc.Part Verso.Doc.Genre.none :=
  { p with content := p.content.flatMap concatenated, subParts := p.subParts.map unwrap }

/-
A document's value is the same whether its top-level blocks are referred to through chunks of
consecutive blocks or not. The document has 130 paragraphs before its first header and 70 in its
part, so both parts have more than 64 top-level blocks. The comparison puts each part's blocks in
the directive `discarded`, where they are the children of one block.
-/
/-- info: same value: true -/
#test_msgs in
run_cmd do
  let blocks (wrap : String → String) :=
    wrap (paragraphs 130) ++ "# Leaves\n\n" ++ wrap (paragraphs 70 "falls")
  let topLevel ← rootPart (← elabDocs (blocks id))
  let inDirective ← rootPart (← elabDocs (blocks fun ps => s!":::discarded\n{ps}:::\n\n"))
  logInfo m!"same value: {toString (repr topLevel) == toString (repr (unwrap inDirective))}"

/-- The number of the tree in each of the paragraphs of {name}`p`. -/
meta def treeNumbers (p : Verso.Doc.Part Verso.Doc.Genre.none) : Array Nat :=
  p.content.filterMap fun
    | .para #[.text s] => (s.splitOn " ")[2]?.bind (·.toNat?)
    | _ => none

/-- A paragraph that says whether it is the first version of a block or the second. -/
public def versionedBlock (first : Bool) : Verso.Doc.Block Verso.Doc.Genre.none :=
  .para #[.text (if first then "First version" else "Second version")]

/-
A part command changes earlier top-level blocks at every number of blocks, including when they are
in a chunk of 64 top-level blocks. It swaps two blocks, replaces the first block twice with
different arguments, or replaces the last block by another one.
-/
/--
info: 63 blocks: 63 trees, first #[0, 2, 1, 3]
64 blocks: 64 trees, first #[0, 2, 1, 3]
65 blocks: 65 trees, first #[0, 2, 1, 3]
130 blocks: 130 trees, first #[0, 2, 1, 3]
63 blocks, the first replaced twice: first version: false, second version: true, messages: #[]
64 blocks, the first replaced twice: first version: false, second version: true, messages: #[]
65 blocks, the first replaced twice: first version: false, second version: true, messages: #[]
63 blocks, the last replaced: 62 trees, last 61, replacement: true, messages: #[]
64 blocks, the last replaced: 63 trees, last 62, replacement: true, messages: #[]
65 blocks, the last replaced: 64 trees, last 63, replacement: true, messages: #[]
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 65, 130] do
    let st ← elabDocs s!"{paragraphs n}:::swapSecondAndThirdBlocks\n:::\n"
    let trees := treeNumbers (← rootPart st)
    lines := lines.push s!"{n} blocks: {trees.size} trees, first {trees.extract 0 4}"
  for n in [63, 64, 65] do
    let st ← elabDocs s!"A.\n\n:::firstVersionOfFirstBlock\n:::\n\n{paragraphs (n - 1)}\
      :::secondVersionOfFirstBlock\n:::\n"
    let text ← partOf st
    lines := lines.push s!"{n} blocks, the first replaced twice: \
      first version: {text.contains "First version"}, \
      second version: {text.contains "Second version"}, messages: {← messagesOf st}"
  for n in [63, 64, 65] do
    let st ← elabDocs s!"{paragraphs n}:::popLastBlock\n:::\n\nReplacement.\n"
    let trees := treeNumbers (← rootPart st)
    lines := lines.push s!"{n} blocks, the last replaced: {trees.size} trees, \
      last {trees.back?.getD 0}, replacement: {(← partOf st).contains "Replacement"}, \
      messages: {← messagesOf st}"
  logInfo ("\n".intercalate lines.toList)
