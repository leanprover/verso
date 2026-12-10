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
Tests that blocks with thousands of children and documents with thousands of top-level blocks
elaborate. The chunks of the children and of the top-level blocks keep each compiled definition
small.

A failure means that Lean's compiler reaches its maximum recursion depth or that the document
loses blocks. The tests elaborate {lit}`#docs` documents with Lean's incremental processing of
commands under the options of the language server.
-/

namespace Verso.Tests.Incremental.ChildDefinitions.Large

open Lean Elab Command
open Verso.Tests.Incremental.ChildDefinitions

/-- The texts of the paragraphs in the block {name}`b`, at any depth, in order. -/
meta partial def paragraphTexts (b : Verso.Doc.Block Verso.Doc.Genre.none) : Array String :=
  match b with
  | .para #[.text s] => #[s]
  | .concat xs | .blockquote xs => xs.flatMap paragraphTexts
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap paragraphTexts)
  | _ => #[]

/-
A directive and a list with 5000 children elaborate, and so does a document with 5000 top-level
blocks. So does a directive with 5000 children whose priorities alternate, which are elaborated in
an order that differs from the source order at each child. Each document has all its paragraphs in
their order. The top-level blocks have 78 chunks of 64 blocks each and one of 64 of those.
-/
/--
info: directive with 5000 children of alternating priorities: paragraphs in order: true
directive with 5000 children: paragraphs in order: true
list with 5000 items: paragraphs in order: true
5000 top-level blocks: paragraphs in order: true, chunks of blocks: 79
-/
#test_msgs in
run_cmd do
  let items := paragraphs 5000 (first := "* ") (rest := "* ")
  let expected := (Array.range 5000).map (s!"Tree number {·} grows in the forest.")
  let mut lines := #[]
  let alternating := String.join <| (List.range 5000).map fun i =>
    if i % 2 == 1 then s!"Pines number {i} grow.\n\n" else s!"Tree number {i} grows.\n\n"
  let alternatingTexts := (Array.range 5000).map fun i =>
    if i % 2 == 1 then s!"Pines number {i} grow." else s!"Tree number {i} grows."
  let ranked ← rootPart (← elabDocs s!":::ranked\n{alternating}:::\n")
  lines := lines.push s!"directive with 5000 children of alternating priorities: paragraphs in \
    order: {ranked.content.flatMap paragraphTexts == alternatingTexts}"
  for (name, blocks) in [("directive with 5000 children", s!":::kept\n{paragraphs 5000}:::\n"),
      ("list with 5000 items", items), ("5000 top-level blocks", paragraphs 5000)] do
    let st ← elabDocs blocks
    let part ← rootPart st
    let inOrder := part.content.flatMap paragraphTexts == expected
    let chunks := if name.startsWith "5000" then
        s!", chunks of blocks: {(definitionsOf st).size - 5000}"
      else ""
    lines := lines.push s!"{name}: paragraphs in order: {inOrder}{chunks}"
  logInfo ("\n".intercalate lines.toList)
