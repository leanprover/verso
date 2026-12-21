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
Tests of which chunks are made of the consecutive children of a block and of the consecutive
top-level blocks of a part.

A failure means that a chunk is missing or made twice, or that the command line makes other chunks
than the language server. The tests elaborate {lit}`#docs` documents with Lean's
incremental processing of commands, under the options of the language server unless they say
otherwise.
-/

namespace Verso.Tests.Incremental.ChildDefinitions.Definitions

open Lean Elab Command Language
open Verso.Tests.Incremental.ChildDefinitions
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInputWith serverOptions waitForAll)

/-
A block's children have a chunk for each 64 of them and a chunk of each 64 such chunks. The
document has one top-level block, whose definition is the only other one.
-/
/--
info: 63 children: 0 chunks
64 children: 1 chunks
150 children: 2 chunks
4160 children: 66 chunks
150 items with a list each: 2 chunks
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 150, 4160] do
    let st ← elabDocs s!":::kept\n{paragraphs n}:::\n"
    lines := lines.push s!"{n} children: {(definitionsOf st).size - 1} chunks"
  -- An array of 64 such items has a compiled size of about 1500, which reaches `chunkThreshold`.
  let nested := String.join <| (List.range 150).map fun i =>
    s!"* * Leaf {i} one grows.\n  * Leaf {i} two grows.\n\n"
  let st ← elabDocs s!":::kept\n{nested}:::\n"
  lines := lines.push s!"150 items with a list each: {(definitionsOf st).size - 1} chunks"
  logInfo ("\n".intercalate lines.toList)

/-- A paragraph of {name}`k` sentences whose words differ from those of every other paragraph. -/
meta def distinctParagraph (k i : Nat) : String :=
  String.join ((List.range k).map fun j =>
    s!"Tree{i}a{j} *number{i}b{j}* c{i}d{j} _grows{i}e{j}_ f{i}g{j}. ") ++ "\n\n"

/-
A chunk of 64 children has its own array chunked again only from `definitionBodyThreshold`, also
when an array inside it is chunked. The chunk's array has a compiled size of about 2600, between
`chunkThreshold` and `definitionBodyThreshold`.
-/
/-- info: arrays inside chunked: true, the chunk's array chunked again: false -/
#test_msgs in
run_cmd do
  let inner := String.join ((List.range 300).map (distinctParagraph 2 <| · + 1000))
  let outer := String.join ((List.range 63).map (distinctParagraph 2))
  let st ← elabDocs s!"::::kept\n:::discarded\n{inner}:::\n\n{outer}::::\n"
  let arrays := (definitionsOf st).filter fun (_, info) => match info.type with
    | .forallE _ _ body _ => body.isAppOf ``Array
    | _ => false
  let refersTo (info : ConstantInfo) (n : Name) :=
    info.value?.any fun v => v.getUsedConstants.any (privateToUserName · == n)
  -- The chunks of large arrays are the arrays that another array refers to.
  let (chunks, defs) := arrays.partition fun (n, _) => arrays.any (refersTo ·.2 n)
  let some (_, chunk) := defs[0]? | throwError "The chunk of 64 children is missing"
  let chunked := chunk.value?.any fun
    | .lam _ _ body _ => !body.isAppOf ``List.toArray
    | _ => true
  logInfo m!"arrays inside chunked: {!chunks.isEmpty}, the chunk's array chunked again: {chunked}"

/-
A part's top-level blocks have a chunk for each 64 of them, besides their own definitions.
-/
/--
info: 63 blocks: 0 chunks
64 blocks: 1 chunks
130 blocks: 2 chunks
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 130] do
    let st ← elabDocs (paragraphs n)
    lines := lines.push s!"{n} blocks: {(definitionsOf st).size - n} chunks"
  logInfo ("\n".intercalate lines.toList)

/-
The items of three lists in one directive without the attribute `incremental` don't have chunks.
-/
/-- info: chunks of the items: 0 -/
#test_msgs in
run_cmd do
  let list (marker : String) := String.join <| (List.range 150).map fun i =>
    s!"{marker} Tree number {i} grows.\n\n"
  let st ← elabDocs s!":::sequence\n{list "*"}\n\n{list "-"}\n\n{list "1."}:::\n"
  logInfo m!"chunks of the items: {(definitionsOf st).size - 1}"

/-
The command line makes the same chunks as the language server, for children at several depths and
for top-level blocks.
-/
/-- info: same definitions: true -/
#test_msgs in
run_cmd do
  -- The list has 70 items, and its first item has 70 paragraphs.
  let nested := paragraphs 70 (first := "* ") (rest := "  ") ++ String.join
    ((List.range 69).map fun i => s!"* Leaf {i} grows.\n\n")
  let blocks := s!":::kept\n{paragraphs 150}:::\n\n{nested}\n" ++ paragraphs 130 "falls"
  let server ← elabDocs blocks
  let commandLine ← elabInputWith ((← serverOptions).setBool `internal.cmdlineSnapshots true)
    (docs blocks) none
  waitForAll (toSnapshotTree commandLine.initialSnap)
  logInfo m!"same definitions: {definitionNames server == definitionNames commandLine}"
