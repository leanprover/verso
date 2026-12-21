/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoGen.Fuzz.ValueDigest
import VersoTests.DocCommandInput

/-!
Tests that the fuzzer's value digests cover every top-level block of a {lit}`#doc` document once,
also when blocks that begin with a Lean comment share a Lean command with the block before them. A
failure means that the semantic oracle compares the values of some blocks twice or not at all.
-/

open Lean Elab Command Verso.Tests.DocCommandInput

/--
Elaborates the `#doc` command `input` as the rest of this module with the value digests on. Logs
whether the lines of the block digests are exactly the first lines of the document's paragraphs,
and the number of document digests.

Each paragraph of `input` is one line, and the document's blocks are paragraphs.
-/
elab "#value_digests_of_paragraphs " input:str : command => do
  let input := input.getString
  let (_, snaps) ← elabModuleCommands ("set_option verso.valueDigest true\n" ++ input)
  let mut blockLines := #[]
  let mut docDigests : Nat := 0
  for snap in snaps do
    for m in (commandMessages snap).toArray do
      let text ← m.data.toString
      if text.startsWith "value digest of the top-level block" then
        blockLines := blockLines.push m.pos.line
      else if text.startsWith "value digest of the document" then
        docDigests := docDigests + 1
  -- The input's first line is the `set_option` command, and its second line is the `#doc` command.
  let paragraphLines := (input.splitOn "\n").toArray.zipIdx.filterMap fun (l, i) =>
    if i > 0 && !l.trimAscii.isEmpty then some (i + 2) else none
  logInfo m!"one digest at each paragraph: {blockLines.qsort (· < ·) == paragraphLines}\n\
    document digests: {docDigests}"

/--
info: one digest at each paragraph: true
document digests: 1
-/
#test_msgs in
#value_digests_of_paragraphs "#doc (Verso.Doc.Genre.none) \"Trees\" =>
-- Oaks keep theirs.

/- Maples drop them early. -/

Leaves fall.

-- Birches are bare.

-- Elms wait.

Pines stay green.

/- Larches are the exception. -/
"

/--
info: one digest at each paragraph: true
document digests: 1
-/
#test_msgs in
#value_digests_of_paragraphs "#doc (Verso.Doc.Genre.none) \"Trees\" =>

Leaves fall.

Pines stay green.
"
