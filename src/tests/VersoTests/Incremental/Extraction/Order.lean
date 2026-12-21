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
meta import VersoTests.Incremental.Extraction.Orchard
meta import VersoTests.Incremental.ChildDefinitions.Documents

set_option doc.verso true

/-!
Tests of the pieces of extracted syntax that a directive with extraction finds, the order in which
it elaborates them and runs its steps, the state that they thread, and the terms that replace the
pieces.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard`, whose pieces and steps
log the labels of those before them.
-/

namespace Verso.Tests.Incremental.Extraction.Order

open Lean Elab Command Verso.Doc.Elab
open Verso.Tests.Incremental.Extraction.Orchard
open Verso.Tests.Incremental.ChildDefinitions (rootPart)

/-- The labels in the order of their runs, as the {lit}`orchard`'s state in the value shows them. -/
meta def tallied (messages : Array (Position × String)) : String :=
  match valueOf messages with
  | some v => ((v.splitOn "tally #")[1]?.map (·.takeWhile (· != '"') |>.copy)).getD "no tally"
  | none => "no value"

/--
An orchard with the pieces {lit}`apple` of priority 2, {lit}`birch` of priority 1, and {lit}`pear`
and {lit}`elm` of priority 0, in paragraphs and code blocks, with the steps of {name}`steps`.
-/
meta def mixed (steps : String) : String :=
  docs s!":::orchard {steps}\nOaks \{fruit 2}[apple] grow slowly.\n\n```seed 1\nbirch\n```\n\n\
    Moss \{fruit}[pear] covers the stones.\n\n```seed\nelm\n```\n:::\n"

/-
Pieces and steps run by descending priority. Among equal priorities the pieces come first, in source
order, and then the steps in their order, so a step of priority 0 runs after every piece.
-/
/--
info: steps of priorities 1 and 0: [apple, birch, first step, pear, elm, second step]
steps of priorities 3 and 2: [first step, apple, second step, birch, pear, elm]
second step before the first: [apple, birch, second step, pear, elm, first step]
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, steps) in [("steps of priorities 1 and 0", "(first := 1) (second := 0)"),
      ("steps of priorities 3 and 2", "(first := 3) (second := 2)"),
      ("second step before the first", "(first := 0) (second := 1)")] do
    lines := lines.push s!"{what}: {tallied (← elabOnce (mixed steps))}"
  logInfo ("\n".intercalate lines.toList)

/-
Each piece and step receives the state that the pieces and steps before it left, and the body
receives the final state.
-/
/--
info: pear sees [apple, birch, first step]
second step sees [apple, birch, first step, pear, elm]
the body's state: [apple, birch, first step, pear, elm, second step]
-/
#test_msgs in
run_cmd do
  let messages ← elabOnce (mixed "(first := 1) (second := 0)")
  logInfo m!"pear sees {(seenBy messages "pear").getD "nothing"}\n\
    second step sees {(seenBy messages "second step").getD "nothing"}\n\
    the body's state: {tallied messages}"

/-
Pieces are found at any depth of the directive's contents: in a paragraph, a list, a block quote, a
nested directive and another piece.
-/
/--
info: [apple, birch, pear, whole, fig, elm]
-/
#test_msgs in
run_cmd do
  let text := docs "::::orchard (whole := 0)\nOaks {fruit}[apple] grow slowly.\n\n\
    * ```seed\n  birch\n  ```\n\n> Moss {fruit}[pear] covers the stones.\n\n\
    Whole trees {fruit}[fig] stand.\n\n:::cellar\n```seed\nelm\n```\n:::\n::::\n"
  logInfo (tallied (← elabOnce text))

/--
An orchard with a paragraph that begins with {lit}`Whole` and has the priority {name}`whole`. The
paragraph contains the piece {lit}`fig`, which has the priority {name}`fig`. With
{name}`cellar`, the orchard is inside a {lit}`cellar`, so its pieces' terms take the place of
the references to them.
-/
meta def nestedPieces (whole fig : Nat) (cellar : Bool) : String :=
  let orchard := s!":::orchard (whole := {whole})\nWhole trees \{fruit {fig}}[fig] stand.\n:::\n"
  docs (if cellar then s!"::::cellar\n{orchard}::::\n" else orchard)

/--
Whether the block contains a paragraph of the text {lit}`Whole trees` and the code {lit}`fig`.
-/
meta partial def hasFigParagraph : Verso.Doc.Block Verso.Doc.Genre.none → Bool
  | .para xs => match (xs.toList : List (Verso.Doc.Inline Verso.Doc.Genre.none)) with
    | .text "Whole trees " :: .code "fig" :: _ => true
    | _ => false
  | .concat bs => bs.any hasFigParagraph
  | _ => false

/-
A piece inside another piece is replaced in the outer piece's syntax by a placeholder, which
elaborates to the inner piece's term whichever of them is elaborated first. This is also the case
when the pieces' terms take the place of the references to them. The selector reads the outer
piece's syntax as written, so it can select a paragraph by the inner piece.
-/
/--
info: inner first: [fig, whole], value has the inner piece's term in the paragraph: true
outer first: [whole, fig], value has the inner piece's term in the paragraph: true
inner first in a cellar: [fig, whole], value has the inner piece's term in the paragraph: true
outer first in a cellar: [whole, fig], value has the inner piece's term in the paragraph: true
selected by the inner piece: [whole, fig], value has the inner piece's term in the paragraph: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, whole, fig, cellar) in [("inner first", 0, 1, false), ("outer first", 1, 0, false),
      ("inner first in a cellar", 0, 1, true),
      ("outer first in a cellar", 1, 0, true)] do
    let (st, messages) ← elabState (nestedPieces whole fig cellar)
    let inParagraph := (← rootPart st).content.any hasFigParagraph
    lines := lines.push s!"{what}: {tallied messages}, \
      value has the inner piece's term in the paragraph: {inParagraph}"
  let (st, messages) ←
    elabState (docs ":::fruitParagraphs\nWhole trees {fruit}[fig] stand.\n:::\n")
  let inParagraph := (← rootPart st).content.any hasFigParagraph
  lines := lines.push s!"selected by the inner piece: {tallied messages}, \
    value has the inner piece's term in the paragraph: {inParagraph}"
  logInfo ("\n".intercalate lines.toList)

/-
The elaborator for extracted syntax receives the names of the steps' results. A piece's term that
refers to one has the step's result, also when the piece is elaborated before the step.
-/
/--
info: apple, before the step: true
pear, after the step: true
-/
#test_msgs in
run_cmd do
  let some value := valueOf (← elabOnce (mixed "(first := 1)")) | logInfo "no value"
  logInfo m!"apple, before the step: \
      {value.contains "Verso.Doc.Inline.code \"apple with first step result after 2\""}\n\
    pear, after the step: \
      {value.contains "Verso.Doc.Inline.code \"pear with first step result after 2\""}"

/-
A placeholder's term is wrapped as the term of a code block or role is wrapped where it is written,
so a directive's value is the same as when its pieces are elaborated where they are.
-/
/-- info: same value: true -/
#test_msgs in
run_cmd do
  let blocks := "Oaks {fruit}[apple] grow slowly.\n\n```seed\nbirch\n```\n\n\
    * Moss {fruit}[pear] covers the stones.\n:::\n"
  let extracted ← elabOnce (docs s!":::orchard -tally\n{blocks}")
  let inPlace ← elabOnce
    (docs s!":::thicket\n{(blocks.replace "fruit" "bud").replace "seed" "sprout"}")
  logInfo m!"same value: {(valueOf extracted).isSome && valueOf extracted == valueOf inPlace}"
