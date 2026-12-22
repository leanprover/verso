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

set_option doc.verso true

/-!
Tests of the reuse of the pieces of extracted syntax, the steps and the body of a directive with
extraction after an edit in the language server.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard`. A piece or step that
logs the same time before and after an edit was reused, and so was a paragraph of the body whose
{lit}`stamp` role logs the same time.
-/

namespace Verso.Tests.Incremental.Extraction.Reuse

open Lean Elab Command
open Verso.Tests.Incremental.Extraction.Orchard
open Verso.Tests.Incremental.Children.Reuse (sameStamp)

/-- The labels of the pieces and steps of {lit}`grove`, in the order of elaboration. -/
meta def labels : List String := ["apple", "birch", "first step", "pear", "elm", "second step"]

/-- The paragraphs of {lit}`grove`'s body, each by a piece of text on its stamp's line. -/
meta def paragraphs : List String := ["Oaks", "Moss", "Leaves", "Ferns"]

/--
An orchard whose pieces and steps run in the order of {name}`labels`, with four paragraphs in its
body, the last two after the last piece. The parameters change the text of a piece or paragraph.
-/
meta def grove (apple := "apple") (elm := "elm") (p2 := "covers") (p4 := "in October")
    (steps := "(first := 1) (second := 0)") : String :=
  docs s!":::orchard {steps}\nOaks \{fruit 2}[{apple}] grow \{stamp}[] slowly.\n\n\
    ```seed 1\nbirch\n```\n\nMoss \{fruit}[pear] {p2} \{stamp}[] the stones.\n\n\
    ```seed\n{elm}\n```\n\nLeaves \{stamp}[] fall slowly.\n\nFerns \{stamp}[] grow {p4}.\n:::\n"

/-- The pieces, steps and paragraphs of {lit}`grove` that the edit to {name}`new` reuses. -/
meta def reusedBy (old new : String) : CommandElabM String := do
  let (before, after) ← elabEdit old new
  let body := paragraphs.filter (sameStamp before after old new ·)
  return s!"reused {reusedAmong before after labels}, body {body}"

/-
An edit in a piece reuses the pieces and steps before it in the order of elaboration. The edited
piece and everything after it, the body's children included, are elaborated again.
-/
/--
info: edit in elm: reused [apple, birch, first step, pear], body []
edit in apple: reused [], body []
-/
#test_msgs in
run_cmd do
  logInfo m!"edit in elm: {← reusedBy grove (grove (elm := "ash"))}\n\
    edit in apple: {← reusedBy grove (grove (apple := "plum"))}"

/-
An edit in the body after every piece that keeps the directive's end in place reuses every piece and
step, and the body's children are reused up to the edited one. An edit that moves the directive's
end elaborates the first step and everything after it in the order again.
-/
/--
info: in place: reused [apple, birch, first step, pear, elm, second step], body [Oaks, Moss, Leaves]
end moved: reused [apple, birch], body []
-/
#test_msgs in
run_cmd do
  logInfo m!"in place: {← reusedBy grove (grove (p4 := "in January"))}\n\
    end moved: {← reusedBy grove (grove (p4 := "in the fall"))}"

/-
An edit in the body that changes the length of a paragraph moves the directive's end, so the first
step and everything after it in the order are elaborated again. An edit of the same length doesn't
move anything.
-/
/--
info: longer paragraph before elm: reused [apple, birch], body []
same length: reused [apple, birch, first step, pear, elm, second step], body [Oaks]
-/
#test_msgs in
run_cmd do
  logInfo m!"longer paragraph before elm: {← reusedBy grove (grove (p2 := "carpets"))}\n\
    same length: {← reusedBy grove (grove (p2 := "clothe"))}"

/- A change of the directive's opening line reuses nothing. -/
/-- info: reused [], body [] -/
#test_msgs in
run_cmd do
  logInfo m!"{← reusedBy grove (grove (steps := "(first := 1) (second := 0) +tally"))}"

/--
The messages of {name}`messages` with their lines, without the logged times, sorted. The order of
messages differs between elaborations that reuse different snapshots.
-/
meta def normalized (messages : Array (Position × String)) : Array (Nat × String) :=
  let strip (m : String) := if m.startsWith "stamped at" then "stamped"
    else (m.splitOn " stamped at ")[0]?.getD m
  messages.map (fun (p, m) => (p.line, strip m)) |>.qsort fun (l, m) (l', m') =>
    l < l' || (l == l' && m < m')

/-
A reused piece or step restores the state, the environment and the messages after it. After an edit,
the document's messages and value are those of an elaboration without old snapshots.
-/
/--
info: edit in elm: ash sees [apple, birch, first step, pear], messages true, value true
edit in the body: messages true, value true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, new) in [("edit in elm", grove (elm := "ash")),
      ("edit in the body", grove (p4 := "in the fall"))] do
    let (_, after) ← elabEdit grove new
    let fresh ← elabOnce new
    let sees := match seenBy after "ash" with
      | some s => s!"ash sees {s}, "
      | none => ""
    let sameValue := (valueOf after).isSome && valueOf after == valueOf fresh
    lines := lines.push
      s!"{what}: {sees}messages {normalized after == normalized fresh}, value {sameValue}"
  logInfo ("\n".intercalate lines.toList)

/- After an edit, the messages and the value are those of the command line. -/
/--
info: edit in elm: true
edit in the body: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, new) in [("edit in elm", grove (elm := "ash")),
      ("edit in the body", grove (p4 := "in the fall"))] do
    let (_, after) ← elabEdit grove new
    lines := lines.push s!"{what}: {← sameAsCommandLine after new}"
  logInfo ("\n".intercalate lines.toList)

/-
A piece is reused only with the steps that it received. After a paragraph is appended to a
directive that has a step for each paragraph, the piece receives two steps, as in a fresh
elaboration.
-/
/-- info: value as fresh: true, the piece receives: [2] -/
#test_msgs in
run_cmd do
  let oneParagraph := docs ":::stepPerParagraph\nOaks {fruit}[apple] grow.\n:::\n"
  let twoParagraphs := docs ":::stepPerParagraph\nOaks {fruit}[apple] grow.\n\nMoss covers.\n:::\n"
  let (_, after) ← elabEdit oneParagraph twoParagraphs
  let fresh ← elabOnce twoParagraphs
  let received := ((valueOf after).getD "").splitOn "steps: " |>.drop 1 |>.map (·.take 1 |>.copy)
  logInfo m!"value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}, \
    the piece receives: {received}"

/-
A piece is reused only with the same pieces inside it. When an edit changes which nodes inside an
unchanged piece the selector picks, the messages and the value after the edit are those of a fresh
elaboration.
-/
/--
info: remove Tail: messages true, value true, A apple: true
append Tail: messages true, value true, A apple: true
-/
#test_msgs in
run_cmd do
  let selective (rest : String) :=
    docs s!":::paragraphsAndBudsWhenManyChildren\nA \{bud}[apple].\n{rest}:::\n"
  let mut lines := #[]
  for (what, old, new) in [("remove Tail", selective "\nTail.\n", selective ""),
      ("append Tail", selective "", selective "\nTail.\n")] do
    let (_, after) ← elabEdit old new
    let fresh ← elabOnce new
    let sameValue := (valueOf after).isSome && valueOf after == valueOf fresh
    let apple := ((valueOf after).getD "").contains "Verso.Doc.Inline.code \"apple\""
    lines := lines.push
      s!"{what}: messages {normalized after == normalized fresh}, value {sameValue}, \
        A apple: {apple}"
  logInfo ("\n".intercalate lines.toList)

/-
A piece's syntax, its reference and the last block that the body receives don't have trailing
whitespace. An edit to the whitespace after a piece or before the closing fence doesn't change the
directive's messages or value, in the language server and on the command line.
-/
/--
info: after the piece: messages as fresh: true, value as fresh: true, as on the command line: true
the directive shows: [body: "", trailing: "", reference: ""]
before the closing fence: messages as fresh: true, value as fresh: true, as on the command line: true
the directive shows: [body: "", trailing: "", reference: ""]
-/
#test_msgs in
run_cmd do
  let withSpaces (afterPiece beforeFence : String) :=
    docs s!":::showsTrailingWhitespace\n```seed\nbirch\n```{afterPiece}\n\nLeaves fall.\n\
      {beforeFence}:::\n"
  let mut lines := #[]
  for (what, new) in [("after the piece", withSpaces "  " ""),
      ("before the closing fence", withSpaces "" "\n")] do
    let (_, after) ← elabEdit (withSpaces "" "") new
    let fresh ← elabOnce new
    let shown := ((valueOf after).getD "").splitOn "Verso.Doc.Block.code \"" |>.drop 1 |>.map
      fun s => (s.splitOn "\")")[0]!.replace "\\\"" "\""
    lines := lines.push s!"{what}: messages as fresh: {normalized after == normalized fresh}, \
      value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}, \
      as on the command line: {← sameAsCommandLine after new}\n\
      the directive shows: {shown}"
  logInfo ("\n".intercalate lines.toList)
