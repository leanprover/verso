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
meta import VersoTests.Incremental.InfoTrees

set_option doc.verso true

/-!
Tests of the definitions that a directive with extraction makes for the results of its steps and the
terms of its pieces of extracted syntax, and of the terms that bind the steps' results and take the
place of references to the pieces inside a directive that discards its children's changes to the
environment.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard`.
-/

namespace Verso.Tests.Incremental.Extraction.Definitions

open Lean Elab Command
open Verso.Tests.Incremental.Extraction.Orchard
open Verso.Tests.Incremental.ChildDefinitions (definitionsOf rootPart)
open Verso.Tests.Incremental.InfoTrees (finalInfoTrees)

/-- An orchard with two inline pieces, two block pieces and two steps, inside {name}`around`. -/
meta def orchardIn (around : Option String) (last := "in October") (elm := "elm") : String :=
  let orchard := s!":::orchard (first := 1) (second := 0)\nOaks \{fruit 2}[apple] grow slowly.\n\n\
    ```seed 1\nbirch\n```\n\nMoss \{fruit}[pear] covers the stones.\n\n```seed\n{elm}\n```\n\n\
    Leaves \{stamp}[] fall {last}.\n:::\n"
  docs <| match around with
    | some d => s!"::::{d}\n{orchard}::::\n"
    | none => orchard

/--
The numbers of definitions of the document {lit}`trees` after {name}`st` whose values are strings,
functions to inlines, and functions to blocks.
-/
meta def countDefinitions (st : IncrementalState) : String :=
  let defs := definitionsOf st
  let returns (n : Name) (info : ConstantInfo) := match info.type with
    | .forallE _ _ body _ => body.isAppOf n
    | _ => false
  s!"{(defs.filter (·.2.type.isConstOf ``String)).size} of strings, \
    {(defs.filter (returns ``Verso.Doc.Inline ·.2)).size} of inlines, \
    {(defs.filter (returns ``Verso.Doc.Block ·.2)).size} of blocks"

/-
In a top-level block, each step's result and each piece's term is a definition. The top-level block
is a definition of a block too.
-/
/-- info: 2 of strings, 2 of inlines, 3 of blocks -/
#test_msgs in
run_cmd do
  logInfo (countDefinitions (← elabState (orchardIn none)).1)

/-- The block without the concatenations of one block around it. -/
meta partial def unwrapped :
    Verso.Doc.Block Verso.Doc.Genre.none → Verso.Doc.Block Verso.Doc.Genre.none
  | .concat #[b] => unwrapped b
  | b => b

/-- The first block of the document after {name}`st`, without the concatenations around it. -/
meta def firstBlock (st : IncrementalState) : CommandElabM (Option String) := do
  return (← rootPart st).content[0]?.map fun b => toString (repr (unwrapped b))

/-
Inside a directive that discards its children's changes to the environment, the steps' results and
the pieces' terms take the place of the references to them, and the orchard's value is the same.
After an edit in the body that keeps the directive's end in place, the pieces and steps are reused
and the value is that of a fresh elaboration.
-/
/--
info: definitions: 0 of strings, 0 of inlines, 1 of blocks
same value as in a top-level block: true
edit in the body: reused [apple, birch, first step, pear, elm, second step], value as fresh: true
-/
#test_msgs in
run_cmd do
  let (st, _) ← elabState (orchardIn (some "cellar"))
  let (topLevel, _) ← elabState (orchardIn none)
  let edited := orchardIn (some "cellar") (last := "in January")
  let (before, after) ← elabEdit (orchardIn (some "cellar")) edited
  let fresh ← elabOnce edited
  logInfo m!"definitions: {countDefinitions st}\n\
    same value as in a top-level block: \
      {(← firstBlock st).isSome && (← firstBlock st) == (← firstBlock topLevel)}\n\
    edit in the body: reused \
      {reusedAmong before after ["apple", "birch", "first step", "pear", "elm", "second step"]}, \
      value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"

/-
Inside a directive that discards its children's changes to the environment, a piece whose term has
an error is reported once at the piece and is empty, as in a top-level block. The document's value
is the same as in a top-level block.
-/
/-- info: reported at the piece: 1 time, same value as in a top-level block: true -/
#test_msgs in
run_cmd do
  let text := orchardIn (some "cellar") (elm := "bad-elm")
  let (st, messages) ← elabState text
  let (topLevel, _) ← elabState (orchardIn none (elm := "bad-elm"))
  let line := ((FileMap.ofString text).toPosition (text.find "```seed\nbad-elm").offset).line
  let reported := messages.filter (·.2.contains "Application type mismatch")
  let reported := if reported.all (·.1.line == line) then reported.size else 0
  logInfo m!"reported at the piece: {reported} time, same value as in a top-level block: \
    {(← firstBlock st).isSome && (← firstBlock st) == (← firstBlock topLevel)}"

/-
After an edit that changes whether a directive around an orchard discards its children's changes to
the environment, the messages and the document's value equal those of a fresh elaboration. The
directive `selective` discards them when it has more than one child, and the edit appends a
paragraph after the orchard or removes it.
-/
/--
info: paragraph appended: messages as fresh: true, value as fresh: true
paragraph removed: messages as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let selective (more : String) :=
    docs s!"::::selective\n:::orchard\nA \{fruit}[apple].\n:::\n\n{more}::::\n"
  let one := selective ""
  let two := selective "Pears ripen.\n\n"
  let mut lines := #[]
  for (what, old, new) in [("paragraph appended", one, two), ("paragraph removed", two, one)] do
    let (_, after) ← elabEdit old new
    let fresh ← elabOnce new
    lines := lines.push s!"{what}: messages as fresh: {← sameAsCommandLine after new}, \
      value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"
  logInfo ("\n".intercalate lines.toList)

/--
An orchard with a step and two pieces in a {lit}`hedge` that elaborates it {name}`times` times, or
two such orchards in one {lit}`hedge`.
-/
meta def inHedge (times : Nat) (orchards : Nat) : String :=
  let orchard := ":::orchard (first := 1)\nOaks {fruit 2}[apple] grow slowly.\n\n\
    ```seed\nbirch\n```\n:::\n"
  docs s!"::::hedge (times := {times})\n{String.join (List.replicate orchards orchard)}::::\n"

/-
A directive with extraction gets definitions of its own each time that a directive around it
elaborates it, and so does each of two directives with extraction that share a prefix of
definitions.
-/
/--
info: elaborated twice: other messages [], pieces in the value 2
two directives under one prefix: other messages [], pieces in the value 4
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, times, orchards) in [("elaborated twice", 2, 1),
      ("two directives under one prefix", 1, 2)] do
    let (st, messages) ← elabState (inHedge times orchards)
    let others := messages.map (·.2) |>.filter fun m =>
      !(m.contains " stamped at " || m.contains " sees " || m.contains "Verso.Doc.Part.mk")
    let value := toString (repr (← rootPart st))
    let pieces := (value.splitOn "with first step result").length - 1
    lines := lines.push s!"{what}: other messages {others.toList}, pieces in the value {pieces}"
  logInfo ("\n".intercalate lines.toList)

/--
An orchard with a step and two pieces that refer to the step's result, inside {name}`around` after
the blocks {name}`inside`, and after the top-level blocks {name}`before`. The orchard's last block
is the paragraph {name}`last`.
-/
meta def sharedStep (around : Option String) (before := "") (inside := "") (last := "Moss grows.") :
    String :=
  let orchard := s!":::orchard (first := 1)\nOaks \{fruit}[apple] grow.\n\n\
    ```seed\nbirch\n```\n\n{last}\n:::\n"
  docs <| before ++ match around with
    | some d => s!"::::{d}\n{inside}{orchard}::::\n"
    | none => inside ++ orchard

/--
The number of term info nodes in an info tree whose expression is a string literal that begins with
{name}`start`.
-/
meta partial def literalNodes (start : String) : Lean.Elab.InfoTree → Nat
  | .context _ t => literalNodes start t
  | .hole _ => 0
  | .node info children =>
    let here := match info with
      | .ofTermInfo { expr := .lit (.strVal s), .. } => if s.startsWith start then 1 else 0
      | _ => 0
    children.foldl (· + literalNodes start ·) here

/--
The numbers of info nodes in an info tree whose syntax is an identifier for a step's result, with a
canonical position, which hovers and references read, and with a synthetic position at {name}`pos`.
-/
meta partial def stepIdentifierNodes (pos : String.Pos.Raw) : Lean.Elab.InfoTree → Nat × Nat
  | .context _ t => stepIdentifierNodes pos t
  | .hole _ => (0, 0)
  | .node info children =>
    let stx := info.stx
    let step := stx.isIdent && stx.getId.eraseMacroScopes.getRoot == `extractedStep
    let here := if !step then (0, 0)
      else if (stx.getPos? (canonicalOnly := true)).isSome then (1, 0)
      else match stx.getHeadInfo with
        | .synthetic start _ _ => (0, if start == pos then 1 else 0)
        | _ => (0, 0)
    children.foldl (fun (o, s) c => let (o', s') := stepIdentifierNodes pos c; (o + o', s + s'))
      here

/-
Inside a directive that discards its children's changes to the environment, the term of a step that
two pieces refer to is elaborated once, and the command's info tree contains its nodes once. The
identifiers for the step's result have a synthetic position where the directive begins, which hovers
and references don't read. The value is the same as in a top-level block.
-/
/--
info: nodes of the step's result: 1
nodes of the step's identifiers: canonical 0, synthetic at the directive 7
same value as in a top-level block: true
-/
#test_msgs in
run_cmd do
  let text := sharedStep (some "cellar")
  let (st, _) ← elabState text
  let (topLevel, _) ← elabState (sharedStep none)
  let trees := finalInfoTrees st.initialSnap
  let nodes := trees.foldl (· + literalNodes "first step result" ·) 0
  let (canonical, synthetic) := trees.foldl (init := (0, 0)) fun (o, s) t =>
    let (o', s') := stepIdentifierNodes (text.find ":::orchard").offset t
    (o + o', s + s')
  logInfo m!"nodes of the step's result: {nodes}\n\
    nodes of the step's identifiers: canonical {canonical}, \
      synthetic at the directive {synthetic}\n\
    same value as in a top-level block: \
      {(← firstBlock st).isSome && (← firstBlock st) == (← firstBlock topLevel)}"

/-
Inside a directive that discards its children's changes to the environment, the value is that of a
fresh elaboration after an edit in the body that keeps the directive's end in place, which reuses
the pieces and the step, and after edits that move the directive in its top-level block or move its
top-level block.
-/
/--
info: edit in the body: reused [apple, birch, first step], value as fresh: true
block before it: reused [], value as fresh: true
top-level block before it: reused [], value as fresh: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  let old := sharedStep (some "cellar")
  for (what, new) in [
      ("edit in the body", sharedStep (some "cellar") (last := "Moss glows.")),
      ("block before it", sharedStep (some "cellar") (inside := "Shade.\n\n")),
      ("top-level block before it", sharedStep (some "cellar") (before := "Shade.\n\n"))] do
    let (before, after) ← elabEdit old new
    let fresh ← elabOnce new
    lines := lines.push s!"{what}: reused \
      {reusedAmong before after ["apple", "birch", "first step"]}, \
      value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"
  logInfo ("\n".intercalate lines.toList)

/-
Inside a directive that discards its children's changes to the environment, an edit that makes an
extracted role before an extracted block quote an ordinary role, or the reverse, gives the messages
and the value of a fresh elaboration. The block quote is elaborated before the role, and the edit
keeps the block quote's position, so the block quote is reused.
-/
/--
info: extracted to ordinary: messages as fresh: true, value as fresh: true
ordinary to extracted: messages as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let text (role : String) := docs s!"::::cellar\n:::quotesBeforeFruit\nEarly {role}.\n\n\
    > Quoted willow.\n:::\n::::\n"
  let shown (messages : Array (Position × String)) :=
    (messages.map fun (p, m) => s!"{p.line}:{p.column} {m}").qsort (· < ·)
  let (extracted, ordinary) := ("{fruit}[fig]", "{bud}[apple]")
  let mut lines := #[]
  for (what, old, new) in [("extracted to ordinary", extracted, ordinary),
      ("ordinary to extracted", ordinary, extracted)] do
    let (_, after) ← elabEdit (text old) (text new)
    let fresh ← elabOnce (text new)
    lines := lines.push s!"{what}: messages as fresh: {shown after == shown fresh}, \
      value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"
  logInfo ("\n".intercalate lines.toList)

/--
An orchard with a step and {name}`n` paragraphs, each with a piece that refers to the step's result,
inside {name}`around`. The orchard's last block is the paragraph {name}`last`.
-/
meta def manyPieces (around : Option String) (n : Nat) (last := "Moss grows.") : String :=
  let paragraphs := String.join <| (List.range n).map (s!"Tree \{fruit}[f{·}] stands.\n\n")
  let orchard := s!":::orchard (first := 1)\n{paragraphs}{last}\n:::\n"
  docs <| match around with
    | some d => s!"::::{d}\n{orchard}::::\n"
    | none => orchard

/-
Inside a directive that discards its children's changes to the environment, a directive with
extraction with more than 64 children elaborates without other messages than its pieces' and steps'
logs, its value is the same as in a top-level block, and after an edit in its last child the value
is that of a fresh elaboration.
-/
/--
info: other messages: []
same value as in a top-level block: true
after an edit, value as fresh: true
-/
#test_msgs in
run_cmd do
  let old := manyPieces (some "cellar") 70
  let new := manyPieces (some "cellar") 70 (last := "Moss grows thick.")
  let (st, messages) ← elabState old
  let (topLevel, _) ← elabState (manyPieces none 70)
  let (_, after) ← elabEdit old new
  let fresh ← elabOnce new
  let others := messages.map (·.2) |>.filter fun m =>
    !(m.contains " stamped at " || m.contains " sees " || m.contains "Verso.Doc.Part.mk")
  logInfo m!"other messages: {others.toList}\n\
    same value as in a top-level block: \
      {(← firstBlock st).isSome && (← firstBlock st) == (← firstBlock topLevel)}\n\
    after an edit, value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"

/--
The directive {lit}`usesChildrenTimes` with a code block whose term doesn't elaborate, whose body's
term contains the array of its children {name}`uses` times, inside {lit}`cellar`.
-/
meta def badSeedUsed (uses : Nat) : String :=
  docs s!"::::cellar\n:::usesChildrenTimes (uses := {uses})\n```seed\nbad-fig\n```\n\n\
    Leaves fall.\n:::\n::::\n"

/-
Inside a directive that discards its children's changes to the environment, the error of a piece's
term is reported once, whether the body's term refers to the piece zero, one or two times.
-/
/--
info: used 0 times: reported 1 time
used 1 times: reported 1 time
used 2 times: reported 1 time
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for uses in [0, 1, 2] do
    let messages ← elabOnce (badSeedUsed uses)
    let reported := messages.filter (·.2.contains "Application type mismatch")
    lines := lines.push s!"used {uses} times: reported {reported.size} time"
  logInfo ("\n".intercalate lines.toList)

/-
Inside a directive that discards its children's changes to the environment, the term of a piece that
the body's term refers to twice is elaborated once, and the command's info tree contains its nodes
once. The value is that of a fresh elaboration after an edit in the body.
-/
/--
info: nodes of the piece's term: 1
after an edit, value as fresh: true
-/
#test_msgs in
run_cmd do
  let usedTwice (last : String) :=
    docs s!"::::cellar\n:::usesChildrenTimes (uses := 2)\n```seed\nbirch\n```\n\n\
      {last}\n:::\n::::\n"
  let (st, _) ← elabState (usedTwice "Leaves fall.")
  let nodes := (finalInfoTrees st.initialSnap).foldl (· + literalNodes "birch" ·) 0
  let (_, after) ← elabEdit (usedTwice "Leaves fall.") (usedTwice "Leaves fall in October.")
  let fresh ← elabOnce (usedTwice "Leaves fall in October.")
  logInfo m!"nodes of the piece's term: {nodes}\n\
    after an edit, value as fresh: {(valueOf after).isSome && valueOf after == valueOf fresh}"

/-
Two occurrences of the same syntax in the contents of a directive with extraction are an error at
the directive, with a definition for each piece and without definitions.
-/
/--
info: with definitions: [the same syntax occurs twice: true, other messages: 0]
without definitions: [the same syntax occurs twice: true, other messages: 0]
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, around) in [("with definitions", none), ("without definitions", some "cellar")] do
    let directive := ":::usesChildrenTimes +twice\nOaks {fruit}[apple] grow.\n:::\n"
    let text := docs <| match around with
      | some d => s!"::::{d}\n{directive}::::\n"
      | none => directive
    let messages ← elabOnce text
    let others := messages.filter fun (_, m) =>
      !(m.contains " stamped at " || m.contains " sees " || m.contains "Verso.Doc.Part.mk")
    let line := ((FileMap.ofString text).toPosition (text.find ":::usesChildrenTimes").offset).line
    let twice := others.filter fun (p, m) => p.line == line && m.contains "more than once"
    lines := lines.push s!"{what}: [the same syntax occurs twice: {twice.size == 1}, \
      other messages: {others.size - twice.size}]"
  logInfo ("\n".intercalate lines.toList)
