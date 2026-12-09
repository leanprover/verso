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
Tests of the limits of extraction that the Users Guide states: a directive with extraction takes the
nodes that it selects inside a nested directive, it elaborates them outside that directive, and it
doesn't select a node with a parse error.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard`.
-/

namespace Verso.Tests.Incremental.Extraction.Limits

open Lean Elab Command
open Verso.Tests.Incremental.Extraction.Orchard

/-- The line of the first occurrence of {name}`part` in {name}`text`. -/
meta def lineOf (text part : String) : Nat :=
  ((FileMap.ofString text).toPosition (text.find part).offset).line

/-- The tallies of the orchards in the value of the document, from the outermost. -/
meta def tallies (messages : Array (Position × String)) : List String :=
  match valueOf messages with
  | some v => (v.splitOn "tally #").drop 1 |>.map (·.takeWhile (· != '"') |>.copy)
  | none => ["no value"]

/-
A directive with extraction inside another one that selects the same nodes has its nodes taken by
the outer one.
-/
/-- info: [[apple, birch], []] -/
#test_msgs in
run_cmd do
  let text := docs "::::orchard\nOaks {fruit}[apple] grow slowly.\n\n\
    :::orchard\n```seed\nbirch\n```\n:::\n::::\n"
  logInfo m!"{tallies (← elabOnce text)}"

/-
A piece inside a nested directive is elaborated outside that directive, so it doesn't see the
directive's setup, which the body's blocks inside it see.
-/
/--
info: the piece: sapling is defined: false
the body: sapling is defined: true
-/
#test_msgs in
run_cmd do
  let text := docs "::::orchard\n:::greenhouse\n```seed\ncheck sapling\n```\n\n\
    Moss {use}[sapling] covers the stones.\n:::\n::::\n"
  let messages ← elabOnce text
  let on (part : String) := messages.findSome? fun (p, m) =>
    if p.line == lineOf text part then (m.dropPrefix? "sapling is defined: ").map (·.copy)
    else none
  logInfo m!"the piece: sapling is defined: {(on "```seed").getD "nothing"}\n\
    the body: sapling is defined: {(on "Moss").getD "nothing"}"

/-
A node with a parse error isn't extracted, so it stays in the body. Here the role's closing bracket
is missing.
-/
/-- info: tally: [[apple]], parse error reported: true -/
#test_msgs in
run_cmd do
  let text := docs ":::orchard\nOaks {fruit}[apple] grow slowly.\n\n\
    Moss {fruit}[pear covers.\n:::\n"
  let messages ← elabOnce text
  logInfo m!"tally: {tallies messages}, parse error reported: \
    {messages.any fun (p, _) => p.line == lineOf text "Moss"}"
