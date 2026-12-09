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
Tests of the errors of a directive with extraction: in a piece of extracted syntax, in a piece's
term, in a step, and in the selector.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard`.
-/

namespace Verso.Tests.Incremental.Extraction.Errors

open Lean Elab Command
open Verso.Tests.Incremental.Extraction.Orchard

/-- The line of the first occurrence of {name}`part` in {name}`text`. -/
meta def lineOf (text part : String) : Nat :=
  ((FileMap.ofString text).toPosition (text.find part).offset).line

/-- Whether a message on the line of {name}`part` in {name}`text` contains {name}`what`. -/
meta def reportedOn (messages : Array (Position × String)) (text part what : String) : Bool :=
  messages.any fun (p, m) => p.line == lineOf text part && m.contains what

/-- An orchard whose code block between {lit}`apple` and {lit}`pear` has the label {name}`label`. -/
meta def withSeed (label : String) (args := "") : String :=
  docs s!":::orchard {args}\nOaks \{fruit}[apple] grow slowly.\n\n```seed\n{label}\n```\n\n\
    Moss \{fruit}[pear] covers the stones.\n:::\n"

/-
A piece whose elaboration throws is reported at its place, and its term is empty. The state is set
back to the state before it, so the next piece doesn't see it.
-/
/--
info: reported at the piece: true
pear sees [apple]
value has the piece: false, value has the pieces around it: true
-/
#test_msgs in
run_cmd do
  let text := withSeed "fail-birch"
  let messages ← elabOnce text
  let some value := valueOf messages | logInfo "no value"
  logInfo m!"reported at the piece: \
      {reportedOn messages text "```seed" "the seed fail-birch fails"}\n\
    pear sees {(seenBy messages "pear").getD "nothing"}\n\
    value has the piece: {value.contains "fail-birch"}, \
    value has the pieces around it: {value.contains "\"apple\"" && value.contains "\"pear\""}"

/-
A piece whose term doesn't elaborate is reported at its place, after the steps have run, and its
term is empty.
-/
/--
info: reported at the piece: true
after the last step: true
value has the piece: false, value has the pieces around it: true
-/
#test_msgs in
run_cmd do
  let text := withSeed "bad-birch" (args := "(first := 0) -tally")
  let messages ← elabOnce text
  let some value := valueOf messages | logInfo "no value"
  let error? := messages.findIdx? fun (p, m) => p.line == lineOf text "```seed" && m.contains "Nat"
  let step? := messages.findIdx? (·.2.startsWith "first step stamped")
  let afterStep : Bool := match error?, step? with
    | some e, some s => s < e
    | _, _ => false
  logInfo m!"reported at the piece: {error?.isSome}\n\
    after the last step: {afterStep}\n\
    value has the piece: {value.contains "bad-birch"}, \
    value has the pieces around it: {value.contains "apple" && value.contains "pear"}"

/-
A step that throws makes the directive empty and is reported at the directive. The pieces after it
in the order don't run.
-/
/--
info: reported at the directive: true
pear ran: false
value has the directive's blocks: false
-/
#test_msgs in
run_cmd do
  let text := withSeed "birch" (args := "(first := 1) +broken")
  let messages ← elabOnce text
  let some value := valueOf messages | logInfo "no value"
  logInfo m!"reported at the directive: \
      {reportedOn messages text ":::orchard" "the first step fails"}\n\
    pear ran: {(seenBy messages "pear").isSome}\n\
    value has the directive's blocks: {value.contains "Oaks"}"

/-
A piece is reported with the error settings of a block at its place, and a step with those of the
directive. A directive with a parse error has its elaboration errors suppressed, so a step's error
in it isn't reported, and an error in a piece without a parse error is.
-/
/-- info: the piece's error: true, the step's error: false -/
#test_msgs in
run_cmd do
  let text := docs ":::orchard (first := 1) +broken\n```seed 2\nfail-birch\n```\n\n\
    Moss {fruit}[pear covers.\n:::\n"
  let messages ← elabOnce text
  logInfo m!"the piece's error: \
      {reportedOn messages text "```seed" "the seed fail-birch fails"}, \
    the step's error: {messages.any (·.2.contains "the first step fails")}"

/-
A body that is itself a directive with extraction is an error at the directive, and the directive is
empty.
-/
/-- info: reported at the directive: true, value has the directive's blocks: false -/
#test_msgs in
run_cmd do
  let text := docs ":::nursery\nOaks {fruit}[apple] grow slowly.\n:::\n"
  let messages ← elabOnce text
  let some value := valueOf messages | logInfo "no value"
  logInfo m!"reported at the directive: \
      {reportedOn messages text ":::nursery" "Incremental.elabChildrenThen"}, \
    value has the directive's blocks: {value.contains "Oaks"}"

/- The selector's messages are discarded. -/
/--
info: the selector's message: false, the node elaborated in the body: true
-/
#test_msgs in
run_cmd do
  let text := docs ":::orchard\nOaks {fruit}[apple] grow slowly.\n\n```thorn\nbirch\n```\n:::\n"
  let messages ← elabOnce text
  logInfo m!"the selector's message: {messages.any (·.2.contains "the selector ran")}, \
    the node elaborated in the body: \
      {reportedOn messages text "thorn" "No registered code block"}"

/--
An orchard whose code block has a term that doesn't elaborate, inside {name}`around`. Its last
paragraph ends with {name}`last`.
-/
meta def badSeed (around : Option String) (last : String) : String :=
  let orchard := s!":::orchard\n```seed\nbad-fig\n```\n\nLeaves fall {last}.\n:::\n"
  docs <| match around with
    | some d => s!"::::{d}\n{orchard}::::\n"
    | none => orchard

/-
The error in a piece's term is reported with the piece's own suppression of errors, whether or not
a later paragraph of the directive has a parse error. The test covers a piece with a definition and
a piece without one inside a directive that discards its children's changes to the environment.
-/
/--
info: with a definition: reported 1 time, after a parse error 1 time
without a definition: reported 1 time, after a parse error 1 time
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (what, around) in [("with a definition", none), ("without a definition", some "cellar")] do
    let count (last : String) : CommandElabM Nat := do
      let text := badSeed around last
      let messages ← elabOnce text
      return (messages.filter fun (p, m) =>
        p.line == lineOf text "```seed" && m.contains "Application type mismatch").size
    lines := lines.push s!"{what}: reported {← count "in October"} time, \
      after a parse error {← count "*in October"} time"
  logInfo ("\n".intercalate lines.toList)
