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
Tests of a directive that discards its children's changes to the environment, which it declares
with {lit}`withoutModifyingEnv`. Its children at every depth don't have chunks, and their terms are
in the definition of the top-level block that contains the directive.

A failure means that a chunk of children is discarded with the environment while the document
refers to it, or that the directive keeps a change of its children. The tests elaborate
{lit}`#docs` documents with Lean's incremental processing of commands under the options of the
language server.
-/

namespace Verso.Tests.Incremental.ChildDefinitions.DiscardedEnvironment

open Lean Elab Command Language
open Verso.Tests.Incremental.ChildDefinitions
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)

/-
The children of the directive `discarded` don't have chunks at any depth, and the constant that
a child defines is missing after the directive. This is also the case when a child throws an
exception.
-/
/--
info: chunks of the children: 0, oak is defined after the directive: false, document defined: true
with a child that throws: chunks of the children: 0, oak is defined after the directive: false, document defined: true
-/
#test_msgs in
run_cmd do
  let list := String.join <| (List.range 70).map fun i => s!"* Leaf {i}.\n\n"
  let directive (last : String) :=
    s!":::discarded\nOaks grow near \{define}[oak] trees.\n\n{paragraphs 70}{list}{last}:::\n\n\
      Moss covers \{use}[oak] the stones.\n"
  let mut lines := #[]
  let throwing := "Leaves {throwPostponementException}[] fall.\n"
  for (name, last) in [("", ""), ("with a child that throws: ", throwing)] do
    let st ← elabDocs (directive last)
    let oak := (← messagesOf st).filterMap
      (·.dropPrefix? "oak is defined: " |>.map (·.toString))
    let documentDefined ← try discard (rootPart st); pure true catch _ => pure false
    -- The two top-level blocks have a definition each.
    lines := lines.push s!"{name}chunks of the children: {(definitionsOf st).size - 2}, \
      oak is defined after the directive: {", ".intercalate oak.toList}, \
      document defined: {documentDefined}"
  logInfo ("\n".intercalate lines.toList)

/-
The children of a directive without the attribute `incremental` that discards their changes to the
environment don't have chunks, and the document is defined at every number of list items.
-/
/--
info: 63 items: chunks: 0, document defined: true, messages: #[]
64 items: chunks: 0, document defined: true, messages: #[]
65 items: chunks: 0, document defined: true, messages: #[]
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 65] do
    let items := String.join <| (List.range n).map fun i => s!"* Leaf {i}.\n\n"
    let st ← elabDocs s!":::discardsEnvironmentWithoutIncremental\n{items}:::\n"
    let documentDefined ← try discard (rootPart st); pure true catch _ => pure false
    lines := lines.push s!"{n} items: chunks: {(definitionsOf st).size - 1}, \
      document defined: {documentDefined}, messages: {← messagesOf st}"
  logInfo ("\n".intercalate lines.toList)

/-
After an edit that changes whether a directive discards its children's changes to the environment,
the messages and the document's value equal those of a fresh elaboration. The directive
`discardedAtSixtyFour` discards them with exactly 64 children, and the edit adds or removes a 65th.
-/
/--
info: 64 to 65 children: messages as fresh: true, value as fresh: true
65 to 64 children: messages as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let directive (n : Nat) := s!":::discardedAtSixtyFour\n{paragraphs n}:::\n"
  let mut lines := #[]
  for (old, new) in [(64, 65), (65, 64)] do
    let before ← elabDocs (directive old)
    let after ← elabInput (docs (directive new)) (some before)
    waitForAll (toSnapshotTree after.initialSnap)
    let fresh ← elabDocs (directive new)
    let value (st : IncrementalState) := do
      try partOf st catch ex => return s!"error: {← ex.toMessageData.toString}"
    lines := lines.push s!"{old} to {new} children: \
      messages as fresh: {(← messagesOf after) == (← messagesOf fresh)}, \
      value as fresh: {(← value after) == (← value fresh)}"
  logInfo ("\n".intercalate lines.toList)
