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
meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Children.Reuse
public meta import VersoTests.Incremental.RejectingCandidatesRuns

set_option doc.verso true

/-!
Tests of candidates that change the elaboration's state and then reject their syntax. A failure
means that such a change is visible to the candidates after it or in the document's messages, or
that an edit near such a candidate gives other messages than a fresh elaboration or stops the reuse
of children.

Each kind of site that tries candidates in order has a candidate in this module that changes the
state when its syntax contains a certain word, and then rejects the syntax.
-/

namespace Verso.Tests.Incremental.RejectingCandidates

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt sameStamp withoutTimes)

/--
Records {name}`site` in {name}`rejectingCandidateRuns`, adds the definition
{lit}`definitionOfRejectingCandidate`, logs a message, and adds the universe level name
{lit}`levelOfRejectingCandidate` and a use of the link {lit}`linkOfRejectingCandidate`.
-/
meta def addDefinitionMessageLevelNameAndLinkUse (site : String) : DocElabM Unit := do
  rejectingCandidateRuns.modify (·.push site)
  unless (← getEnv).contains `definitionOfRejectingCandidate do
    addDecl <| .defnDecl {
      name := `definitionOfRejectingCandidate, levelParams := [], type := mkConst ``Nat
      value := mkNatLit 0, hints := .abbrev, safety := .safe }
  logInfo m!"logged by a rejecting candidate"
  Term.setLevelNames ((← Term.getLevelNames) ++ [`levelOfRejectingCandidate])
  modifyThe DocElabM.State fun s =>
    { s with linkRefs := s.linkRefs.insert "linkOfRejectingCandidate" {} }

/-- Whether the syntax {name}`stx` contains the text {name}`word`. -/
meta def mentions (stx : Syntax) (word : String) : Bool :=
  (stx.reprint.getD "").contains word

/--
Changes the state with {name}`addDefinitionMessageLevelNameAndLinkUse` and adds a use of the
footnote {lit}`footnoteOfRejectingCandidate` for a top-level paragraph that contains "Partly", and
then rejects every paragraph.
-/
@[part_command Lean.Doc.Parser.Block.para]
public meta def changeStateThenRejectPartCommand : PartCommand
  | v => do
    if mentions v.stx.raw "Partly" then
      addDefinitionMessageLevelNameAndLinkUse "part command"
      modifyThe PartElabM.State fun s =>
        { s with footnoteUses := s.footnoteUses.insert "footnoteOfRejectingCandidate" #[] }
    throwUnsupportedSyntax

/--
Changes the state with {name}`addDefinitionMessageLevelNameAndLinkUse` for a paragraph that contains
"Blocky", and then rejects every paragraph.
-/
@[block_expander Lean.Doc.Parser.Block.para]
public meta def changeStateThenRejectParagraph : BlockExpander
  | v => do
    if mentions v.stx.raw "Blocky" then addDefinitionMessageLevelNameAndLinkUse "block"
    throwUnsupportedSyntax

/--
Changes the state with {name}`addDefinitionMessageLevelNameAndLinkUse` for a list that contains
"Listed", and then rejects every list.
-/
@[block_expander Lean.Doc.Parser.Block.ul]
public meta def changeStateThenRejectList : BlockExpander
  | v => do
    if mentions v.stx.raw "Listed" then addDefinitionMessageLevelNameAndLinkUse "list"
    throwUnsupportedSyntax

/--
Changes the state with {name}`addDefinitionMessageLevelNameAndLinkUse` for an emphasis that contains
"slanted", and then rejects every emphasis.
-/
@[inline_expander Lean.Doc.Parser.Inline.emph]
public meta def changeStateThenRejectEmphasis : InlineExpander
  | v => do
    if mentions v.stx.raw "slanted" then addDefinitionMessageLevelNameAndLinkUse "inline"
    throwUnsupportedSyntax

/--
Logs which changes made by {name}`addDefinitionMessageLevelNameAndLinkUse` and
{name}`changeStateThenRejectPartCommand` are present, and returns an empty inline.
-/
meta def logChangesOfRejectingCandidatesAsInline : DocElabM Term := do
  let present := [
    ("definition", (← getEnv).contains `definitionOfRejectingCandidate),
    ("level name", (← Term.getLevelNames).contains `levelOfRejectingCandidate),
    ("link use", (← getThe DocElabM.State).linkRefs.contains "linkOfRejectingCandidate"),
    ("footnote use",
      (← readThe PartElabM.State).footnoteUses.contains "footnoteOfRejectingCandidate")]
  logInfo m!"changes present: {present.filterMap fun (n, p) => if p then some n else none}"
  ``(Verso.Doc.Inline.concat #[])

/-- Elaborates with {name}`logChangesOfRejectingCandidatesAsInline`. -/
@[role]
public meta def logChangesOfRejectingCandidates : RoleExpanderOf Unit
  | (), _ => logChangesOfRejectingCandidatesAsInline

/--
Changes the state with {name}`addDefinitionMessageLevelNameAndLinkUse`, and then rejects every use
of the role.
-/
@[role]
public meta def changeStateThenRejectRole : RoleExpanderOf Unit
  | (), _ => do
    addDefinitionMessageLevelNameAndLinkUse "role"
    throwUnsupportedSyntax

/--
The candidate of the role {name}`changeStateThenRejectRole` after the one that rejects every use. It
elaborates with {name}`logChangesOfRejectingCandidatesAsInline`.
-/
@[role changeStateThenRejectRole]
public meta def logChangesAfterRejectedRole : RoleExpanderOf Unit
  | (), _ => logChangesOfRejectingCandidatesAsInline

/-- A {lit}`#docs` document with the given blocks, which can use the roles of this module. -/
meta def docs (blocks : String) : String :=
  s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.RejectingCandidates\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{blocks}:::::::\n"

/-
At each kind of site where candidates are tried in order, the changes made by a candidate that then
rejects its syntax aren't present for the next candidate, and its logged message isn't reported.
-/
/--
info: part command: ran [part command], changes present: [], message reported: false
block: ran [block], changes present: [], message reported: false
inline: ran [inline], changes present: [], message reported: false
role: ran [role], changes present: [], message reported: false
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (site, body) in [
      ("part command", "Partly {logChangesOfRejectingCandidates}[] cloudy.\n"),
      ("block", "* Blocky {logChangesOfRejectingCandidates}[] stones.\n"),
      ("inline", "Moss grows _slanted {logChangesOfRejectingCandidates}[]_.\n"),
      ("role", "Moss grows {changeStateThenRejectRole}[].\n")] do
    rejectingCandidateRuns.set #[]
    let st ← elabInput (docs body) none
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    let messages ← reportedAt tree
    let changes := messages.filterMap fun (_, m) =>
      if m.startsWith "changes present" then some m else none
    let logged := messages.any (·.2.contains "logged by a rejecting candidate")
    lines := lines.push s!"{site}: ran {(← rejectingCandidateRuns.get).toList}, \
      {", ".intercalate changes.toList}, message reported: {logged}"
  logInfo m!"{"\n".intercalate lines.toList}"

/-
After an edit in a list that a candidate changes the state for and then rejects, the messages and
the document's value equal those of a fresh elaboration.
-/
/-- info: same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let items (third : String) := docs s!"* Listed oaks \{stamp}[] grow.\n\n\
    * Moss \{logChangesOfRejectingCandidates}[] covers the stones.\n\n* Leaves fall {third}.\n" ++
    "\n#eval trees.toPart\n"
  let before ← elabInput (items "in October") none
  waitForAll (toSnapshotTree before.initialSnap)
  let after ← elabInput (items "in the fall") (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  let fresh ← elabInput (items "in the fall") none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  logInfo m!"same as a fresh elaboration: \
    {withoutTimes (← reportedAt afterTree) == withoutTimes (← reportedAt freshTree)}"

/-
After an edit in a list's third item, the first item is reused when a candidate before the built-in
one rejects the list, whether or not it changed the state before it rejected the list.
-/
/--
info: changed the state: first item reused true
didn't change the state: first item reused true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (label, first) in
      [("changed the state", "Listed oaks"), ("didn't change the state", "Oaks")] do
    let items (third : String) := docs s!"* {first} grow \{stamp}[] slowly.\n\n\
      * Moss covers the stones.\n\n* Leaves fall {third}.\n"
    let old := items "in October"
    let new := items "in the fall"
    let before ← elabInput old none
    let beforeTree := toSnapshotTree before.initialSnap
    waitForAll beforeTree
    let after ← elabInput new (some before)
    let afterTree := toSnapshotTree after.initialSnap
    waitForAll afterTree
    let reused := sameStamp (← reportedAt beforeTree) (← reportedAt afterTree) old new first
    lines := lines.push s!"{label}: first item reused {reused}"
  logInfo m!"{"\n".intercalate lines.toList}"
