/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Lean.Language.Lean.Util
meta import Verso
meta import VersoTests.DocsCommandSnapshots

set_option doc.verso true

/-!
Tests of the reuse of the children of lists, description lists, block quotes, and items of lists and
description lists after an edit in the language server. A failure means that a reused child loses
something left by its elaboration, such as an error, the information for a hover, a definition or a
use of a link. It can also mean that a child is reused although the marker or the term of the item
that contains it changed.

The tests elaborate {lit}`#docs` documents with Lean's incremental command loop under the options of
the language server. A child whose {lit}`stamp` role logs the same time before and after an edit was
reused.
-/

namespace Verso.Tests.BlockChildren

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.DocsCommandSnapshots (elabInput waitForAll)

/-- Logs the time at which it is elaborated, in nanoseconds, and elaborates to an empty inline. -/
@[role]
public meta def stamp : RoleExpanderOf Unit
  | (), _ => do
    logInfo m!"stamped at {← IO.monoNanosNow}"
    ``(Verso.Doc.Inline.concat #[])

/-- The messages in the finished snapshots of {name}`t`, each with its line and column. -/
public meta partial def reportedAt (t : SnapshotTree) : IO (Array (Position × String)) := do
  let mut messages ← t.element.diagnostics.msgLog.toArray.mapM fun m =>
    return (m.pos, ← m.data.toString)
  for c in t.children do
    if ← IO.hasFinished c.task then
      messages := messages ++ (← reportedAt c.get)
  return messages

/-- The position of the first occurrence of {name}`part` in {name}`text`. -/
meta def positionOf (text part : String) : Position :=
  (FileMap.ofString text).toPosition (text.find part).offset

/--
The text of the stamp on the line of the first occurrence of {name}`part` in {name}`text`, among the
messages {name}`messages`.
-/
meta def stampOn (messages : Array (Position × String)) (text part : String) : Option String :=
  let line := (positionOf text part).line
  messages.findSome? fun (p, m) =>
    if p.line == line && m.startsWith "stamped at" then some m else none

/--
Whether the stamp on the line of the first occurrence of {name}`part` is the same before and after
an edit, so that the child with that line was reused.
-/
public meta def sameStamp (before after : Array (Position × String)) (old new part : String) :
    Bool :=
  match stampOn before old part, stampOn after new part with
  | some s, some s' => s == s'
  | _, _ => false

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and returns the messages that
the snapshots report after each, with the state after the edit.
-/
meta def elabEdit (old new : String) :
    CommandElabM
      (Array (Position × String) × Array (Position × String) × IncrementalState) := do
  let before ← elabInput old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInput new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree, after)

/-- A {lit}`#docs` document with the given blocks, which can use the roles of this module. -/
public meta def docs (blocks : String) : String :=
  s!"open Verso.Tests.BlockChildren\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{blocks}:::::::\n"

/-- The snapshot of the first {lit}`#docs` command of {name}`st`. -/
public meta def docsCommand (st : IncrementalState) : Option Lean.CommandParsedSnapshot := Id.run do
  let mut snap := st.initialSnap
  repeat
    if snap.stx[0] matches .atom _ "#docs" then return some snap
    match snap.nextCmdSnap? with
    | some next => snap := next.task.get
    | none => break
  return none

/-- Whether {name}`t` has an info node whose range contains {name}`pos`. -/
meta def hasInfoAt (t : InfoTree) (pos : String.Pos.Raw) : Bool :=
  t.foldInfo (init := false) fun _ i acc => acc || i.range?.any (·.contains pos)

/-
An item of a list that is reused after an edit in a later item keeps its error, and the language
server still finds information for a hover in it. The first item's stamp is unchanged.
-/
/--
info: first item reused: true
errors: 1
hover in the first item: true
-/
#test_msgs in
run_cmd do
  let items (third : String) :=
    s!"* Oaks \{nosuchrole}[x] grow \{stamp}[] slowly.\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third}.\n"
  let old := docs (items "in October")
  let new := docs (items "in the fall")
  let (before, after, st) ← elabEdit old new
  let errors := after.filter (·.2.contains "nosuchrole") |>.size
  let stampPos := (new.find "stamp}").offset
  let some cmd := docsCommand st | logInfo "no #docs command"
  -- The language server finds the info tree for a hover in the command's snapshots in this way.
  let hover := (toSnapshotTree cmd.elabSnap |>.findInfoTreeAtPos (FileMap.ofString new) stampPos
    (includeStop := true)).get
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}\n\
    errors: {errors}\n\
    hover in the first item: {hover.any (hasInfoAt · stampPos)}"

/-- Adds a definition of the natural number zero, named by the role's text, to the environment. -/
@[role]
public meta def define : RoleExpanderOf Unit
  | (), inlines => do
    let name := (inlinesToString (← getEnv) (inlines.map (·.raw))).toName
    addDecl <| Declaration.defnDecl {
      name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .abbrev,
      safety := .safe }
    ``(Verso.Doc.Inline.concat #[])

/-- Logs whether the role's text names a constant, and elaborates to an empty inline. -/
@[role]
public meta def use : RoleExpanderOf Unit
  | (), inlines => do
    let name := (inlinesToString (← getEnv) (inlines.map (·.raw))).toName
    logInfo m!"{name} is defined: {(← getEnv).contains name}"
    ``(Verso.Doc.Inline.concat #[])

/-
After an edit in a later item, a reused item's definitions are in the environment.
-/
/--
info: first item reused: true
oak is defined: true
-/
#test_msgs in
run_cmd do
  let items (third : String) :=
    s!"* Oaks \{define}[oak] grow \{stamp}[] slowly.\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third} near \{use}[oak] trees.\n"
  let old := docs (items "in October")
  let new := docs (items "in the fall")
  let (before, after, _) ← elabEdit old new
  let line := (positionOf new "Leaves").line
  let uses := after.filter fun (p, m) => p.line == line && m.startsWith "oak is defined"
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}\n\
    {"\n".intercalate (uses.map (·.2)).toList}"

/-
After an edit in a later item, a reused item's use of a link without a definition is reported once,
by the document's finish.
-/
/--
info: first item reused: true
undefined link errors: 1
-/
#test_msgs in
run_cmd do
  let items (third : String) :=
    s!"* Oaks grow \{stamp}[] [slowly][nowhere].\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third}.\n"
  let old := docs (items "in October")
  let new := docs (items "in the fall")
  let (before, after, _) ← elabEdit old new
  let errors := after.filter (·.2.contains "No definition for link [nowhere]") |>.size
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}\n\
    undefined link errors: {errors}"

/-
A change to the marker of an ordered list's item, at the same length, elaborates the item's
paragraph again. A change to the term of a description list's item elaborates the item's
description again. The items before them are reused.
-/
/--
info: ordered list: first item reused: true, changed item's paragraph reused: false
description list: first item reused: true, changed item's description reused: false
-/
#test_msgs in
run_cmd do
  let ol (marker : String) :=
    docs s!"1. Oaks \{stamp}[] grow.\n\n{marker} Moss \{stamp}[] spreads.\n\n3. Leaves fall.\n"
  let (before, after, _) ← elabEdit (ol "2.") (ol "7.")
  let olResult := s!"first item reused: {sameStamp before after (ol "2.") (ol "7.") "Oaks"}, \
    changed item's paragraph reused: {sameStamp before after (ol "2.") (ol "7.") "Moss"}"
  let dl (term : String) :=
    docs s!": Oak\n\n  It \{stamp}[] grows.\n\n: {term}\n\n  It spreads \{stamp}[] slowly.\n"
  let (before, after, _) ← elabEdit (dl "Moss") (dl "Fern")
  let dlResult := s!"first item reused: {sameStamp before after (dl "Moss") (dl "Fern") "grows"}, \
    changed item's description reused: \
    {sameStamp before after (dl "Moss") (dl "Fern") "spreads"}"
  logInfo m!"ordered list: {olResult}\ndescription list: {dlResult}"

/-
A paragraph, whose kind doesn't have an incremental expander, has one snapshot task in its parent's
snapshot tree, and so do the document's start and finish. A block quote, a list and a list item
have two.
-/
/-- info: document: 6, block quote: 3, list: 6, item: 1 -/
#test_msgs in
run_cmd do
  let text := docs "> Oaks grow.\n\n  Moss spreads.\n\n  Leaves fall.\n\n\
    * Oaks grow.\n\n* Moss spreads.\n\n* Leaves fall.\n"
  let st ← elabInput text none
  waitForAll (toSnapshotTree st.initialSnap)
  let some cmd := docsCommand st | logInfo "no #docs command"
  let some doc := cmd.elabSnap.elabSnap.get.toTyped? Incremental.CommandChildrenSnapshot
    | logInfo "no snapshot of the document's children"
  let children {α} (c? : Option (Incremental.ChildTasks α)) :=
    (c?.bind (·.inner)).bind (·.task.get.toTyped? Incremental.BlockChildrenSnapshot)
  -- The document's start is the first child, the block quote the second and the list the third.
  let some (quote, list) := do pure (← children doc.children[1]?, ← children doc.children[2]?)
    | logInfo "no snapshots of the blocks' children"
  let some item := children list.children[0]? | logInfo "no snapshot of the item's children"
  let count {α} [ToSnapshotTree α] (s : α) := (toSnapshotTree s).children.size
  logInfo m!"document: {count doc}, block quote: {count quote}, list: {count list}, \
    item: {count item}"

/-- The messages of {name}`messages` without the stamps' times, each with its line. -/
public meta def withoutTimes (messages : Array (Position × String)) : Array (Nat × String) :=
  messages.map fun (p, m) => (p.line, if m.startsWith "stamped at" then "stamped" else m)

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and {name}`new` without them.
Returns the messages before and after the edit, and those of the elaboration without snapshots.
-/
meta def elabEditAndFresh (old new : String) :
    CommandElabM
      (Array (Position × String) × Array (Position × String) × Array (Position × String)) := do
  let (before, after, _) ← elabEdit old new
  let fresh ← elabInput new none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  return (before, after, ← reportedAt freshTree)

/--
Adds 120 million heartbeats, more than half of the default heartbeat limit, and then throws Lean's
timeout if the limit is reached.
-/
@[role]
public meta def burn : RoleExpanderOf Unit
  | (), _ => do
    IO.addHeartbeats 120000000
    Core.checkMaxHeartbeats "burn"
    ``(Verso.Doc.Inline.concat #[])

/-
After an edit in a later item, the heartbeats of a reused item count towards the limit of its
top-level block, as in a fresh elaboration. The timeout in the third item is reported once.
-/
/--
info: first item reused: true
timeouts: 1
same as a fresh elaboration: true
-/
#test_msgs in
run_cmd do
  let items (third : String) :=
    s!"* Oaks \{burn}[] grow \{stamp}[] slowly.\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third} \{burn}[].\n"
  let old := docs (items "in October")
  let new := docs (items "in the fall")
  let (before, after, fresh) ← elabEditAndFresh old new
  let timeouts := after.filter (·.2.contains "maximum number of heartbeats") |>.size
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}\n\
    timeouts: {timeouts}\n\
    same as a fresh elaboration: {withoutTimes after == withoutTimes fresh}"

/-- Logs a warning when the message kind {lit}`tests.once` hasn't been logged yet. -/
@[role]
public meta def once : RoleExpanderOf Unit
  | (), _ => do
    if ← logMessageKind `tests.once then logWarning "the first use of a kind of warning"
    ``(Verso.Doc.Inline.concat #[])

/-
After an edit in a later item, a reused item's warning of a kind that is logged once isn't logged
again by the later item, as in a fresh elaboration.
-/
/--
info: first item reused: true
warnings: 1
same as a fresh elaboration: true
-/
#test_msgs in
run_cmd do
  let items (third : String) :=
    s!"* Oaks \{once}[] grow \{stamp}[] slowly.\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third} \{once}[].\n"
  let old := docs (items "in October")
  let new := docs (items "in the fall")
  let (before, after, fresh) ← elabEditAndFresh old new
  let warnings := after.filter (·.2.startsWith "the first use") |>.size
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}\n\
    warnings: {warnings}\n\
    same as a fresh elaboration: {withoutTimes after == withoutTimes fresh}"

/-
An edit of the same length that adds a line between the first two items of a list reuses only the
first item, and the messages are on a fresh elaboration's lines.
-/
/-- info: first item reused: true, stamps reused: 1, same lines: true -/
#test_msgs in
run_cmd do
  -- The texts between the items have the same length, and the second has one more line break.
  let items (gap : String) :=
    s!"* Oaks \{stamp}[] grow slowly.\n{gap}* Moss \{stamp}[] covers the stones.\n"
  let (old, new) := (docs (items "\n \n"), docs (items "\n\n\n"))
  let (before, after, fresh) ← elabEditAndFresh old new
  let reused := after.filter fun (_, m) => m.startsWith "stamped at" && before.any (·.2 == m)
  logInfo m!"first item reused: {sameStamp before after old new "Oaks"}, \
    stamps reused: {reused.size}, same lines: {withoutTimes after == withoutTimes fresh}"

/-- Throws an exception that the elaboration of a block passes on to its container. -/
@[role]
public meta def stall : RoleExpanderOf Unit
  | (), _ => throwPostpone

end Verso.Tests.BlockChildren
