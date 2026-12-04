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
public meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Progress
public meta import VersoTests.Incremental.Children.ReuseWatch

set_option doc.verso true

/-!
Tests of the reuse of the children of lists, description lists, block quotes, and items of lists and
description lists after an edit in the language server. A failure means that a reused child loses
something left by its elaboration, such as an error, the information for a hover, a definition or a
use of a link. It can also mean that a child is reused although the marker or the term of the item
that contains it changed, that the old version's work in a later child goes on after an edit, or
that the latest snapshots keep earlier versions of an edited child.

The tests elaborate {lit}`#docs` documents with Lean's incremental processing of commands under the
options of the language server. A child whose {lit}`stamp` role logs the same time before and after
an edit was reused.
-/

namespace Verso.Tests.Incremental.Children.Reuse

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Progress (pausePromises)
open Verso.Tests.Incremental.Promises (waitInTime)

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
Elaborates {name}`text` with the old snapshots {name}`old?` and the trace class
{lit}`Elab.Verso.blocks`. Returns the state and the messages that the snapshots report.
-/
meta def elabStep (text : String) (old? : Option IncrementalState) :
    CommandElabM (IncrementalState × Array (Position × String)) := do
  let st ← elabInputWith ((← serverOptions).setBool `trace.Elab.Verso.blocks true) text old?
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return (st, ← reportedAt tree)

/--
Elaborates {name}`normal`, then {name}`broken`, then {name}`normal` again, each with the snapshots
of the elaboration before it. Reports whether error recovery gave a top-level block of
{name}`broken` as a null node. Also reports whether the children on the lines of {name}`parts` were
reused when the parse error appeared and when it disappeared.
-/
public meta def acrossRecovery (normal broken : String) (parts : List String) :
    CommandElabM String := do
  let (st0, m0) ← elabStep normal none
  let (st1, m1) ← elabStep broken (some st0)
  let (_, m2) ← elabStep normal (some st1)
  let recovered := m1.any fun (_, m) =>
    (Verso.Doc.Concrete.ReuseMeasure.blockElabOutline? m).any (·.recovered)
  let reused (before after : Array (Position × String)) (old new : String) :=
    parts.all (sameStamp before after old new ·)
  return s!"recovered {recovered}, reused when the error appears {reused m0 m1 normal broken}, \
    when it disappears {reused m1 m2 broken normal}"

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
  s!"open Verso.Tests.Incremental.Children.Reuse\n\n\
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
An item of a list that is reused after an edit in a later item still reports its error, and the
language server still finds information for a hover in it.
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
when the document is finished.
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
A change to a list item outside its children elaborates the item's children again and reuses the
items before it. The changes are to the marker of an ordered list's item, at the same length, and
to the term of a description list's item.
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
snapshot tree, and so do the children that start and finish the document. A block quote, a list and
a list item have two.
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
  -- The first child starts the document, the block quote is the second and the list the third.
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
public meta def throwPostponementException : RoleExpanderOf Unit
  | (), _ => throwPostpone

/--
Resolves the first promise of {name}`untilCancelledPromises`, runs until its elaboration is
cancelled or a minute has passed, and resolves the second promise when it was cancelled. It
elaborates to an empty inline.
-/
@[role]
public meta def untilCancelled : RoleExpanderOf Unit
  | (), _ => do
    if let some (started, stopped) ← untilCancelledPromises.get then
      if let some tk := (← readThe Core.Context).cancelTk? then
        started.resolve ()
        let start ← IO.monoMsNow
        while !(← tk.isSet) && (← IO.monoMsNow) - start < 60000 do
          IO.sleep 1
        if ← tk.isSet then stopped.resolve ()
    ``(Verso.Doc.Inline.concat #[])

/--
Elaborates {name}`old` until its {lit}`untilCancelled` role runs, and then {name}`new` with the
snapshots of {name}`old` until the {lit}`pauseHere` role of {lit}`VersoTests.Incremental.Progress`
pauses the new version. Returns whether the running role stopped within a minute while the new
version was paused.
-/
meta def stoppedWhilePaused (old new : String) : CommandElabM Bool := do
  let started ← IO.Promise.new
  let stopped ← IO.Promise.new
  let paused ← IO.Promise.new
  let resume ← IO.Promise.new
  untilCancelledPromises.set (some (started, stopped))
  try
    let state := Command.mkState (← getEnv) {} (← serverOptions)
    let ictx := Parser.mkInputContext old "Input.lean"
    let first ← waitInTime (← Language.Lean.processCommands ictx {} state)
    discard <| waitInTime started.result? "the running role"
    untilCancelledPromises.set none
    pausePromises.set (some (paused, resume))
    let first' ← waitInTime
      (← Language.Lean.processCommands (Parser.mkInputContext new "Input.lean") {} state
        (some (ictx, first)))
    discard <| waitInTime paused.result? "the pause"
    try discard <| waitInTime stopped.result? "the cancellation" catch _ => pure ()
    let stoppedWhilePaused ← stopped.isResolved
    resume.resolve ()
    waitForAll (toSnapshotTree first)
    waitForAll (toSnapshotTree first')
    return stoppedWhilePaused
  finally
    resume.resolve ()
    untilCancelledPromises.set none
    pausePromises.set none

/-
An edit in an item of a list stops the old version's work in a later item before the new version
reaches it. The new version is paused in the edited first item while the old version's second
item runs.
-/
/-- info: the second item stopped: true -/
#test_msgs in
run_cmd do
  let items (first : String) :=
    s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Progress\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n\
    * Oaks {first} slowly.\n\n* Moss \{untilCancelled}[] covers the stones.\n:::::::\n"
  logInfo m!"the second item stopped: \
    {← stoppedWhilePaused (items "grow") (items "{pauseHere}[] grow")}"

/--
Adds the definition {lit}`markerOfRejectedListExpander` to the environment for a list whose text
contains "marker", and then rejects every list.
-/
@[block_expander Lean.Doc.Parser.Block.ul]
public meta def addMarkerDefinitionThenRejectList : BlockExpander
  | .ul v => do
    if (v.stx.raw.reprint.getD "").contains "marker" then
      unless (← getEnv).contains `markerOfRejectedListExpander do
        addDecl <| .defnDecl {
          name := `markerOfRejectedListExpander, levelParams := [], type := mkConst ``Nat
          value := mkNatLit 0, hints := .abbrev, safety := .safe }
    throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-
After an edit in the second item of a list, an expander that changed the environment before it
rejected the list keeps its change, although the list's first item is unchanged.
-/
/--
info: after the edit: [markerOfRejectedListExpander : Nat]
fresh: [markerOfRejectedListExpander : Nat]
-/
#test_msgs in
run_cmd withoutModifyingEnv do
  let input (second : String) :=
    docs s!"* Oaks grow.\n\n* Moss {second}.\n" ++ "\n#check markerOfRejectedListExpander\n"
  let (_, after, fresh) ← elabEditAndFresh (input "spreads") (input "leaves a marker")
  let checked (ms : Array (Position × String)) :=
    ms.filterMap fun (_, m) => if m.contains "markerOfRejectedListExpander" then some m else none
  logInfo m!"after the edit: {checked after}\nfresh: {checked fresh}"

/-- Logs an error and elaborates to an empty inline. -/
@[role]
public meta def logAnError : RoleExpanderOf Unit
  | (), _ => do
    logError "an error"
    ``(Verso.Doc.Inline.concat #[])

/--
Logs the number of messages in the message log, whether it has errors, and the value of
{name}`PartElabM.State.blockHasMissing`, and elaborates to an empty inline.
-/
@[role]
public meta def logMessageCountErrorsAndBlockHasMissing : RoleExpanderOf Unit
  | (), _ => do
    let log ← Core.getMessageLog
    logInfo m!"messages: {log.reportedPlusUnreported.size}, errors: {log.hasErrors}, \
      blockHasMissing: {(← readThe PartElabM.State).blockHasMissing}"
    ``(Verso.Doc.Inline.concat #[])

/-- Logs an error for a list whose text contains "shattered", and then rejects every list. -/
@[block_expander Lean.Doc.Parser.Block.ul]
public meta def logErrorForShatteredListThenRejectList : BlockExpander
  | .ul v => do
    if (v.stx.raw.reprint.getD "").contains "shattered" then logError "the list is shattered"
    throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-
After an edit in a later item of a list, an item observes the message log and
{name}`PartElabM.State.blockHasMissing` as in a fresh elaboration. The second item observes them
after the reused first item logged an error, and after an expander that rejected the list logged an
error or the last item gained a parse error.
-/
/--
info: second item edited: messages: 1, errors: true, blockHasMissing: false; same as fresh: true
rejecting expander logged: messages: 2, errors: true, blockHasMissing: false; same as fresh: true
parse error in the last item: messages: 1, errors: true, blockHasMissing: false; same as fresh: true
-/
#test_msgs in
run_cmd do
  let items (second third : String) := docs s!"* Oaks \{logAnError}[] grow.\n\n\
    * Moss \{logMessageCountErrorsAndBlockHasMissing}[] {second}.\n\n* Ferns {third}\n"
  let old := items "spreads" "uncurl."
  let mut lines := #[]
  for (label, new) in [("second item edited", items "spreads slowly" "uncurl."),
      ("rejecting expander logged", items "spreads" "are shattered."),
      ("parse error in the last item", items "spreads" "uncurl *slowly.")] do
    let (_, after, fresh) ← elabEditAndFresh old new
    let observed := after.filterMap fun (_, m) => if m.startsWith "messages:" then some m else none
    lines := lines.push s!"{label}: {", ".intercalate observed.toList}; \
      same as fresh: {withoutTimes after == withoutTimes fresh}"
  logInfo m!"{"\n".intercalate lines.toList}"

/-- Prints a line to standard output and elaborates to an empty inline. -/
@[role]
public meta def printALine : RoleExpanderOf Unit
  | (), _ => do
    IO.println "a printed line"
    ``(Verso.Doc.Inline.concat #[])

/-
After an edit in the second item of a list, the line printed in the first item, which is reused, is
a message at the first item, as in a fresh elaboration.
-/
/--
info: after the edit: [(5:2, a printed line)]
fresh: [(5:2, a printed line)]
-/
#test_msgs in
run_cmd do
  let items (second : String) := docs s!"* Oaks \{printALine}[] grow.\n\n* Moss {second}.\n"
  let (_, after, fresh) ← elabEditAndFresh (items "spreads") (items "spreads slowly")
  let describe (ms : Array (Position × String)) :=
    ms.map fun (p, m) => s!"({p.line}:{p.column}, {m.trimAscii})"
  logInfo m!"after the edit: {describe after}\nfresh: {describe fresh}"

/--
Logs the trailing whitespace of the syntax of a paragraph that starts with "Trailing", and then
rejects every paragraph.
-/
@[block_expander Lean.Doc.Parser.Block.para]
public meta def logTrailingWhitespaceOfParagraph : BlockExpander
  | v => do
    if (v.stx.raw.reprint.getD "").trimAscii.startsWith "Trailing" then
      logInfo m!"{repr (v.stx.raw.getTrailing?.map (·.toString))}"
    throwUnsupportedSyntax

/-
An expander of the paragraphs in the items of a list observes the same syntax, trailing whitespace
included, with and without snapshots of the children.
-/
/--
info: with snapshots: [(5, some ""), (7, some "")]
without snapshots: [(5, some ""), (7, some "")]
-/
#test_msgs in
run_cmd do
  let input := docs "* Trailing oaks.\n\n  Trailing moss.\n\n* Ferns.\n"
  let trailing (st : IncrementalState) : CommandElabM (Array (Nat × String)) := do
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    return (← reportedAt tree).filterMap fun (p, m) =>
      if m.startsWith "some" then some (p.line, m) else none
  let withSnapshots ← trailing (← elabInput input none)
  let cmdline := (← serverOptions).setBool `internal.cmdlineSnapshots true
  let withoutSnapshots ← trailing (← elabInputWith cmdline input none)
  logInfo m!"with snapshots: {withSnapshots}\nwithout snapshots: {withoutSnapshots}"

/-- An info tree value that holds a promise, which is dropped once nothing keeps the info tree. -/
meta structure PromiseInInfoTree where
  promise : IO.Promise Unit
deriving TypeName

/--
Pushes an info leaf that holds a new promise, adds the promise's result to
{name}`resultsOfPromisesInInfoTrees`, and elaborates to an empty inline.
-/
@[role]
public meta def pushInfoWithWatchedPromise : RoleExpanderOf Unit
  | (), _ => do
    let promise ← IO.Promise.new
    resultsOfPromisesInInfoTrees.modify (·.push promise.result?)
    pushInfoLeaf <| .ofCustomInfo
      { stx := ← getRef, value := Dynamic.mk ({ promise } : PromiseInInfoTree) }
    ``(Verso.Doc.Inline.concat #[])

/-
After several edits of the same item of a list, the latest snapshots keep the info trees of only
the latest version of the item.
-/
/--
info: versions of the item whose info trees are kept: 1, latest state has the #docs command: true
-/
#test_msgs in
run_cmd do
  resultsOfPromisesInInfoTrees.set #[]
  let items (last : String) :=
    docs s!"* Oaks grow.\n\n* Moss \{pushInfoWithWatchedPromise}[] spreads {last}.\n"
  let mut st ← elabInput (items "slowly") none
  waitForAll (toSnapshotTree st.initialSnap)
  for i in [0:4] do
    let next ← elabInput (items s!"slowly {i}") (some st)
    waitForAll (toSnapshotTree next.initialSnap)
    st := next
  -- A promise's result finishes when the last reference to the promise is released.
  let kept : IO Nat := return (← (← resultsOfPromisesInInfoTrees.get).filterM
    fun t => return !(← IO.hasFinished t)).size
  let start ← IO.monoMsNow
  while (← kept) > 1 && (← IO.monoMsNow) - start < 5000 do
    IO.sleep 10
  -- The latest state is used here, so that it is kept while the results are read.
  logInfo m!"versions of the item whose info trees are kept: {← kept}, \
    latest state has the #docs command: {(docsCommand st).isSome}"
  resultsOfPromisesInInfoTrees.set #[]
