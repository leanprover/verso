/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Verso
meta import VersoTests.Incremental.Children.Reuse
meta import VersoTests.Incremental.Progress
meta import VersoTests.Incremental.Promises

set_option doc.verso true

/-!
Tests of the reuse of a directive's children after a version of the document that was cancelled
before it reached them. A failure means that the next version elaborates children again that it
could reuse from an earlier version. It can also mean that the next version reuses children that
were elaborated with other arguments, or that a snapshot task of a cancelled version never finishes.

Each test elaborates several versions of a text in tasks of their own, each version with the
snapshots of the one before it. A version pauses before the directive's children, or in one of them,
until the next version has cancelled it. A child whose {lit}`stamp` role logs the same time in two versions was
reused.
-/

namespace Verso.Tests.Incremental.Directives.Interrupted

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.Children.Reuse (reportedAt stamp)
open Verso.Tests.Incremental.Progress (pauseHere pausePromises)
open Verso.Tests.Incremental.Promises (waitInTime)

/-- A directive whose value is a paragraph with its string argument, followed by its children. -/
@[directive_expander stand]
public meta def stand : IncrementalDirectiveExpander
  | args, contents => do
    let label ← ArgParse.run (.positional `label .string) args
    return Incremental.elabChildrenThen contents fun xs =>
      ``(Verso.Doc.Block.concat
          (#[Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote label)]] ++ $xs))

/-- The blocks of {name}`text`. -/
meta def parseBlocks (text : String) : CommandElabM (Array Syntax) := do
  let env ← getEnv
  let ictx := Parser.mkInputContext text "<input>"
  let mut s := Parser.mkParserState text
  while s.pos < text.rawEndPos do
    let pos := s.pos
    s := (Doc.Parser.blockFn { recordTrailing := true }).run ictx { env, options := {} }
      (Parser.getTokenTable env) s
    if s.hasError || s.pos ≤ pos then throwError "the text isn't a sequence of blocks"
  return s.stxStack.toSubarray.toArray

/-- The elaboration of a version's blocks, with their terms or the exception. -/
abbrev Run := Task (Except IO.Error (Except Exception (Array Term)))

/--
Starts {name}`Incremental.elabChildrenByPriority` on the blocks {name}`blocks` of the text
{name}`text` with {name}`act` in a task of its own, with a new bundle whose old snapshot is
{name}`old?`. Returns the snapshot of the blocks once it is resolved, and the task.

The blocks are elaborated in the command's environment, namespace and open declarations.
-/
meta def start (text : String) (blocks : Array Syntax) (act : Syntax → DocElabM Term)
    (old? : Option Incremental.BlockChildrenSnapshot := none) :
    CommandElabM (Incremental.BlockChildrenSnapshot × Run) := do
  let new ← IO.Promise.new
  let old? := old?.map fun old => { stx := .missing, val := .finished none (.ofTyped old) }
  let ctx : DocElabContext :=
    { (default : DocElabContext) with snap? := some { old?, new }, candidate? := some `test }
  let coreCtx : Core.Context := {
    fileName := "<test>", fileMap := FileMap.ofString text, currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls }
  let elabBlocks : CoreM (Array Term) :=
    (·.1) <$> (((Incremental.elabChildrenByPriority blocks fun stx _ => act stx).run ctx {}
      default).run').run'
  let run ← IO.asTask (prio := .dedicated) (elabBlocks.run' coreCtx { env := ← getEnv }).toBaseIO
  let some dyn ← waitInTime new.result? | throwError "the snapshot of the blocks wasn't resolved"
  let some snap := dyn.toTyped? Incremental.BlockChildrenSnapshot
    | throwError "the snapshot of the blocks isn't a BlockChildrenSnapshot"
  return (snap, run)

/-- Starts the elaboration of the blocks of {name}`text` with {name}`act`, as {name}`start` does. -/
meta def startText (text : String) (act : Syntax → DocElabM Term)
    (old? : Option Incremental.BlockChildrenSnapshot := none) :
    CommandElabM (Incremental.BlockChildrenSnapshot × Run) := do
  start text (← parseBlocks text) act old?

/-- Elaborates the blocks of {name}`text` and returns their snapshot once they are elaborated. -/
meta def elabText (text : String) : CommandElabM Incremental.BlockChildrenSnapshot := do
  let (snap, run) ← startText text (elabBlock ⟨·⟩)
  discard <| waitInTime run
  return snap

/-- The stamps logged in the snapshots of {name}`s`. -/
meta def stamps (s : Incremental.BlockChildrenSnapshot) : IO (Array String) :=
  return (← reportedAt (toSnapshotTree s)).filterMap fun (_, m) =>
    if m.startsWith "stamped at" then some m else none

/-- The number of children in {name}`after` that are reused from {name}`before`, by their stamps. -/
meta def reusedFrom (before after : Incremental.BlockChildrenSnapshot) : IO Nat := do
  let old ← stamps before
  return (← stamps after).filter old.contains |>.size

/-- Resolves {name}`started` and then waits for {name}`resume`. -/
meta def pauseAt (started resume : IO.Promise Unit) : IO Unit := do
  started.resolve ()
  discard <| waitInTime resume.result?

/--
Elaborates the block {name}`stx` after {name}`before`, and stops if it is cancelled in
{name}`before`. Sets {name}`reached` when it doesn't stop.
-/
meta def elabAfter (before : IO Unit) (reached : IO.Ref Bool) (stx : Syntax) : DocElabM Term := do
  before
  Core.checkInterrupted
  reached.set true
  elabBlock ⟨stx⟩

/--
The directive {lit}`stand` with the argument {name}`label` and three paragraphs, the last of which
ends with {name}`last`.
-/
meta def standText (label last : String) : String :=
  s!":::stand \"{label}\"\nOaks \{stamp}[] grow slowly.\n\nMoss \{stamp}[] covers the stones.\n\n\
    Leaves \{stamp}[] fall {last}.\n:::\n"

/-
After an edit in the last child of a directive, a version that is cancelled before the directive's
children leaves the children of the version before it to the next version. The next version reuses
them only when its directive has the arguments that they were elaborated with.
-/
/--
info: arguments Trees, Trees, Trees: the second version ran children: false, children reused: 2
---
info: arguments Trees, Woods, Trees: the second version ran children: false, children reused: 2
---
info: arguments Trees, Woods, Woods: the second version ran children: false, children reused: 0
-/
#test_msgs in
run_cmd do
  for (label, label') in [("Trees", "Trees"), ("Woods", "Trees"), ("Woods", "Woods")] do
    let v0 ← elabText (standText "Trees" "in October")
    let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
    let ran ← IO.mkRef false
    try
      let (v1, run1) ← startText (standText label "in May") (old? := some v0)
        (elabAfter (pauseAt started resume) ran)
      discard <| waitInTime started.result?
      let (v2, run2) ← startText (standText label' "in June") (old? := some v1) fun stx => do
        reached.resolve ()
        elabBlock ⟨stx⟩
      discard <| waitInTime reached.result?
      resume.resolve ()
      for run in [run1, run2] do discard <| waitInTime run
      logInfo m!"arguments Trees, {label}, {label'}: the second version ran children: \
        {← ran.get}, children reused: {← reusedFrom v0 v2}"
    finally
      resume.resolve ()

/-
A version that is cancelled while it waits to reuse an unchanged directive from the version before
it leaves the children of the version before that one to the next version. The version before it
changed the directive and paused before the directive's children.
-/
/-- info: the second version ran its directive: false, children reused: 2 -/
#test_msgs in
run_cmd do
  let old ← elabText (standText "Trees" "in October")
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  let (ran, ranSecond) := (← IO.mkRef false, ← IO.mkRef false)
  try
    let (v0, run0) ← startText (standText "Trees" "in May") (old? := some old)
      (elabAfter (pauseAt started resume) ran)
    discard <| waitInTime started.result?
    let (v1, run1) ← startText (standText "Trees" "in May") (old? := some v0)
      (elabAfter (pure ()) ranSecond)
    let (v2, run2) ← startText (standText "Trees" "in June") (old? := some v1) fun stx => do
      reached.resolve ()
      elabBlock ⟨stx⟩
    discard <| waitInTime reached.result?
    resume.resolve ()
    for run in [run0, run1, run2] do discard <| waitInTime run
    logInfo m!"the second version ran its directive: {← ranSecond.get}, \
      children reused: {← reusedFrom old v2}"
  finally
    resume.resolve ()

/-- The syntax of an item with the marker {name}`marker` and the blocks {name}`blocks`. -/
meta def itemStx (marker : String) (blocks : Array Syntax) : Syntax :=
  mkNode `item #[mkAtom marker, mkNullNode blocks]

/--
Elaborates an item of {name}`itemStx` as a list elaborates its item, and runs {name}`before` ahead
of each directive in it.
-/
meta def item (before : IO Unit) (stx : Syntax) : DocElabM Term := do
  Incremental.withNarrowedReuse (some ·[0]) stx do
    discard <| Incremental.elabChildrenByPriority stx[1].getArgs fun block _ => do
      if block.isOfKind ``Lean.Doc.Parser.Block.directive then
        before
        Core.checkInterrupted
      elabBlock ⟨block⟩
  return quote stx[0].getAtomVal

/--
Starts the elaboration of two items of {name}`item`: one with a paragraph, and one with the
directive of {name}`standText` with {name}`label` and {name}`last`.
-/
meta def startItems (label last : String) (before : IO Unit)
    (old? : Option Incremental.BlockChildrenSnapshot := none) :
    CommandElabM (Incremental.BlockChildrenSnapshot × Run) := do
  let text := "Ferns {stamp}[] uncurl.\n\n" ++ standText label last
  let blocks ← parseBlocks text
  let (some para, some directive) := (blocks[0]?, blocks[1]?)
    | throwError "the text doesn't have two blocks"
  start text #[itemStx "*" #[para], itemStx "*" #[directive]] (item before) old?

/-
After an edit in the last child of a directive in the second item of a list, a version that is
cancelled before the directive's children leaves the children of the version before it to the next
version. The next version reuses the first item and the directive's first children.
-/
/-- info: children reused: 3 -/
#test_msgs in
run_cmd do
  let (v0, run0) ← startItems "Trees" "in October" (pure ())
  discard <| waitInTime run0
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  try
    let (v1, run1) ← startItems "Trees" "in May" (pauseAt started resume) (old? := some v0)
    discard <| waitInTime started.result?
    let (v2, run2) ← startItems "Trees" "in June" (reached.resolve ()) (old? := some v1)
    discard <| waitInTime reached.result?
    resume.resolve ()
    for run in [run1, run2] do discard <| waitInTime run
    logInfo m!"children reused: {← reusedFrom v0 v2}"
  finally
    resume.resolve ()

/--
The directive {lit}`stand` with a paragraph and a list of two items, the last of which ends with
{name}`last`.
-/
meta def listInStand (last : String) : String :=
  s!":::stand \"Trees\"\nOaks \{stamp}[] grow slowly.\n\n* Moss \{stamp}[] covers the stones.\n\n\
    * Leaves \{stamp}[] fall {last}.\n:::\n"

/-
After an edit in the last item of a list in a directive, a version that is cancelled before the
directive's children leaves the children of the version before it to the next version. The next
version reuses the paragraph before the list and the list's first item.
-/
/-- info: the second version ran children: false, children reused: 2 -/
#test_msgs in
run_cmd do
  let v0 ← elabText (listInStand "in October")
  let (started, resume, reached) := (← IO.Promise.new, ← IO.Promise.new, ← IO.Promise.new)
  let ran ← IO.mkRef false
  try
    let (v1, run1) ← startText (listInStand "in May") (old? := some v0)
      (elabAfter (pauseAt started resume) ran)
    discard <| waitInTime started.result?
    let (v2, run2) ← startText (listInStand "in June") (old? := some v1) fun stx => do
      reached.resolve ()
      elabBlock ⟨stx⟩
    discard <| waitInTime reached.result?
    resume.resolve ()
    for run in [run1, run2] do discard <| waitInTime run
    logInfo m!"the second version ran children: {← ran.get}, \
      children reused: {← reusedFrom v0 v2}"
  finally
    resume.resolve ()

/--
Elaborates {name}`text` with the last child {lit}`in October`, and then three versions with other
last children, each with the snapshot of the version before it. Throws an error when a version's
snapshot tasks haven't finished within a minute after each version has returned.

Each version but the last pauses until the next version pauses in turn, which it does after it has
cancelled the paused version. A version pauses before the directive with {name}`beforeDirective`,
and otherwise in the {lit}`pauseHere` role of {name}`text`.
-/
meta def versionsThatEachInterruptTheOneBeforeFinish (text : String → String)
    (beforeDirective : Bool) : CommandElabM Unit := do
  let v0 ← elabText (text "in October")
  let pairs ← (Array.range 3).mapM fun _ => return (← IO.Promise.new, ← IO.Promise.new)
  let ran ← IO.mkRef false
  try
    let mut snapshots := #[v0]
    let mut runs := #[]
    for (paused, resume) in pairs, i in [0:pairs.size] do
      if i + 1 == pairs.size then resume.resolve ()
      unless beforeDirective do pausePromises.set (some (paused, resume))
      let pause := if beforeDirective then pauseAt paused resume else pure ()
      let (v, run) ← startText (text s!"in month {i}") (elabAfter pause ran)
        (old? := snapshots.back?)
      discard <| waitInTime paused.result? s!"the pause of version {i}"
      if i > 0 then
        if let some (_, previous) := pairs[i - 1]? then previous.resolve ()
      snapshots := snapshots.push v
      runs := runs.push run
    for run in runs do discard <| waitInTime run
    for s in snapshots do
      discard <| waitInTime (← (toSnapshotTree s).waitAll) "the snapshot tasks of a version"
  finally
    pausePromises.set none
    for (_, resume) in pairs do resume.resolve ()

/-
Every snapshot task of every version finishes when each version of a directive is cancelled by the
next one before the directive's children, in its changed child, or in the child after that.
-/
/-- info: before the children, in the changed child, after the changed child: finished -/
#test_msgs in
run_cmd do
  let inChanged (last : String) := s!":::stand \"Trees\"\nOaks \{stamp}[] grow slowly.\n\n\
    Moss \{stamp}[] covers the stones.\n\nLeaves \{pauseHere}[] fall {last}.\n:::\n"
  let afterChanged (last : String) := s!":::stand \"Trees\"\nOaks \{stamp}[] grow slowly.\n\n\
    Leaves \{stamp}[] fall {last}.\n\nFerns \{pauseHere}[] uncurl.\n:::\n"
  versionsThatEachInterruptTheOneBeforeFinish (standText "Trees") (beforeDirective := true)
  versionsThatEachInterruptTheOneBeforeFinish inChanged (beforeDirective := false)
  versionsThatEachInterruptTheOneBeforeFinish afterChanged (beforeDirective := false)
  logInfo "before the children, in the changed child, after the changed child: finished"
