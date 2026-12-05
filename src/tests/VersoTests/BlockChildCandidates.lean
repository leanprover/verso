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
meta import all Verso.Doc.Elab.Monad
meta import VersoTests.DocsCommandSnapshots
meta import VersoTests.BlockChildren

set_option doc.verso true

/-!
Tests of the snapshot bundle of a list with several candidates. A failure means that a candidate
without Lean's attribute {lit}`incremental` reuses children or cancels old children that a later
candidate could reuse, that a candidate reuses the children run by another candidate, or that a
snapshot task is never finished.

This module registers three block expanders for lists, which are tried before the built-in one.
Which of them accepts a list depends on the first word of its first item and the end of its last
item.
-/

namespace Verso.Tests.BlockChildCandidates

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.BlockChildren (reportedAt sameStamp docs)
open Verso.Tests.IncrementalPromises (waitInTime)

/-- Whether the first item of the list {name}`v` starts with the word {name}`word`. -/
meta def firstWordIs (v : Lean.Doc.UnorderedListView) (word : String) : Bool :=
  (v.items[0]?.bind (·.stx.raw.reprint)).any fun s => (s.trimAsciiStart.drop 2).startsWith word

/--
A block expander that isn't incremental.

It accepts the lists whose first item starts with "Moss" and elaborates their items' blocks with
{name}`elabBlock`, and it rejects the other lists. It logs whether it sees a snapshot bundle.
-/
@[block_expander Lean.Doc.Parser.Block.ul]
public meta def plainList : BlockExpander
  | .ul v => do
    unless firstWordIs v "Moss" do throwUnsupportedSyntax
    logInfo m!"the plain list sees a bundle: {(← readThe DocElabContext).snap?.isSome}"
    let genre := (← readThe DocElabContext).genreSyntax
    let items ← v.items.mapM fun i => do
      ``(Verso.Doc.ListItem.mk (α := Verso.Doc.Block $(⟨genre⟩))
          #[$(← i.contents.mapM elabBlock),*])
    ``(Verso.Doc.Block.ul (genre := $(⟨genre⟩)) #[$items,*])
  | _ => throwUnsupportedSyntax

/-- Whether the last item of the list {name}`v` ends with the text {name}`text`. -/
meta def lastItemEndsWith (v : Lean.Doc.UnorderedListView) (text : String) : Bool :=
  (v.items.back?.bind (·.stx.raw.reprint)).any fun s => s.trimAscii.endsWith text

/--
An incremental block expander.

It rejects the lists whose last item doesn't end with "ferns." before it uses the bundle. For the
others, it elaborates each item's blocks with {name}`Incremental.elabChildrenByPriority` and
discards them, so that each item becomes a paragraph with the text "FERN".
-/
@[block_expander Lean.Doc.Parser.Block.ul, incremental]
public meta def fernList : BlockExpander
  | .ul v => do
    unless lastItemEndsWith v "ferns." do throwUnsupportedSyntax
    let genre := (← readThe DocElabContext).genreSyntax
    let items ← Incremental.elabChildrenByPriority (v.items.map (·.stx.raw)) fun item _ => do
      discard <| Incremental.elabChildren (item[1].getArgs.map (⟨·⟩))
      ``(Verso.Doc.ListItem.mk (α := Verso.Doc.Block $(⟨genre⟩))
          #[Verso.Doc.Block.para #[Verso.Doc.Inline.text "FERN"]])
    ``(Verso.Doc.Block.ul (genre := $(⟨genre⟩)) #[$items,*])
  | _ => throwUnsupportedSyntax

/--
An incremental block expander that rejects the lists whose first item starts with "Pines" late:
after it has elaborated their items' blocks with {name}`Incremental.elabChildrenByPriority`. It
rejects the other lists before it uses the bundle.
-/
@[block_expander Lean.Doc.Parser.Block.ul, incremental]
public meta def lateList : BlockExpander
  | .ul v => do
    unless firstWordIs v "Pines" do throwUnsupportedSyntax
    discard <| Incremental.elabChildrenByPriority (v.items.map (·.stx.raw)) fun item _ => do
      discard <| Incremental.elabChildren (item[1].getArgs.map (⟨·⟩))
      ``(())
    throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/--
The snapshot of the children of the list that is the first block of the {lit}`#docs` command of
{name}`st`.
-/
meta def listChildren (st : IncrementalState) : Option Incremental.BlockChildrenSnapshot := do
  let cmd ← Verso.Tests.BlockChildren.docsCommand st
  let docs ← cmd.elabSnap.elabSnap.get.toTyped? Incremental.CommandChildrenSnapshot
  -- The document's start is the first child, and the list is the second.
  let inner ← docs.children[1]?.bind (·.inner)
  inner.task.get.toTyped? Incremental.BlockChildrenSnapshot

/--
Whether every snapshot task of {name}`t` finishes within five seconds of the call, with its own
snapshot tasks.
-/
meta partial def finishes (t : SnapshotTree) : IO Bool := do
  let deadline := (← IO.monoMsNow) + 5000
  let rec go (t : SnapshotTree) : IO Bool := t.children.allM fun c => do
    while !(← IO.hasFinished c.task) do
      if (← IO.monoMsNow) ≥ deadline then return false
      IO.sleep 10
    go c.get
  go t

/--
A document with a list whose first item starts with {name}`first` and whose third item ends with
{name}`third`.
-/
meta def list (first third : String) : String :=
  docs s!"* {first} grow \{stamp}[] slowly.\n\n* Moss covers the stones.\n\n\
    * Leaves fall {third}.\n"

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots. Returns the messages after each,
and whether every snapshot task after the edit finished.
-/
meta def elabEdit (old new : String) :
    CommandElabM (Array (Position × String) × Array (Position × String) × Bool) := do
  let before ← elabInput old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInput new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  let finished ← finishes afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree, finished)

/-
When an expander that isn't incremental rejects a list, the built-in expander elaborates it with
the bundle, and after an edit in the third item, the first item is reused.
-/
/-- info: first item reused: true, every snapshot task finished: true -/
#test_msgs in
run_cmd do
  let (before, after, finished) ← elabEdit (list "Oaks" "in October") (list "Oaks" "in the fall")
  logInfo m!"first item reused: \
    {sameStamp before after (list "Oaks" "in October") (list "Oaks" "in the fall") "Oaks"}, \
    every snapshot task finished: {finished}"

/-
An expander that isn't incremental and accepts a list doesn't see a bundle, and after an edit in
the third item, the first item is elaborated again.
-/
/--
info: [the plain list sees a bundle: false]
first item reused: false
every snapshot task finished: true
-/
#test_msgs in
run_cmd do
  let (before, after, finished) ← elabEdit (list "Moss" "in October") (list "Moss" "in the fall")
  let seen := after.filter (·.2.startsWith "the plain list") |>.map (·.2)
  logInfo m!"{seen}\nfirst item reused: \
    {sameStamp before after (list "Moss" "in October") (list "Moss" "in the fall") "Moss"}\n\
    every snapshot task finished: {finished}"

/--
The messages of {name}`messages` without the stamps' times, and with the line of each message.
-/
meta def withoutTimes (messages : Array (Position × String)) : Array (Nat × String) :=
  messages.map fun (p, m) => (p.line, if m.startsWith "stamped at" then "stamped" else m)

/-
An edit in the third item can make the built-in expander accept a list accepted before by
`fernList`. After such an edit, the first item isn't reused, although the edit leaves it unchanged,
and the old list's children are cancelled. After an edit that leaves the list to `fernList`, the
first item is reused. In both cases, the document has the messages and the
value of a fresh elaboration of the new text, and every snapshot task finishes.
-/
/--
info: another expander: first item reused false, same as a fresh elaboration true, old children cancelled true, every snapshot task finished true
the same expander: first item reused true, same as a fresh elaboration true, old children cancelled false, every snapshot task finished true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  let edits := [("another expander", "in October"), ("the same expander", "under the ferns")]
  for (name, third) in edits do
    let old := list "Oaks" "among the ferns" ++ "\n#eval trees.toPart\n"
    let new := list "Oaks" third ++ "\n#eval trees.toPart\n"
    let before ← elabInput old none
    let beforeTree := toSnapshotTree before.initialSnap
    waitForAll beforeTree
    let some oldChildren := listChildren before
      | logInfo "the old list has no snapshot of its children"
    let after ← elabInput new (some before)
    let afterTree := toSnapshotTree after.initialSnap
    let finished ← finishes afterTree
    let fresh ← elabInput new none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    let cancelled ← oldChildren.children.allM fun c => match c.task.cancelTk? with
      | some tk => tk.isSet
      | none => pure false
    let a ← reportedAt afterTree
    out := out.push s!"{name}: \
      first item reused {sameStamp (← reportedAt beforeTree) a old new "Oaks"}, \
      same as a fresh elaboration {withoutTimes a == withoutTimes (← reportedAt freshTree)}, \
      old children cancelled {cancelled}, every snapshot task finished {finished}"
  logInfo ("\n".intercalate out.toList)

/-
When an incremental expander elaborates a list's items and then rejects the list, the language
server reports an error in an item as often as the command line does. It does so on the first
elaboration and after an edit, and every snapshot task finishes. Both the rejecting expander and the
built-in one log the error, since the messages of a rejecting expander aren't taken back.
-/
/--
info: command line: 2
first elaboration: 2
after an edit: 2
every snapshot task finished: true
-/
#test_msgs in
run_cmd do
  let text (third : String) :=
    docs s!"* Pines \{nosuchrole}[x] grow.\n\n* Moss covers the stones.\n\n\
      * Leaves fall {third}.\n"
  let errors (t : SnapshotTree) : CommandElabM Nat := do
    return (← reportedAt t).filter (·.2.contains "nosuchrole") |>.size
  let cmdlineOpts := (← Verso.Tests.DocsCommandSnapshots.serverOptions).setBool
    `internal.cmdlineSnapshots true
  let cmdline ← Verso.Tests.DocsCommandSnapshots.elabInputWith cmdlineOpts (text "in October") none
  waitForAll (toSnapshotTree cmdline.initialSnap)
  let before ← elabInput (text "in October") none
  waitForAll (toSnapshotTree before.initialSnap)
  let after ← elabInput (text "in the fall") (some before)
  let finished ← finishes (toSnapshotTree after.initialSnap)
  logInfo m!"command line: {← errors (toSnapshotTree cmdline.initialSnap)}\n\
    first elaboration: {← errors (toSnapshotTree before.initialSnap)}\n\
    after an edit: {← errors (toSnapshotTree after.initialSnap)}\n\
    every snapshot task finished: {finished}"

/--
Runs {name}`act` on an atom for each of {name}`names` with
{name}`Incremental.elabChildrenByPriority`, in the environment {name}`env`, with a bundle whose old
snapshot is {name}`old?` and whose promise is {name}`new`.
-/
meta def runChildrenIn (env : Environment) (new : IO.Promise DynamicSnapshot)
    (old? : Option DynamicSnapshot) (names : Array String) (act : Syntax → DocElabM Term) :
    IO (Except Exception (Array Term)) := do
  let snap : SnapshotBundle DynamicSnapshot :=
    { old? := old?.map fun o => { stx := .missing, val := .finished none o }, new }
  let ctx : DocElabContext :=
    { (default : DocElabContext) with snap? := some snap, candidate? := some `test }
  let coreCtx : Core.Context := { fileName := "<test>", fileMap := default }
  let x : CoreM (Array Term) :=
    (·.1) <$>
      (((Incremental.elabChildrenByPriority (names.map mkAtom) (fun stx _ => act stx)).run ctx {}
        default).run').run'
  (x.run' coreCtx { env }).toBaseIO

/-- The snapshot of the own children of the first child in {name}`parent`, once it is resolved. -/
meta def firstChildsChildren (parent : DynamicSnapshot) :
    IO (Option Incremental.BlockChildrenSnapshot) := do
  let some p := parent.toTyped? Incremental.BlockChildrenSnapshot | return none
  let some inner := p.children[0]?.bind (·.inner) | return none
  return (← waitInTime inner.task.task).toTyped? Incremental.BlockChildrenSnapshot

/-- Whether each child in {name}`parent` has a snapshot task with a cancellation token that is set. -/
meta def childrenCancelled (parent : Incremental.BlockChildrenSnapshot) : IO (Array Bool) :=
  parent.children.mapM fun c => match c.task.cancelTk? with
    | some tk => tk.isSet
    | none => pure false

/--
Runs the candidates {name}`candidates` in order, as {name}`elabBlock` tries a block's expanders, and
returns the term of the first one that doesn't reject the block.
-/
meta def tryCandidates (candidates : List (Name × DocElabM Term)) : DocElabM Term := do
  for (declName, act) in candidates do
    try
      return ← withCandidate declName act
    catch
      | ex@(.internal id) => if id == unsupportedSyntaxExceptionId then continue else throw ex
      | ex => throw ex
  throwError "every candidate rejected the block"

/--
A child that is elaborated by {name}`fernList`, the incremental candidate, and whose own child
{lit}`a` is elaborated by {name}`act`.
-/
meta def asFernList (act : Syntax → DocElabM Term) (_ : Syntax) : DocElabM Term :=
  withCandidate ``fernList do
    discard <| Incremental.elabChildrenByPriority #[mkAtom "a"] fun stx _ => act stx
    return quote "list"

/-
A candidate that isn't incremental and rejects a block leaves the block's old children running. The
incremental candidate after it reuses an old child that was still running when the new elaboration
started. The old child is released by the rejecting candidate.
-/
/-- info: old child cancelled: [false], child elaborated again: false -/
#test_msgs in
run_cmd do
  let env ← getEnv
  let release ← IO.Promise.new (α := Unit)
  let held (stx : Syntax) : DocElabM Term := do
    discard <| waitInTime release.result?
    return quote stx.getAtomVal
  let oldNew ← IO.Promise.new
  let oldRun ← IO.asTask <| runChildrenIn env oldNew none #["x"] (asFernList held)
  try
    let some oldSnap ← waitInTime oldNew.result? | throwError "the old snapshot wasn't resolved"
    let some oldChildren ← firstChildsChildren oldSnap
      | throwError "the old child has no snapshot of its own children"
    let runs ← IO.mkRef 0
    let counting (stx : Syntax) : DocElabM Term := do
      runs.modify (· + 1)
      return quote stx.getAtomVal
    discard <| runChildrenIn env (← IO.Promise.new) (some oldSnap) #["y"] fun stx =>
      tryCandidates [
        (``plainList, do release.resolve (); throwUnsupportedSyntax),
        (``fernList, asFernList counting stx)]
    logInfo m!"old child cancelled: {← childrenCancelled oldChildren}, \
      child elaborated again: {(← runs.get) != 0}"
  finally
    release.resolve ()
    discard <| waitInTime oldRun

/-
A candidate that isn't incremental and accepts a block runs without the bundle, and the block's old
children keep running while it runs. They are cancelled when the elaboration of the block ends.
-/
/--
info: sees a bundle: false, old child cancelled while the candidate runs: #[false], afterwards: [true]
-/
#test_msgs in
run_cmd do
  let env ← getEnv
  let oldNew ← IO.Promise.new
  discard <| runChildrenIn env oldNew none #["x"] (asFernList fun stx => return quote stx.getAtomVal)
  let some oldSnap := oldNew.result?.get | throwError "the old snapshot wasn't resolved"
  let some oldChildren ← firstChildsChildren oldSnap
    | throwError "the old child has no snapshot of its own children"
  let seen ← IO.mkRef ""
  discard <| runChildrenIn env (← IO.Promise.new) (some oldSnap) #["y"] fun _ =>
    tryCandidates [(``plainList, do
      seen.set s!"sees a bundle: {(← readThe DocElabContext).snap?.isSome}, old child cancelled \
        while the candidate runs: {← childrenCancelled oldChildren}"
      return quote "list")]
  logInfo m!"{← seen.get}, afterwards: {← childrenCancelled oldChildren}"

end Verso.Tests.BlockChildCandidates
