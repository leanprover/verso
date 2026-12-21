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
meta import VersoGen.Fuzz.Oracle

set_option doc.verso true

/-!
Tests of the snapshots of a top-level block with a parse error in the language server, in which each
piece of recovered syntax and each list item has a snapshot of its own. A failure means that a
snapshot task is never finished, that a reused child loses the state left by its elaboration, or
that the messages after an edit differ from those of a fresh elaboration.

Some tests put the first blocks of a {lit}`#docs` command in a null node by hand, since no parser
gives a null node with several pieces of recovered syntax.
-/

namespace Verso.Tests.Incremental.Children.Recovered

open Lean Elab Command Language Verso.Doc.Elab Verso.Doc.Elab.Incremental
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Children.Reuse
open Verso.Tests.Incremental.Promises (waitInTime)

/--
Logs the text of a top-level paragraph, and then adds the paragraph to the current part. It throws
an error instead for a paragraph that starts with "Storms", and an interrupt for one that starts
with "Frost".
-/
@[part_command Lean.Doc.Parser.Block.para]
public meta def loggingParagraph : PartCommand
  | .para v => do
    let text := (v.stx.raw.reprint.getD "").trimAscii.copy
    logInfo m!"ran: {text}"
    if text.startsWith "Storms" then throwError "the storms failed"
    if text.startsWith "Frost" then throw (.internal interruptExceptionId)
    PartElabM.elabAndAddBlock (elabBlock ⟨v.stx.raw⟩)
  | _ => throwUnsupportedSyntax

/-- The input of a {lit}`#docs` command with the given body. -/
meta def docsInput (body : String) : String :=
  s!"#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{body}:::::::\n"

/--
The syntax of the {lit}`#docs` command of {name}`docsInput` with {name}`body`, with its first
{name}`count` top-level blocks in one null node, as error recovery gives them.

The null node begins with a node of kind {lit}`Verso.Parser.recoveredBlockStart` that contains
{name}`Syntax.missing`.
-/
meta def recoveredDocs (body : String) (count : Nat) : CommandElabM Syntax := do
  let stx ← match Parser.runParserCategory (← getEnv) `command (docsInput body) "<doc>" with
    | .ok stx => pure stx
    | .error e => throwError e
  let some i := stx.getArgs.findIdx? (·.isOfKind nullKind)
    | throwError "The command has no document body: {stx}"
  let blocks := stx[i].getArgs
  let start : Syntax := .node .none `Verso.Parser.recoveredBlockStart #[.missing]
  let recovered := mkNullNode (#[start] ++ blocks.take count)
  return stx.setArg i (mkNullNode (#[recovered] ++ blocks.drop count))

/-- Evaluates the document named {name}`name` in {name}`env`. -/
meta unsafe def evalDocUnsafe (env : Environment) (opts : Options) (name : Name) :
    Except String (Verso.Doc.Part Verso.Doc.Genre.none) :=
  (env.evalConst (Verso.Doc.VersoDoc Verso.Doc.Genre.none) opts name).map (·.toPart)

@[implemented_by evalDocUnsafe]
meta opaque evalDoc (env : Environment) (opts : Options) (name : Name) :
    Except String (Verso.Doc.Part Verso.Doc.Genre.none)

/-- The result of elaborating a {lit}`#docs` command with a snapshot bundle. -/
structure Elaborated where
  snap : DynamicSnapshot
  /-- Whether the command threw an interrupt. -/
  interrupted : Bool
  /-- The document's value, printed, or why it couldn't be evaluated. -/
  doc : String

/--
Elaborates the {lit}`#docs` command {name}`stx`, whose text is {name}`input`, with a snapshot bundle
whose old snapshot is {name}`old?`. The environment is the same afterwards.
-/
meta def elabWithBundle (input : String) (stx : Syntax) (old? : Option Elaborated := none) :
    CommandElabM Elaborated := do
  let new ← IO.Promise.new
  let snap : SnapshotBundle DynamicSnapshot :=
    { old? := old?.map fun o => { stx, val := .finished none o.snap }, new }
  withReader ({ · with fileMap := .ofString input, fileName := "<doc>", snap? := some snap }) <|
    withoutModifyingEnv do
      let interrupted ← fun ctx s => do
        match ← (elabCommand stx ctx s).toBaseIO with
        | .ok () => pure false
        | .error ex => pure ex.isInterrupt
      let doc := match evalDoc (← getEnv) (← getOptions) ((← getCurrNamespace) ++ `trees) with
        | .ok part => reprStr part
        | .error e => s!"evaluation failed: {e}"
      let some snap := new.result?.get | throwError "the command's snapshot wasn't resolved"
      return { snap, interrupted, doc }

/--
The snapshot of the recovered syntax of the first top-level block of the {lit}`#docs` command.
-/
meta def recoveredSnapshot (e : Elaborated) : Option CommandChildrenSnapshot := do
  let docs ← e.snap.toTyped? CommandChildrenSnapshot
  -- The first child starts the document, and the first block is the second.
  let inner ← docs.children[1]?.bind (·.inner)
  inner.get.toTyped? CommandChildrenSnapshot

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

/-- The texts of a child snapshot's messages. -/
meta def childMessages (s : CommandChildSnapshot) : IO (Array String) :=
  s.diagnostics.msgLog.toArray.mapM (·.data.toString)

/-
After an exception in a piece of recovered syntax, the next piece runs, and after an interrupt, the
pieces after it have empty snapshots. Each piece that ran reports its messages once, and every
snapshot task finishes. After an edit in the paragraph of a header's part, the document equals that
of a fresh elaboration.
-/
/--
info: exception: interrupted false, finished true, children [[ran: Storms came., the storms failed], [ran: Moss spreads.]], runs reported 3
interrupt: interrupted true, finished true, children [[ran: Frost came.], []], runs reported 1
header after an edit: same as a fresh elaboration true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, first) in [("exception", "Storms came."), ("interrupt", "Frost came.")] do
    let body := s!"{first}\n\nMoss spreads.\n\nAfter.\n"
    let e ← elabWithBundle (docsInput body) (← recoveredDocs body 2)
    let some recovered := recoveredSnapshot e
      | out := out.push s!"{name}: the block has no snapshot of its recovered syntax"
    let finished ← finishes (toSnapshotTree e.snap)
    let msgs ← recovered.children.toList.mapM fun c => do
      return (← childMessages (← waitInTime c.task.task)).toList
    let ran := (← reportedAt (toSnapshotTree e.snap)).filter (·.2.startsWith "ran:") |>.size
    out := out.push s!"{name}: interrupted {e.interrupted}, finished {finished}, children {msgs}, \
      runs reported {ran}"
  let body (para : String) := s!"# Forest\n\n{para}\n\nAfter.\n"
  let old := body "Oaks grow."
  let new := body "Oaks grow slowly."
  let before ← elabWithBundle (docsInput old) (← recoveredDocs old 2)
  let after ← elabWithBundle (docsInput new) (← recoveredDocs new 2) (old? := some before)
  let fresh ← elabWithBundle (docsInput new) (← recoveredDocs new 2)
  out := out.push s!"header after an edit: same as a fresh elaboration {after.doc == fresh.doc}"
  logInfo ("\n".intercalate out.toList)

/-
When error recovery gives one piece of recovered syntax before an edit and two pieces after it, the
first piece reports its elaboration error, as in a fresh elaboration. Before the edit, the piece
ended at the parse error, and its elaboration errors were suppressed.
-/
/-- info: error reported true, in a fresh elaboration true -/
#test_msgs in
run_cmd do
  let body := "Oaks {nosuchrole}[x] grow.\n\nMoss spreads.\n\nAfter.\n"
  let (two, fresh) ← withReader ({ · with suppressElabErrors := true }) do
    let one ← elabWithBundle (docsInput body) (← recoveredDocs body 1)
    let two ← elabWithBundle (docsInput body) (← recoveredDocs body 2) (old? := some one)
    return (two, ← elabWithBundle (docsInput body) (← recoveredDocs body 2))
  let reported (e : Elaborated) := do
    return (← reportedAt (toSnapshotTree e.snap)).any (·.2.contains "No registered role")
  logInfo m!"error reported {← reported two}, in a fresh elaboration {← reported fresh}"

/-
For a list with a parse error in its third item, the language server reports the same messages as
the command line, for three kinds of parse error. Both report the elaboration error in the first
item, whose syntax the parse error doesn't damage.
-/
/--
info: unclosed emphasis: same messages true, error in the first item reported true
unclosed role: same messages true, error in the first item reported true
unclosed link: same messages true, error in the first item reported true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, third) in [("unclosed emphasis", "Leaves fall *in October."),
      ("unclosed role", "Leaves fall {note"), ("unclosed link", "Leaves fall [in October")] do
    let text := s!"#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n\
      * Oaks \{nosuchrole}[x] grow.\n\n* Moss spreads.\n\n* {third}\n"
    let server ← elabInput text none
    let serverTree := toSnapshotTree server.initialSnap
    waitForAll serverTree
    let cmdlineOpts := (← serverOptions).setBool `internal.cmdlineSnapshots true
    let cmdline ← elabInputWith cmdlineOpts text none
    let cmdlineTree := toSnapshotTree cmdline.initialSnap
    waitForAll cmdlineTree
    let server ← reportedAt serverTree
    let same := server == (← reportedAt cmdlineTree)
    let reported := server.any (·.2.contains "nosuchrole")
    out := out.push s!"{name}: same messages {same}, error in the first item reported {reported}"
  logInfo ("\n".intercalate out.toList)

/-
An edit in a list's third item can add or remove a parse error. After such an edit, the messages
equal those of a fresh elaboration of the new text, whether or not error recovery gives the block as
a null node.
-/
/--
info: unclosed emphasis appears: same as a fresh elaboration true
unclosed emphasis disappears: same as a fresh elaboration true
unclosed role appears: same as a fresh elaboration true
unclosed role disappears: same as a fresh elaboration true
-/
#test_msgs in
run_cmd do
  let text (third : String) := s!"#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n\
    * Oaks \{nosuchrole}[x] grow.\n\n* Moss spreads.\n\n* {third}\n"
  let clean := text "Leaves fall in October."
  let mut out := #[]
  for (name, broken) in [("unclosed emphasis", text "Leaves fall *in October."),
      ("unclosed role", text "Leaves fall in {note}")] do
    for (change, old, new) in [("appears", clean, broken), ("disappears", broken, clean)] do
      let before ← elabInput old none
      waitForAll (toSnapshotTree before.initialSnap)
      let after ← elabInput new (some before)
      waitForAll (toSnapshotTree after.initialSnap)
      let fresh ← elabInput new none
      waitForAll (toSnapshotTree fresh.initialSnap)
      let same := (← reportedAt (toSnapshotTree after.initialSnap)) ==
        (← reportedAt (toSnapshotTree fresh.initialSnap))
      out := out.push s!"{name} {change}: same as a fresh elaboration {same}"
  logInfo ("\n".intercalate out.toList)

/--
A {lit}`#doc` document whose last top-level block is a list with the items {name}`items`. The items
can use the roles of {lit}`VersoTests.Incremental.Children.Reuse`.
-/
meta def docWithItems (items : List String) : String :=
  "open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Children.Recovered\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ "\n".intercalate (items.map (s!"* {·}\n"))

/-- The result of elaborating one text of a series. -/
structure Step where
  text : String
  /-- The messages that the snapshots report. -/
  messages : Array (Position × String)
  /-- Whether the messages equal those of an elaboration without old snapshots, apart from times. -/
  sameAsFresh : Bool
  /-- Whether every snapshot task finished. -/
  finished : Bool

/--
Elaborates {name}`texts` in turn with the trace class {lit}`Elab.Verso.blocks`, each with the
snapshots of the elaboration before it, and the first without old snapshots.
-/
meta def elabSeries (texts : List String) : CommandElabM (Array Step) := do
  let opts := (← serverOptions).setBool `trace.Elab.Verso.blocks true
  let withoutTimes (ms : Array (Position × String)) :=
    ms.filter fun (_, m) => !m.startsWith Verso.Doc.Concrete.ReuseMeasure.tracePrefix
  let mut old? := none
  let mut steps := #[]
  for text in texts do
    let st ← elabInputWith opts text old?
    let tree := toSnapshotTree st.initialSnap
    let finished ← finishes tree
    let fresh ← elabInputWith opts text none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    let messages ← reportedAt tree
    let sameAsFresh := withoutTimes messages == withoutTimes (← reportedAt freshTree)
    steps := steps.push { text, messages, finished, sameAsFresh }
    old? := some st
  return steps

/--
The trace records of the children of lists, description lists, block quotes, and items of lists and
description lists on the line of the first occurrence of {name}`part` in the step's text.
-/
meta def childRecordsOn (s : Step) (part : String) : Array String :=
  let line := (FileMap.ofString s.text |>.toPosition (s.text.find part).offset).line
  s.messages.filterMap fun (p, m) =>
    let blockChild := (Verso.Doc.Concrete.ReuseMeasure.blockElabOutline? m).any (·.nested)
    if p.line == line && blockChild then some m else none

/--
Whether the children on the line of {name}`part` were reused from one step to the next: their trace
records, with the time of their elaboration, are unchanged.
-/
meta def sameIn (a b : Step) (part : String) : Bool :=
  let records := childRecordsOn a part
  !records.isEmpty && records == childRecordsOn b part

/-- The kinds of parse error in the tests of a parse error that appears and disappears. -/
meta def parseErrors : List (String × String) :=
  [("unclosed emphasis", "Leaves fall *in October."),
    ("role without contents", "Leaves fall {note}")]

/-
After a parse error appears in a list's third item and after it disappears again, the items before
it are reused. They are reused whether or not error recovery gives the block as a null node. Every
snapshot task finishes, and the messages equal those of a fresh elaboration.
-/
/--
info: unclosed emphasis: recovered syntax false, reused when the error appears true, when it disappears true, as fresh true, finished true
role without contents: recovered syntax true, reused when the error appears true, when it disappears true, as fresh true, finished true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, broken) in parseErrors do
    let items (third : String) :=
      docWithItems ["Oaks grow.", "Moss spreads.", third]
    let steps ← elabSeries [items "Leaves fall.", items broken, items "Leaves fall."]
    let some (s0, s1, s2) := do pure (← steps[0]?, ← steps[1]?, ← steps[2]?)
      | out := out.push s!"{name}: missing steps"
    let reused (a b : Step) := sameIn a b "Oaks" && sameIn a b "Moss"
    let recovered := s1.messages.any fun (_, m) =>
      (Verso.Doc.Concrete.ReuseMeasure.blockElabOutline? m).any (·.recovered)
    out := out.push s!"{name}: recovered syntax {recovered}, reused when the error appears \
      {reused s0 s1}, when it disappears {reused s1 s2}, as fresh {steps.all (·.sameAsFresh)}, \
      finished {steps.all (·.finished)}"
  logInfo ("\n".intercalate out.toList)

/-
An item with an elaboration error is reused after a parse error appears in a later item and after it
disappears, since the parse error doesn't damage its syntax. Its error is reported in every state,
and the messages equal those of a fresh elaboration.
-/
/--
info: unclosed emphasis: reused when the error appears true, when it disappears true, reported true, as fresh true
role without contents: reused when the error appears true, when it disappears true, reported true, as fresh true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, broken) in parseErrors do
    let items (third : String) :=
      docWithItems ["Oaks {nosuchrole}[x] grow.", "Moss spreads.", third]
    let steps ← elabSeries [items "Leaves fall.", items broken, items "Leaves fall."]
    let some (s0, s1, s2) := do pure (← steps[0]?, ← steps[1]?, ← steps[2]?)
      | out := out.push s!"{name}: missing steps"
    let reported := steps.all (·.messages.any (·.2.contains "nosuchrole"))
    out := out.push s!"{name}: reused when the error appears {sameIn s0 s1 "Oaks"}, \
      when it disappears {sameIn s1 s2 "Oaks"}, reported {reported}, \
      as fresh {steps.all (·.sameAsFresh)}"
  logInfo ("\n".intercalate out.toList)

/-
An item that is elaborated while a later item has a parse error is reused when the parse error
disappears, as is the item before it.
-/
/--
info: unclosed emphasis: edited item reused true, first item reused true
role without contents: edited item reused true, first item reused true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, broken) in parseErrors do
    let items (second third : String) :=
      docWithItems ["Oaks grow.", s!"Moss {second}.", third]
    let steps ← elabSeries [items "spreads" "Leaves fall.", items "spreads" broken,
      items "spreads slowly" broken, items "spreads slowly" "Leaves fall."]
    let some (s2, s3) := do pure (← steps[2]?, ← steps[3]?)
      | out := out.push s!"{name}: missing steps"
    out := out.push s!"{name}: edited item reused {sameIn s2 s3 "Moss"}, \
      first item reused {sameIn s2 s3 "Oaks"}"
  logInfo ("\n".intercalate out.toList)

/-
The items of a list in an item before the edit are reused after a parse error appears in a later
item of the outer list and after it disappears.
-/
/--
info: unclosed emphasis: reused when the error appears true, when it disappears true
role without contents: reused when the error appears true, when it disappears true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, broken) in parseErrors do
    let items (third : String) :=
      docWithItems ["Oaks grow.", "Moss:\n\n  * Ferns uncurl.\n\n  * Lichens spread.",
        third]
    let steps ← elabSeries [items "Leaves fall.", items broken, items "Leaves fall."]
    let some (s0, s1, s2) := do pure (← steps[0]?, ← steps[1]?, ← steps[2]?)
      | out := out.push s!"{name}: missing steps"
    out := out.push s!"{name}: reused when the error appears {sameIn s0 s1 "Ferns"}, \
      when it disappears {sameIn s1 s2 "Ferns"}"
  logInfo ("\n".intercalate out.toList)

/-
An elaboration error in an item of a list inside an outer list's item is reported as on the
command line while a later item of the outer list has a parse error.
-/
/--
info: unclosed emphasis: reported true, as the command line true
role without contents: reported true, as the command line true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, broken) in parseErrors do
    let text := docWithItems ["Oaks grow.", "Moss:\n\n  * Ferns {nosuchrole}[x] uncurl.", broken]
    let server ← elabInput text none
    waitForAll (toSnapshotTree server.initialSnap)
    let cmdlineOpts := (← serverOptions).setBool `internal.cmdlineSnapshots true
    let cmdline ← elabInputWith cmdlineOpts text none
    waitForAll (toSnapshotTree cmdline.initialSnap)
    let messages ← reportedAt (toSnapshotTree server.initialSnap)
    out := out.push s!"{name}: reported {messages.any (·.2.contains "nosuchrole")}, \
      as the command line {messages == (← reportedAt (toSnapshotTree cmdline.initialSnap))}"
  logInfo ("\n".intercalate out.toList)

/--
Tries an action that logs an error with {name}`Term.commitIfNoErrors?`, and logs whether it was
committed as a trace message, which suppression of elaboration errors doesn't drop.
-/
@[role]
public meta def commitUnlessError : RoleExpanderOf Unit
  | (), _ => do
    let r ← (Term.commitIfNoErrors? (do logError "failed"; pure ()) : TermElabM _)
    logAt (← getRef) (.tagged `trace m!"committed: {r.isSome}") .information
    ``(Verso.Doc.Inline.concat #[])

/-- Logs an error from a snapshot task of its own. -/
@[role]
public meta def errorInTask : RoleExpanderOf Unit
  | (), _ => do
    let ref ← getRef
    let f ← (Core.wrapAsyncAsSnapshot (fun (_ : Unit) => withRef ref (logError "error in a task" :
      CoreM Unit)) none : CoreM _)
    let t ← BaseIO.asTask (f ())
    (Core.logSnapshotTask { stx? := none, task := t, cancelTk? := none } : CoreM Unit)
    ``(Verso.Doc.Inline.concat #[])

/-- Logs whether the message log has errors as a trace message. -/
@[role]
public meta def errorsLogged : RoleExpanderOf Unit
  | (), _ => do
    logAt (← getRef) (.tagged `trace m!"errors logged: {← MonadLog.hasErrors}") .information
    ``(Verso.Doc.Inline.concat #[])

/-
A child that observes whether its errors are suppressed gives the messages of a fresh elaboration
when a parse error appears in a later item and when it disappears. The children use
{name}`Term.commitIfNoErrors?`, log an error from a snapshot task, or test for errors after a
description list item's term logged one.
-/
/--
info: commitIfNoErrors?: as fresh true
error in a task: as fresh true
errors after the term: as fresh true
-/
#test_msgs in
run_cmd do
  let dl (last : String) :=
    "open Verso.Tests.Incremental.Children.Recovered\n\n\
      #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n\
      : Oaks {nosuchrole}[x]\n\n  Acorns {errorsLogged}[] drop.\n\n  Bark.\n\n" ++
      s!": Elms\n\n  {last}\n"
  let mut out := #[]
  for (name, texts) in [
      ("commitIfNoErrors?", fun third => docWithItems ["Oaks {commitUnlessError}[] grow.", third]),
      ("error in a task", fun third => docWithItems ["Oaks {errorInTask}[] grow.", third]),
      ("errors after the term", dl)] do
    let steps ← elabSeries [texts "Leaves fall.", texts "Leaves fall *in October.",
      texts "Leaves fall."]
    out := out.push s!"{name}: as fresh {steps.all (·.sameAsFresh)}"
  logInfo ("\n".intercalate out.toList)

/-
The fuzzer's reuse oracle finds no violation in the language server after a parse error appears in
a list's third item. The cases differ by an elaboration error in the first item and by a second
paragraph with a parse error in the third item.
-/
/--
info: an error in the first item: violation false
depth two: violation false
without an error: violation false
-/
#test_msgs in
run_cmd do
  let opts := (← serverOptions).setBool `trace.Elab.Verso.blocks true
  let diagnostics (text : String) (old? : Option IncrementalState) := do
    let st ← elabInputWith opts text old?
    waitForAll (toSnapshotTree st.initialSnap)
    let messages ← reportedAt (toSnapshotTree st.initialSnap)
    return (st, messages.map fun (p, m) =>
      ({ pos := ⟨p.line - 1, p.column⟩, severity := "info", text := m } :
        VersoGen.Server.TextDiagnostic))
  let outlines (ds : Array VersoGen.Server.TextDiagnostic) :=
    ds.flatMap (Verso.Doc.Concrete.ReuseMeasure.parseBlocksTrace ·.text)
  let mut out := #[]
  for (name, first, third) in [
      ("an error in the first item", "Oaks {nosuchrole}[x] grow.", "Leaves fall."),
      ("depth two", "Oaks {nosuchrole}[x] grow.", "Leaves fall.\n\n  Wind blows."),
      ("without an error", "Oaks grow.", "Leaves fall.")] do
    let old := docWithItems [first, "Moss spreads.", third]
    let new := docWithItems [first, "Moss spreads.", third.replace "fall" "*fall" |>.replace
      "blows" "*blows"]
    let (st, prev) ← diagnostics old none
    let (_, diags) ← diagnostics new (some st)
    let v :=
      VersoGen.Fuzz.reuseViolation? VersoGen.Genre.minimalProfile new (outlines prev)
          (old.firstDiffPos new) true prev diags
    out := out.push s!"{name}: violation {v.isSome}"
  logInfo ("\n".intercalate out.toList)

/--
The last two components of the names of the block definitions that the elaboration of the
{lit}`#doc` document {name}`input` defines, in order.
-/
meta def blockDefinitionNames (input : String) : CommandElabM (Array String) := do
  let st ← elabInput input none
  waitForAll (toSnapshotTree st.initialSnap)
  let names := st.commandState.env.constants.map₂.toList.map (·.1) |>.filter fun n =>
    n.components.any (· == `block)
  let shortNames := names.map fun n =>
    ".".intercalate ((n.componentsRev.take 2).reverse.map toString)
  return shortNames.toArray.qsort (· < ·)

/-
When the pieces of recovered syntax of two top-level blocks are interrupted, the blocks after them
get the definition names that they get when those pieces throw errors.
-/
/--
info: interrupted: [block.0, block.3, block.4]
errors: [block.0, block.3, block.4]
-/
#test_msgs in
run_cmd do
  let input (word : String) := s!"#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\nOaks grow.\n\n\
    {word} \{bad}\n\n{word} \{bad}\n\nMoss spreads.\n\nFerns uncurl.\n"
  logInfo m!"interrupted: {← blockDefinitionNames (input "Frost")}\n\
    errors: {← blockDefinitionNames (input "Storms")}"
