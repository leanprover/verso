/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Lean.Elab.InfoTree.Util
meta import Verso
meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Children.Reuse
meta import VersoTests.Incremental.Children.Messages
public import VersoGen.Genre.Test
meta import VersoGen.Fuzz.Oracle
meta import VersoGen.Genre.Minimal

set_option doc.verso true

/-!
Tests of the elaboration and reuse of the children of incremental directives, also of directives
that parse error recovery left partial and of directives with priorities.

The tests elaborate {lit}`#docs` documents with Lean's incremental processing of commands under the
options of the language server. A child whose {lit}`stamp` role logs the same time before and after
an edit was reused.
-/

namespace Verso.Tests.Incremental.Directives.Children

open Lean Elab Command Language Verso.Doc.Elab
open Verso.ArgParse
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Children.Reuse
  (acrossRecovery docsCommand reportedAt sameStamp withoutTimes)
open Verso.Tests.Incremental.Children.Messages (diagnosticsWithRanges)

/-- The term for the concatenation of the blocks {name}`xs`. -/
meta def concat (xs : Term) : DocElabM Term := ``(Verso.Doc.Block.concat $xs)

/-- A directive whose value is its children's blocks. -/
@[directive]
public meta def grove : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat

/-- The directive {name}`grove` under a different name of the same length. -/
@[directive]
public meta def copse : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat

/-- The term for a paragraph with the text {name}`label`, followed by the blocks {name}`xs`. -/
meta def withLabel (label : String) (xs : Term) : DocElabM Term :=
  ``(Verso.Doc.Block.concat
      (#[Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote label)]] ++ $xs))

/-- Logs whether the constant {lit}`oak` is defined. -/
meta def logOak : DocElabM Unit := do
  logInfo m!"after the children: oak is defined: {(← getEnv).contains `oak}"

/-- A directive that labels its children with its string argument and runs {name}`logOak` after them. -/
@[directive_expander labelled]
public meta def labelled : IncrementalDirectiveExpander
  | args, contents => do
    let label ← ArgParse.run (.positional `label .string) args
    return Incremental.elabChildrenThen contents fun xs => do
      logOak
      withLabel label xs

/-- A {lit}`#docs` document with the given blocks, which can use the directives of this module. -/
meta def docs (blocks : String) : String :=
  s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Directives.Children\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{blocks}:::::::\n\n\
    #eval trees.toPart\n"

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and returns the messages that
the snapshots report after each.
-/
meta def elabEdit (old new : String) :
    CommandElabM (Array (Position × String) × Array (Position × String)) := do
  let before ← elabInput old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInput new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree)

/-- The messages of {name}`input` elaborated with the options of the command line, sorted. -/
meta def elabCommandLine (input : String) : CommandElabM (Array (Nat × String)) := do
  let opts := (← serverOptions).setBool `internal.cmdlineSnapshots true
  let st ← elabInputWith opts input none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return sorted (withoutTimes (← reportedAt tree))
where
  sorted (messages : Array (Nat × String)) : Array (Nat × String) :=
    messages.qsort fun (l, m) (l', m') => l < l' || (l == l' && m < m')

/-- Whether {name}`messages` are those of {name}`input` elaborated as on the command line. -/
meta def sameAsCommandLine (messages : Array (Position × String)) (input : String) :
    CommandElabM Bool := do
  return elabCommandLine.sorted (withoutTimes messages) == (← elabCommandLine input)

/-- Three paragraphs in the directive {lit}`grove`, the last of which ends with {name}`last`. -/
meta def threeInGrove (last : String) : String :=
  docs s!":::grove\nOaks \{stamp}[] grow slowly.\n\nMoss covers the stones.\n\n\
    Leaves fall {last}.\n:::\n"

/-- Two paragraphs, the last of which defines {lit}`oak`, in a directive with a string argument. -/
meta def twoIn (directive label : String) : String :=
  docs s!":::{directive} \"{label}\"\nOaks \{stamp}[] grow slowly.\n\n\
    Leaves fall near \{define}[oak] trees.\n:::\n"

/- Reuse after an edit to the argument and in the last child, and when `toResult` runs. -/
/--
info: changed argument: first child reused: false
edit in the last child: first child reused: true
functions after the children: [after the children: oak is defined: true]
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (twoIn "labelled" "Trees", twoIn "labelled" "Woods")
  let (before, after) ← elabEdit old new
  let changed := sameStamp before after old new "Oaks"
  let (old, new) := (twoIn "labelled" "Trees", (twoIn "labelled" "Trees").replace "near" "by")
  let (before, after) ← elabEdit old new
  let actions := after.filter (·.2.startsWith "after the children") |>.map (·.2)
  logInfo m!"changed argument: first child reused: {changed}\n\
    edit in the last child: first child reused: {sameStamp before after old new "Oaks"}\n\
    functions after the children: {actions}\n\
    same as the command line: {← sameAsCommandLine after new}"

/-
After an edit in a later child of a directive, a reused child that removed the messages logged before
it leaves the message log of a fresh elaboration.
-/
/--
info: first child reused: true
observed: [messages: 0, errors: false, blockHasMissing: false]
same as fresh: true
-/
#test_msgs in
run_cmd do
  let text (last : String) := docs s!":::grove\nOaks \{logAnError}[] grow \{stamp}[] slowly.\n\n\
    Moss \{emptyMessageLog}[] covers the stones.\n\n\
    Ferns \{logMessageCountErrorsAndBlockHasMissing}[] {last}.\n:::\n"
  let (old, new) := (text "uncurl", text "uncurl in spring")
  let (before, after) ← elabEdit old new
  let fresh ← elabInput new none
  waitForAll (toSnapshotTree fresh.initialSnap)
  let fresh ← reportedAt (toSnapshotTree fresh.initialSnap)
  let observed := after.filterMap fun (_, m) => if m.startsWith "messages:" then some m else none
  logInfo m!"first child reused: {sameStamp before after old new "Oaks"}\n\
    observed: {observed}\n\
    same as fresh: {withoutTimes after == withoutTimes fresh}"

/-- A directive whose expander logs the warning "notice" before its children are elaborated. -/
@[directive]
public meta def logNoticeBeforeChildren : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    logWarning "notice"
    return Incremental.elabChildrenThen contents concat

/-- The directive {name}`logNoticeBeforeChildren` with the paragraphs {name}`paragraphs`. -/
meta def inLogNoticeBeforeChildren (paragraphs : List String) : String :=
  docs s!":::logNoticeBeforeChildren\n{"\n\n".intercalate paragraphs}\n:::\n"

/-
After a paragraph is appended to or deleted from a directive whose expander logs a warning before
its children, every diagnostic has the range of a fresh elaboration. That includes the warning and
the error of the reused first child.
-/
/--
info: appending a paragraph: first child reused true, same as a fresh elaboration true
deleting a paragraph: first child reused true, same as a fresh elaboration true
-/
#test_msgs in
run_cmd do
  let two := ["Oaks {stamp}[] grow {nosuchrole}[x] slowly.", "Moss covers the stones."]
  let three := two ++ ["Leaves fall."]
  let mut out := #[]
  for (name, old, new) in [("appending a paragraph", two, three),
      ("deleting a paragraph", three, two)] do
    let (old, new) := (inLogNoticeBeforeChildren old, inLogNoticeBeforeChildren new)
    let before ← elabInput old none
    let beforeTree := toSnapshotTree before.initialSnap
    waitForAll beforeTree
    let after ← elabInput new (some before)
    let afterTree := toSnapshotTree after.initialSnap
    waitForAll afterTree
    let fresh ← elabInput new none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    let reused := sameStamp (← reportedAt beforeTree) (← reportedAt afterTree) old new "Oaks"
    let a ← diagnosticsWithRanges afterTree
    let f ← diagnosticsWithRanges freshTree
    out := out.push s!"{name}: first child reused {reused}, same as a fresh elaboration {a == f}"
    unless a == f do
      out := out.push s!"after the edit: {a}\nfresh: {f}"
  logInfo ("\n".intercalate out.toList)

/-- A directive whose second child is a directive with two paragraphs. -/
meta def nested (last : String) : String :=
  docs s!"::::grove\nOaks \{stamp}[] grow slowly.\n\n:::labelled \"Ferns\"\n\
    Moss \{stamp}[] covers the stones.\n\nLeaves fall {last}.\n:::\n::::\n"

/- Reuse of the first children of nested directives after an edit in the inner one's last child. -/
/--
info: outer first child reused: true
inner first child reused: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (nested "in October", nested "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"outer first child reused: {sameStamp before after old new "Oaks"}\n\
    inner first child reused: {sameStamp before after old new "Moss"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/-
The fuzzer's reuse oracle finds no violation on the traces of an edit to the argument of the
directive `aside` of the minimal genre profile, after which its children are elaborated again.
-/
/--
info: child records before the edit: 2, reused children: 0, violation: false
-/
#test_msgs in
run_cmd do
  let opts := (← serverOptions).setBool `trace.Elab.Verso.blocks true
  let asideWithTitle (title : String) :=
    "open VersoGen.Genre\n" ++ docs s!":::aside \"{title}\"\nOaks grow.\n\nLeaves fall.\n:::\n"
  let (old, new) := (asideWithTitle "Oaks", asideWithTitle "Elms")
  let diagnostics (st : IncrementalState) := do
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    return (← reportedAt tree).map fun (p, m) =>
      ({ pos := ⟨p.line - 1, p.column⟩, severity := "info", text := m } :
        VersoGen.Server.TextDiagnostic)
  let before ← elabInputWith opts old none
  let prev ← diagnostics before
  let after ← diagnostics (← elabInputWith opts new (some before))
  let records := prev.filter fun d =>
    (Verso.Doc.Concrete.ReuseMeasure.blockElabOutline? d.text).any (·.nested)
  let violation := VersoGen.Fuzz.reuseViolation? VersoGen.Genre.minimalProfile new
    (VersoGen.Server.blockOutlines prev) (old.firstDiffPos new) true prev after
    (changeEnd? := some (VersoGen.Fuzz.changeEnd old new))
  logInfo m!"child records before the edit: {records.size}, \
    reused children: {(VersoGen.Server.childrenReused prev after).size}, \
    violation: {violation.isSome}"

/-- Adds a definition of the natural number zero named {name}`name` to the environment. -/
meta def defineZero [Monad m] [MonadEnv m] [MonadError m] [MonadOptions m] [MonadLiftT CoreM m]
    (name : Name) : m Unit :=
  addDecl <| Declaration.defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .abbrev
    safety := .safe }

/-- A directive that defines {lit}`sapling` for its children and removes it in its cleanup. -/
@[directive]
public meta def nursery : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let env ← getEnv
    defineZero `sapling
    return Incremental.elabChildrenThen contents concat (cleanup := setEnv env)

/-- A {name}`nursery` whose last child throws, followed by a paragraph that uses {lit}`sapling`. -/
meta def throwingInNursery (last : String) : String :=
  docs s!":::nursery\nOaks \{stamp}[] grow slowly.\n\n\
    Leaves fall \{throwPostponementException}[] {last}.\n:::\n\n\
    Moss covers \{use}[sapling] the stones.\n"

/- The cleanup action runs when a child throws, also after an edit that reuses the first child. -/
/--
info: exception reported: true
sapling is defined after the directive: [false]
edit in the child that throws: first child reused: true, sapling is defined after the directive: [false]
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (throwingInNursery "in October", throwingInNursery "in the fall")
  let (before, after) ← elabEdit old new
  let defined (messages : Array (Position × String)) :=
    messages.filterMap fun (_, m) => m.dropPrefix? "sapling is defined: " |>.map (·.toString)
  logInfo m!"exception reported: {before.any (·.2.contains "postpone")}\n\
    sapling is defined after the directive: {defined before}\n\
    edit in the child that throws: first child reused: {sameStamp before after old new "Oaks"}, \
      sapling is defined after the directive: {defined after}\n\
    same as the command line: {← sameAsCommandLine after new}"

/-! # Directives That Discard Their Children's Changes to the Environment -/

/-- A directive with {lit}`withoutModifyingEnv`. -/
@[directive]
public meta def seedbed : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat (withoutModifyingEnv := true)

/-- A {name}`seedbed` that runs {name}`logOak` and defines {lit}`seedling` in its cleanup action. -/
@[directive]
public meta def coldframe : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    return Incremental.elabChildrenThen contents (fun xs => do logOak; concat xs)
      (cleanup := defineZero `seedling) (withoutModifyingEnv := true)

/-- A {name}`seedbed` whose {lit}`toResult` throws and whose cleanup defines {lit}`seedling`. -/
@[directive]
public meta def blight : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    return Incremental.elabChildrenThen contents (fun _ => throwError "the leaves wilt")
      (cleanup := defineZero `seedling) (withoutModifyingEnv := true)

/-- A directive whose first child defines {lit}`oak`, which later blocks use. -/
meta def oakIn (directive last : String) : String :=
  docs s!":::{directive}\nOaks \{stamp}[] grow near \{define}[oak] trees.\n\n\
    Leaves \{stamp}[] fall \{use}[oak] {last}.\n:::\n\nMoss covers \{use}[oak] the stones.\n"

/-- What the role {lit}`use` reports about the constant {name}`name`, in the order of the lines. -/
meta def definedIn (messages : Array (Position × String)) (name : String) : Array String :=
  (messages.qsort (·.1.line < ·.1.line)).filterMap fun (_, m) =>
    m.dropPrefix? s!"{name} is defined: " |>.map (·.toString)

/- With `withoutModifyingEnv`, a child's definition is visible to later children only. -/
/--
info: oak is defined: [true, false]
edit in the last child: first child reused: true, oak is defined: [true, false]
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (oakIn "seedbed" "in October", oakIn "seedbed" "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"oak is defined: {definedIn before "oak"}\n\
    edit in the last child: first child reused: {sameStamp before after old new "Oaks"}, \
      oak is defined: {definedIn after "oak"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/- With `withoutModifyingEnv`, what `toResult` and cleanup see and keep, also on reuse. -/
/--
info: function: [after the children: oak is defined: true], seedling is defined: [true]
every child reused: true
function: [after the children: oak is defined: true]
oak is defined: [true, false], seedling is defined: [true]
-/
#test_msgs in
run_cmd do
  -- The blank line before the closing delimiter changes the directive and none of its children.
  let old := (oakIn "coldframe" "in October").replace "{use}[oak] the"
    "{use}[oak] {use}[seedling] the"
  let new := old.replace "in October.\n:::" "in October.\n\n:::"
  let (before, after) ← elabEdit old new
  let function (messages : Array (Position × String)) :=
    messages.filter (·.2.startsWith "after the children") |>.map (·.2)
  logInfo m!"function: {function before}, seedling is defined: {definedIn before "seedling"}\n\
    every child reused: \
      {sameStamp before after old new "Oaks" && sameStamp before after old new "Leaves"}\n\
    function: {function after}\n\
    oak is defined: {(definedIn after "oak").toList}, \
      seedling is defined: {definedIn after "seedling"}"

/- With `withoutModifyingEnv`, the environment is restored when `toResult` throws. -/
/--
info: error reported: true, oak is defined: [true, false], seedling is defined: [true]
-/
#test_msgs in
run_cmd do
  let text := (oakIn "blight" "in October").replace "{use}[oak] the"
    "{use}[oak] {use}[seedling] the"
  let (_, messages) ← elabEdit text text
  logInfo m!"error reported: {messages.any (·.2.contains "the leaves wilt")}, \
    oak is defined: {definedIn messages "oak"}, \
    seedling is defined: {definedIn messages "seedling"}"

/- With `withoutModifyingEnv`, the environment is restored when a child throws, also on reuse. -/
/--
info: exception reported: true
oak is defined after the directive: [false]
edit in the child that throws: first child reused: true, oak is defined after the directive: [false]
-/
#test_msgs in
run_cmd do
  let text (last : String) :=
    (oakIn "seedbed" last).replace "{use}[oak] in" "{throwPostponementException}[] in"
  let (old, new) := (text "in October", text "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"exception reported: {before.any (·.2.contains "postpone")}\n\
    oak is defined after the directive: {definedIn before "oak"}\n\
    edit in the child that throws: first child reused: {sameStamp before after old new "Oaks"}, \
      oak is defined after the directive: {definedIn after "oak"}"

/-- A directive with {lit}`withoutModifyingEnv` when it has more than two children. -/
@[directive]
public meta def hotbed : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents concat (withoutModifyingEnv := contents.size > 2)

/-
A directive's children are reused only when they ran with the same choice of `withoutModifyingEnv`,
also in a directive nested in it, and an edit gives the messages of the command line.
-/
/--
info: flag set: reused: false, oak is defined: [true, false], same as the command line: true
flag unset: reused: false, oak is defined: [true, true], same as the command line: true
flag kept: reused: true, oak is defined: [true, true], same as the command line: true
nested, flag set: reused: false, oak is defined: [true, false], same as the command line: true
nested, flag kept: reused: true, oak is defined: [true, false], same as the command line: true
-/
#test_msgs in
run_cmd do
  let two := oakIn "hotbed" "in October"
  let three := oakIn "hotbed" "in October.\n\nAcorns drop"
  -- The directive `grove` with the children of `oakIn`, followed by `more` in `hotbed`.
  let nested (more : String) := (oakIn "grove" "in October").replace ":::grove"
    "::::hotbed\n:::grove" |>.replace ".\n:::\n" s!".\n:::\n\n{more}::::\n"
  let edits := #[("flag set", two, three), ("flag unset", three, two),
    ("flag kept", two, oakIn "hotbed" "in the fall"),
    ("nested, flag set", nested "Acorns drop.\n\n", nested "Acorns drop.\n\nNuts fall.\n\n"),
    ("nested, flag kept", nested "Acorns drop.\n\nNuts fall.\n\n",
      nested "Acorns drop.\n\nNuts ripen.\n\n")]
  let lines ← edits.mapM fun (label, old, new) => do
    let (before, after) ← elabEdit old new
    return s!"{label}: reused: {sameStamp before after old new "Oaks"}, \
      oak is defined: {(definedIn after "oak").toList}, \
      same as the command line: {← sameAsCommandLine after new}"
  logInfo ("\n".intercalate lines.toList)

/-- Shows the hover of the constant that its text names, and elaborates to an empty inline. -/
@[role]
public meta def refer : RoleExpanderOf Unit
  | (), inlines => do
    let name := (inlinesToString (← getEnv) (inlines.map (·.raw))).toName
    let some text := inlines[0]? | throwError "a reference has text"
    addConstInfo text.raw name
    ``(Verso.Doc.Inline.concat #[])

/-- Whether the hover at {lit}`{refer}[oak]` in {name}`text` shows the type, or why it's missing. -/
meta def hoverOnOak (st : IncrementalState) (text : String) : IO String := do
  let pos := (text.find "oak] in").offset
  let some cmd := docsCommand st | return "no #docs command"
  let some tree := (toSnapshotTree cmd.elabSnap |>.findInfoTreeAtPos (FileMap.ofString text) pos
      (includeStop := true)).get
    | return "no info tree"
  let some i := (tree.hoverableInfoAtM? (m := Id) pos).run | return "no hoverable info"
  let some f ← i.info.fmtHover? i.ctx | return "no hover"
  return s!"shows the type: {(toString f.fmt).contains "oak : Nat"}"

/-- The document of {name}`oakIn` with {lit}`refer` in place of the directive's {lit}`use`. -/
meta def referenceIn (directive last : String) : String :=
  (oakIn directive last).replace "{use}[oak] in" "{refer}[oak] in"

/- With `withoutModifyingEnv`, hovers find an earlier child's definition, also on reuse. -/
/--
info: hover: shows the type: true
after an edit in the last child: shows the type: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (referenceIn "seedbed" "in October", referenceIn "seedbed" "in the fall")
  let before ← elabInput old none
  waitForAll (toSnapshotTree before.initialSnap)
  let after ← elabInput new (some before)
  waitForAll (toSnapshotTree after.initialSnap)
  logInfo m!"hover: {← hoverOnOak before old}\n\
    after an edit in the last child: {← hoverOnOak after new}"

/-- A directive that isn't incremental. -/
@[directive]
public meta def hedge : DirectiveExpanderOf Unit
  | (), contents => do ``(Verso.Doc.Block.concat #[$(← contents.mapM elabBlock),*])

/- The same hover inside a directive that isn't incremental. -/
/-- info: hover: shows the type: true -/
#test_msgs in
run_cmd do
  let text := (referenceIn "seedbed" "in October").replace ":::seedbed" "::::hedge\n:::seedbed"
    |>.replace ":::\n\nMoss" ":::\n::::\n\nMoss"
  let st ← elabInput text none
  waitForAll (toSnapshotTree st.initialSnap)
  logInfo m!"hover: {← hoverOnOak st text}"

/-! # Directives That Parse Error Recovery Left Partial -/

/-- Three paragraphs in a directive that opens with {name}`opener` and isn't closed. -/
meta def threeUnclosed (opener last : String) : String :=
  docs s!"{opener}\nOaks \{stamp}[] grow slowly.\n\nMoss covers the stones.\n\n\
    Leaves fall {last}.\n"

/-- Whether the paragraph that begins with {lit}`Oaks` reports a stamp among {name}`messages`. -/
meta def oaksStamped (messages : Array (Position × String)) (text : String) : Bool :=
  sameStamp messages messages text text "Oaks"

/- A directive without its closing delimiter runs its expander, with reuse. -/
/--
info: value has the label: true
first child reused: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (threeUnclosed ":::labelled \"Ferns\"" "in October",
    threeUnclosed ":::labelled \"Ferns\"" "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"value has the label: {after.any (·.2.contains "\"Ferns\"")}\n\
    first child reused: {sameStamp before after old new "Oaks"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/- A directive cut off by a parse error in its last child runs its expander, with reuse. -/
/--
info: first child reused: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  -- The role `{x}` without contents is an error that ends the directive's syntax.
  let text (last : String) :=
    s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Directives.Children\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n:::labelled \"Ferns\"\n\
    Oaks \{stamp}[] grow slowly.\n\nLeaves fall \{x} {last}.\n:::\n"
  let (old, new) := (text "in October", text "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"first child reused: {sameStamp before after old new "Oaks"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/- A directive without its name elaborates its blocks, with reuse. -/
/--
info: first child reused: true
value has the second child: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  -- The `{` after the name is an error on the opening line.
  let (old, new) := (threeInGrove "in October", threeInGrove "in the fall")
  let (old, new) := (old.replace ":::grove\n" ":::grove {oak\n",
    new.replace ":::grove\n" ":::grove {oak\n")
  let (before, after) ← elabEdit old new
  logInfo m!"first child reused: {sameStamp before after old new "Oaks"}\n\
    value has the second child: {after.any (·.2.contains "Moss covers the stones")}\n\
    same as the command line: {← sameAsCommandLine after new}"

/- With an incomplete argument, the expander runs if it accepts the complete arguments. -/
/--
info: flag without a name: value has the label: true, first child reused: true
named argument without its closing parenthesis: value has the label: true, first child reused: true
named argument without a value: children elaborated: false, argument error reported: false
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for (label, incomplete) in [("flag without a name", "\"Ferns\" +\n"),
      ("named argument without its closing parenthesis", "\"Ferns\" (extra := 1\n")] do
    let old := (twoIn "labelled" "Ferns").replace "\"Ferns\"\n" incomplete
    let new := old.replace "near" "by"
    let (before, after) ← elabEdit old new
    lines := lines.push s!"{label}: value has the label: {after.any (·.2.contains "\"Ferns\"")}, \
      first child reused: {sameStamp before after old new "Oaks"}"
  let text := (twoIn "labelled" "Ferns").replace "\"Ferns\"\n" "(label := \n"
  let (_, messages) ← elabEdit text text
  let rejected := s!"children elaborated: {oaksStamped messages text}, \
    argument error reported: {messages.any (·.2.contains "Positional argument")}"
  logInfo m!"{"\n".intercalate lines.toList}\nnamed argument without a value: {rejected}"

/- Without the closing delimiter, the directive's own errors are suppressed, its children's kept. -/
/--
info: argument error reported: false
error of the first child reported: true
-/
#test_msgs in
run_cmd do
  let (_, wrongArgument) ← elabEdit (threeUnclosed ":::labelled 5" "in October")
    (threeUnclosed ":::labelled 5" "in October")
  -- `hornbeam` isn't a role.
  let text := (threeUnclosed ":::grove" "in October").replace "{stamp}[]" "{hornbeam}[]"
  let (_, unknownRole) ← elabEdit text text
  logInfo m!"argument error reported: {wrongArgument.any (·.2.contains "Expected string")}\n\
    error of the first child reported: \
      {unknownRole.any (·.2.startsWith "No registered role `hornbeam`")}"

/- A change to the directive's name, or its appearance or loss, reuses no child. -/
/--
info: grove to copse: elaborated in both: true, first child reused: false
name appears: elaborated in both: true, first child reused: false
name lost: elaborated in both: true, first child reused: false
-/
#test_msgs in
run_cmd do
  let grove := threeInGrove "in October"
  -- The `{` after the name is an error on the opening line, and takes the place of a space.
  let named := twoIn "labelled" "Trees" |>.replace "\"Trees\"\n" "\"Trees\"  \n"
  let unnamed := named.replace "\"Trees\"  \n" "\"Trees\" {\n"
  let mut out := #[]
  for (what, old, new) in [("grove to copse", grove, grove.replace ":::grove" ":::copse"),
      ("name appears", unnamed, named), ("name lost", named, unnamed)] do
    let (before, after) ← elabEdit old new
    out := out.push s!"{what}: elaborated in both: \
      {oaksStamped before old && oaksStamped after new}, \
      first child reused: {sameStamp before after old new "Oaks"}"
  logInfo ("\n".intercalate out.toList)

/--
A {lit}`#doc` document with the blocks {name}`blocks` after {name}`header`, which can use the
directives of this module.
-/
meta def docWith (header blocks : String) : String :=
  s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Directives.Children\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n{header}{blocks}"

/-- Three paragraphs in the directive {lit}`grove`, the last of which ends with {name}`last`. -/
meta def threeStamped (last : String) : String :=
  s!":::grove\nOaks \{stamp}[] grow slowly.\n\nMoss \{stamp}[] covers the stones.\n\n\
    Leaves fall{last}.\n:::\n"

/--
A directive whose second child is a directive with two paragraphs, the last of which ends with
{name}`last`.
-/
meta def nestedStamped (last : String) : String :=
  s!"::::grove\nOaks \{stamp}[] grow slowly.\n\n:::copse\nMoss \{stamp}[] covers the stones.\n\n\
    Leaves fall{last}.\n:::\n::::\n"

/-
A parse error that appears in the last child of a top-level directive and then disappears makes
error recovery give the directive as a null node in between. The directive's earlier children are
reused in both steps.
-/
/--
info: top-level directive: recovered true, reused when the error appears true, when it disappears true
directive in a part: recovered true, reused when the error appears true, when it disappears true
nested directive: recovered true, reused when the error appears true, when it disappears true
-/
#test_msgs in
run_cmd do
  -- The role `{x}` without contents is an error that ends the directive's syntax.
  let mut out := #[]
  for (what, header, blocks) in [("top-level directive", "", threeStamped),
      ("directive in a part", "# Grove\n\n", threeStamped),
      ("nested directive", "", nestedStamped)] do
    let result ← acrossRecovery (docWith header (blocks "")) (docWith header (blocks " {x}"))
      ["Oaks", "Moss"]
    out := out.push s!"{what}: {result}"
  logInfo ("\n".intercalate out.toList)

open PartElabM in
/-- Adds the directive {name}`v` to the current part with {name}`Incremental.ChildrenThen.elab`. -/
meta def addChildren (v : Doc.DirectiveView) : PartElabM Unit := do
  let children := Incremental.elabChildrenThen v.content concat
  elabAndAddBlock (liftDocElabM (children.elab v.stx))

/-- An incremental part command for the directive {lit}`garden`. -/
@[part_command Lean.Doc.Parser.Block.directive, incremental]
public meta def garden : PartCommand
  | .directive v => do
    unless v.name.getId == `garden do throwUnsupportedSyntax
    addChildren v
  | _ => throwUnsupportedSyntax

/-- The part command {name}`garden` for the directive {lit}`weeds`, without the attribute. -/
@[part_command Lean.Doc.Parser.Block.directive]
public meta def weeds : PartCommand
  | .directive v => do
    unless v.name.getId == `weeds do throwUnsupportedSyntax
    addChildren v
  | _ => throwUnsupportedSyntax

/-- An incremental part command for {lit}`tulip` and {lit}`lilac` that defines the name. -/
@[part_command Lean.Doc.Parser.Block.directive, incremental]
public meta def flowerbed : PartCommand
  | .directive v => do
    let name := v.name.getId
    unless name == `tulip || name == `lilac do throwUnsupportedSyntax
    defineZero name
    addChildren v
  | _ => throwUnsupportedSyntax

/- A change to the name reuses no child, also when the same part command accepts both names. -/
/-- info: first child reused: false, tulip is defined: [false] -/
#test_msgs in
run_cmd do
  let old := (threeInGrove "in October").replace ":::grove" ":::tulip"
    |>.replace "grow slowly" "grow {use}[tulip] slowly"
  let new := old.replace ":::tulip" ":::lilac"
  let (before, after) ← elabEdit old new
  logInfo m!"first child reused: {sameStamp before after old new "Oaks"}, \
    tulip is defined: {definedIn after "tulip"}"

/- An incremental part command elaborates a directive without its closing delimiter, with reuse. -/
/--
info: value has the second child: true
first child reused: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (threeUnclosed ":::garden" "in October", threeUnclosed ":::garden" "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"value has the second child: {after.any (·.2.contains "Moss covers the stones")}\n\
    first child reused: {sameStamp before after old new "Oaks"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/- A part command without the attribute `incremental` gets an error that names it. -/
/--
info: language server: [`Verso.Tests.Incremental.Directives.Children.weeds` elaborates children with `Incremental.ChildrenThen.elab` and doesn't have the attribute `incremental`. Add the attribute `incremental` to `Verso.Tests.Incremental.Directives.Children.weeds`.]
command line: [`Verso.Tests.Incremental.Directives.Children.weeds` elaborates children with `Incremental.ChildrenThen.elab` and doesn't have the attribute `incremental`. Add the attribute `incremental` to `Verso.Tests.Incremental.Directives.Children.weeds`.]
-/
#test_msgs in
run_cmd do
  -- The part command's namespace isn't open, so the error gives its full name.
  let text := "#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n:::weeds\n\
    Oaks grow slowly.\n\nLeaves fall in October.\n:::\n:::::::\n"
  let st ← elabInput text none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  let errors (messages : Array (String)) := messages.filter (·.contains "incremental")
  logInfo m!"language server: {errors ((← reportedAt tree).map (·.2))}\n\
    command line: {errors ((← elabCommandLine text).map (·.2))}"

/-- The arguments of a directive, without a {name}`FromArgs` instance. -/
public structure Unparsed where
  tree : String

/- An incremental directive without a `FromArgs` instance gets the missing instance's error. -/
/--
error: failed to synthesize
  FromArgs Unparsed DocElabM

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#test_msgs in
@[directive]
public meta def unparsed : IncrementalDirectiveExpanderOf Unparsed
  | _, contents => return Incremental.elabChildrenThen contents concat

/-- An incremental directive expander for the directive {lit}`markedGrove`. -/
@[directive_expander markedGrove]
public meta def markedGrove : IncrementalDirectiveExpander
  | _, contents => return Incremental.elabChildrenThen contents concat

/--
Adds the definition {lit}`markerOfRejectedDirectiveExpander` for a directive whose content contains
"marker", and then rejects the directive.
-/
@[directive_expander markedGrove]
public meta def addMarkerDefinitionThenRejectDirective : DirectiveExpander
  | _, contents => do
    if contents.any fun b => (b.raw.reprint.getD "").contains "marker" then
      unless (← getEnv).contains `markerOfRejectedDirectiveExpander do
        defineZero `markerOfRejectedDirectiveExpander
    throwUnsupportedSyntax

/-- An incremental part command for the directive {lit}`markedGarden`. -/
@[part_command Lean.Doc.Parser.Block.directive, incremental]
public meta def markedGarden : PartCommand
  | .directive v => do
    unless v.name.getId == `markedGarden do throwUnsupportedSyntax
    addChildren v
  | _ => throwUnsupportedSyntax

/--
Adds the definition {lit}`markerOfRejectedPartCommand` for a directive whose content contains
"marker", and then rejects the directive.
-/
@[part_command Lean.Doc.Parser.Block.directive]
public meta def addMarkerDefinitionThenRejectPartCommand : PartCommand
  | .directive v => do
    if v.content.any fun b => (b.raw.reprint.getD "").contains "marker" then
      unless (← getEnv).contains `markerOfRejectedPartCommand do
        defineZero `markerOfRejectedPartCommand
    throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and {name}`new` without them,
and returns the messages of both elaborations of {name}`new` that mention {name}`name`.
-/
meta def mentionsAfterEditAndFresh (old new name : String) :
    CommandElabM (Array String × Array String) := do
  let (_, after) ← elabEdit old new
  let fresh ← elabInput new none
  let freshTree := toSnapshotTree fresh.initialSnap
  waitForAll freshTree
  let mentions (ms : Array (Position × String)) := ms.filterMap fun (_, m) =>
    if m.contains name then some m else none
  return (mentions after, mentions (← reportedAt freshTree))

/-
After an edit in the second child of a directive, the first child is reused when a directive
expander or a part command before the incremental one rejects the directive. It is reused also when
the rejecting one added a definition first. The definition isn't present, and the messages and the
document's value equal those of a fresh elaboration.
-/
/--
info: directive expander, added a definition: first child reused true, definition present false, same as fresh true
directive expander, didn't add a definition: first child reused true, definition present false, same as fresh true
part command, added a definition: first child reused true, definition present false, same as fresh true
part command, didn't add a definition: first child reused true, definition present false, same as fresh true
-/
#test_msgs in
run_cmd withoutModifyingEnv do
  let mut lines := #[]
  for (site, directive, definition) in [
      ("directive expander", "markedGrove", "markerOfRejectedDirectiveExpander"),
      ("part command", "markedGarden", "markerOfRejectedPartCommand")] do
    let input (second : String) :=
      docs s!":::{directive}\nOaks \{stamp}[] grow slowly.\n\nMoss {second}.\n:::\n" ++
        s!"\n#check {definition}\n"
    for (label, second) in [("added a definition", "leaves a marker"),
        ("didn't add a definition", "covers the stones")] do
      let old := input "spreads"
      let new := input second
      let (before, after) ← elabEdit old new
      let fresh ← elabInput new none
      let freshTree := toSnapshotTree fresh.initialSnap
      waitForAll freshTree
      let present := after.any (·.2.startsWith s!"{definition} : Nat")
      let same := withoutTimes after == withoutTimes (← reportedAt freshTree)
      lines := lines.push s!"{site}, {label}: first child reused \
        {sameStamp before after old new "Oaks"}, definition present {present}, same as fresh {same}"
  logInfo m!"{"\n".intercalate lines.toList}"

/-- Logs whether the context has the syntax of a directive, and elaborates to an empty inline. -/
@[role]
public meta def logWhetherDirectiveSyntaxIsVisible : RoleExpanderOf Unit
  | (), _ => do
    logInfo m!"directive syntax visible: {(← readThe DocElabContext).directive?.isSome}"
    ``(Verso.Doc.Inline.concat #[])

/--
A raw incremental directive expander that elaborates its children with a direct call to
{name}`Incremental.ChildrenThen.elab`.
-/
@[directive_expander callChildrenThenElab, incremental]
public meta def callChildrenThenElab : DirectiveExpander
  | _, contents => do
    let some stx := (← readThe DocElabContext).directive?
      | throwError "The directive's syntax isn't available"
    return #[← (Incremental.elabChildrenThen contents concat).elab stx]

/-
The children of an incremental directive don't observe the directive's syntax, with a typed expander
and with a raw one that calls {name}`Incremental.ChildrenThen.elab`.
-/
/--
info: grove: #[(6, directive syntax visible: false)]
callChildrenThenElab: #[(6, directive syntax visible: false)]
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for name in ["grove", "callChildrenThenElab"] do
    let messages ← elabCommandLine
      (docs s!":::{name}\nOaks \{logWhetherDirectiveSyntaxIsVisible}[] grow slowly.\n:::\n")
    lines := lines.push s!"{name}: {messages.filter (·.2.startsWith "directive syntax")}"
  logInfo m!"{"\n".intercalate lines.toList}"

/--
A directive that defines {lit}`fourColonFence` when its opening delimiter has four colons, and
elaborates its children.
-/
@[directive]
public meta def fenced : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let some stx := (← readThe DocElabContext).directive?
      | throwError "The directive's syntax isn't available"
    if stx[0][0].getAtomVal == "::::" && !(← getEnv).contains `fourColonFence then
      defineZero `fourColonFence
    return Incremental.elabChildrenThen contents concat

/-
After an edit to the opening delimiter of a directive, a child that observes what the expander did
with the delimiter isn't reused.
-/
/--
info: after the edit: [true]
fresh: [true]
-/
#test_msgs in
run_cmd withoutModifyingEnv do
  -- The edit keeps the positions of the children.
  let input (opener closer : String) := docs
    s!"{opener}fenced\nOaks \{use}[fourColonFence] grow slowly.\n\nLeaves fall.\n{closer}\n"
  let (after, fresh) ←
    mentionsAfterEditAndFresh (input "::: " ":::") (input "::::" "::::") "fourColonFence"
  let defined (ms : Array String) := ms.filterMap (·.dropPrefix? "fourColonFence is defined: ")
  logInfo m!"after the edit: {defined after}\nfresh: {defined fresh}"

/--
A directive whose {lit}`toResult` defines {lit}`tempOak` and adds a hover for it at the directive,
with {lit}`withoutModifyingEnv`.
-/
@[directive]
public meta def oakHover : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let ref ← getRef
    return Incremental.elabChildrenThen contents (withoutModifyingEnv := true) fun xs => do
      defineZero `tempOak
      addConstInfo ref `tempOak
      concat xs

/-
A hover added by `toResult` with `withoutModifyingEnv` finds the constant that `toResult` defined.
-/
/-- info: hovers on tempOak that find it: [true] -/
#test_msgs in
run_cmd withoutModifyingEnv do
  modify fun s => { s with infoState := { enabled := true, trees := {} } }
  let input := "#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n\
    :::Verso.Tests.Incremental.Directives.Children.oakHover\nOaks grow.\n:::\n:::::::\n"
  let .ok stx := Parser.runParserCategory (← getEnv) `command input
    | throwError "The input doesn't parse"
  elabCommand stx
  let found := (← get).infoState.trees.toArray.flatMap fun t =>
    (t.collectNodesBottomUp fun ctx info _ acc => match info with
      | .ofTermInfo ti => if ti.expr.isConstOf `tempOak then ctx.env.contains `tempOak :: acc
        else acc
      | _ => acc).toArray
  logInfo m!"hovers on tempOak that find it: {found}"

/-- The result type of an incremental directive's expander, under another name. -/
public abbrev IncrementalDirectiveBody := DocElabM Incremental.ChildrenThen

/-- A directive whose expander's result type is {name}`IncrementalDirectiveBody`. -/
@[directive]
public meta def coppice : Unit → Array Lean.Doc.VersoBlock → IncrementalDirectiveBody
  | (), contents => return Incremental.elabChildrenThen contents concat

/-
A directive whose expander's result type unfolds to that of an incremental directive is incremental.
-/
/-- info: first child reused: true -/
#test_msgs in
run_cmd do
  let (old, new) :=
    ((threeInGrove "in October").replace ":::grove" ":::coppice",
      (threeInGrove "in the fall").replace ":::grove" ":::coppice")
  let (before, after) ← elabEdit old new
  logInfo m!"first child reused: {sameStamp before after old new "Oaks"}"

/-! # Children in Priority Order -/

/-- A code block that defines each of its lines as a constant and logs a stamp at its contents. -/
@[code_block]
public meta def plant : CodeBlockExpanderOf Unit
  | (), str => do
    for line in str.getVersoCodeBlock.splitOn "\n" do
      unless line.isEmpty do defineZero line.toName
    logInfoAt str m!"stamped at {← IO.monoNanosNow}"
    ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock))

/-- Priority 1 for a code block {name}`plant`, and 0 for every other block. -/
meta def plantsFirst (b : Lean.Doc.VersoBlock) : CallbackM Nat :=
  return if (Lean.Doc.CodeBlockView.of b).any (·.name?.any (·.getId == `plant)) then 1 else 0

/-- A directive that elaborates its {name}`plant` blocks first. -/
@[directive]
public meta def plantsEarly : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat (priority := plantsFirst)

/--
A {name}`plantsEarly` with {lit}`withoutModifyingEnv` that logs whether {lit}`ash` is defined in
{lit}`toResult` and in its cleanup.
-/
@[directive]
public meta def plantsScoped : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let logAsh (stage : String) := do
      logInfo m!"{stage}: ash is defined: {(← getEnv).contains `ash}"
    let toResult (xs : Term) := do logAsh "after the children"; concat xs
    return Incremental.elabChildrenThen contents toResult (cleanup := logAsh "cleanup")
      (withoutModifyingEnv := true) (priority := plantsFirst)

/-- A code block that does what {name}`plant` does, under a different name of the same length. -/
@[code_block]
public meta def plank : CodeBlockExpanderOf Unit
  | (), str => plant () str

/--
Prose P1, code C1, prose P2, code C2 and prose P3 in {name}`plantsEarly`, where P1 uses
{name}`used` and C2 defines {lit}`elm`; the other parameters change each child's text or C1's name.
-/
meta def fiveEarly (p1 := "Oaks") (c1 := "birch") (p2 := "covers the stones") (c2 := "elm")
    (p3 := "in October") (used := "elm") (c1Name := "plant") : String :=
  docs s!":::plantsEarly\n{p1} \{stamp}[] grow beside \{use}[{used}] trees.\n\n\
    ```{c1Name}\n{c1}\n```\n\nMoss \{stamp}[] {p2}.\n\n```plant\n{c2}\n```\n\n\
    Leaves \{stamp}[] fall {p3}.\n:::\n"

/-- The children of {name}`fiveEarly`, each with a piece of text on its stamp's line. -/
meta def fiveParts : List (String × String) :=
  [("P1", "grow beside"), ("C1", "birch"), ("P2", "Moss"), ("C2", "elm\n"), ("P3", "Leaves")]

/-- The line of the first occurrence of {name}`part` in {name}`text`. -/
meta def lineOf (text part : String) : Nat :=
  ((FileMap.ofString text).toPosition (text.find part).offset).line

/-- The rest of a message that starts with {name}`start` on the line of {name}`part`. -/
meta def messageOn? (messages : Array (Position × String)) (text part start : String) :
    Option String :=
  messages.findSome? fun (p, m) =>
    if p.line == lineOf text part then (m.dropPrefix? start).map (·.copy) else none

/-- The time of the stamp on the line of the first occurrence of {name}`part` in {name}`text`. -/
meta def stampTime? (messages : Array (Position × String)) (text part : String) : Option Nat :=
  (messageOn? messages text part "stamped at ").bind (·.toNat?)

/- Children are elaborated by descending priority, and `toResult` receives them in source order. -/
/--
info: order of elaboration: [C1, C2, P1, P2, P3]
value in source order: true
-/
#test_msgs in
run_cmd do
  let text := fiveEarly
  let (messages, _) ← elabEdit text text
  let times := fiveParts.filterMap fun (name, part) => (name, ·) <$> stampTime? messages text part
  let order := times.toArray.qsort (·.2 < ·.2) |>.map (·.1)
  let some (_, value) := messages.find? (·.2.contains "Block.concat") | logInfo "no value"
  -- `{use}[elm]` elaborates to an empty inline, so `elm` in the value is C2's code.
  let pieces := ["Oaks", "birch", "Moss", "elm", "Leaves"]
  let positions := pieces.map fun p => (value.find p).offset
  let inOrder := pieces.all (fun p => value.contains p) && decide (positions.Pairwise (· < ·))
  logInfo m!"order of elaboration: {order}\nvalue in source order: {inOrder}"

/- A paragraph uses a constant that a later code block with a higher priority defines. -/
/--
info: language server: [elm is defined: true]
command line: [elm is defined: true]
-/
#test_msgs in
run_cmd do
  let text := fiveEarly
  let (_, messages) ← elabEdit text text
  let defined (messages : List String) := messages.filter (·.startsWith "elm is defined")
  logInfo m!"language server: {defined (messages.map (·.2)).toList}\n\
    command line: {defined ((← elabCommandLine text).map (·.2)).toList}"

/-- The children of {name}`fiveEarly` with the same stamp in {name}`before` and {name}`after`. -/
meta def reusedAmong (before after : Array (Position × String)) (old new : String) : List String :=
  fiveParts.filterMap fun (name, part) =>
    if sameStamp before after old new part then some name else none

/-- The children of {name}`fiveEarly` that an edit from {name}`old` to {name}`new` reuses. -/
meta def reusedOfFive (old new : String) : CommandElabM (List String) := do
  let (before, after) ← elabEdit old new
  return reusedAmong before after old new

/- Children elaborated as C1, C2, P1, P2, P3 are reused along that order. -/
/--
info: edit in P3: reused [P1, C1, P2, C2]
edit in C2: reused [C1]
edit in C1: reused []
edit in P2, changing its length: reused [C1]
edit in P1, changing its length: reused []
-/
#test_msgs in
run_cmd do
  let old := fiveEarly
  let edits := [("P3", fiveEarly (p3 := "in the fall")), ("C2", fiveEarly (c2 := "elm\nyew")),
    ("C1", fiveEarly (c1 := "birch\nhazel")),
    ("P2, changing its length", fiveEarly (p2 := "covers the old stones")),
    ("P1, changing its length", fiveEarly (p1 := "Tall oaks"))]
  let mut out := #[]
  for (what, new) in edits do
    out := out.push s!"edit in {what}: reused {← reusedOfFive old new}"
  logInfo ("\n".intercalate out.toList)

/- A code block in place of P3 comes after C2 in the order, so C1 and C2 are reused. -/
/-- info: reused [C1, C2] -/
#test_msgs in
run_cmd do
  let new := fiveEarly.replace "Leaves {stamp}[] fall in October." "```plant\nash\n```"
  logInfo m!"reused {← reusedOfFive fiveEarly new}"

/- Renaming C1 at the same length moves it after P1 in the order, as on the command line. -/
/--
info: P1: birch is defined: false
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (fiveEarly (used := "birch"), fiveEarly (used := "birch") (c1Name := "plank"))
  let (_, after) ← elabEdit old new
  let reference := messageOn? after new "grow beside" "birch is defined: "
  logInfo m!"P1: birch is defined: {reference.getD "no message"}\n\
    same as the command line: {← sameAsCommandLine after new}"

/-- {name}`reusedOfFive`, and whether the messages are on the lines of a fresh elaboration. -/
meta def reusedOfFiveWithLines (old new : String) : CommandElabM (List String × Bool) := do
  let (before, after) ← elabEdit old new
  let fresh := toSnapshotTree (← elabInput new none).initialSnap
  waitForAll fresh
  let sameLines := withoutTimes after == withoutTimes (← reportedAt fresh)
  return (reusedAmong before after old new, sameLines)

/- An edit of the same length in P1 reuses C1 and C2 when the later children keep their lines. -/
/--
info: a space in P1 replaced by a line break: reused [], same lines: true
P1 split into two paragraphs: reused [], same lines: true
a word in P1 replaced by a word of the same length: reused [C1, C2], same lines: true
-/
#test_msgs in
run_cmd do
  let edits := [
    ("a space in P1 replaced by a line break", fiveEarly.replace "grow beside" "grow\nbeside"),
    -- The replacement has the length of `grow beside`.
    ("P1 split into two paragraphs", fiveEarly.replace "grow beside" "grow.\n\nNear"),
    ("a word in P1 replaced by a word of the same length",
      fiveEarly.replace "grow beside" "grow around")]
  let mut out := #[]
  for (what, new) in edits do
    let (reused, sameLines) ← reusedOfFiveWithLines fiveEarly new
    out := out.push s!"{what}: reused {reused}, same lines: {sameLines}"
  logInfo ("\n".intercalate out.toList)

/- An unclosed directive with priorities elaborates and reuses its children in their order. -/
/--
info: P1: elm is defined: true
reused [P1, C1, P2, C2]
same as the command line: true
-/
#test_msgs in
run_cmd do
  let unclosed (p3 : String) := (fiveEarly (p3 := p3)).replace s!"{p3}.\n:::\n" s!"{p3}.\n"
  let (old, new) := (unclosed "in October", unclosed "in the fall")
  let (before, after) ← elabEdit old new
  let reference := messageOn? after new "grow beside" "elm is defined: "
  logInfo m!"P1: elm is defined: {reference.getD "no message"}\n\
    reused {reusedAmong before after old new}\n\
    same as the command line: {← sameAsCommandLine after new}"

/-
For an edit in a directive with priorities, the reuse benchmark's reused size is the size of the
children that are reused according to their trace records, and its reusable size is at least as
large.
-/
/--
info: edit in C1: reused size from the trace records: true, reusable at least reused: true
edit in C2: reused size from the trace records: true, reusable at least reused: true
edit in P1: reused size from the trace records: true, reusable at least reused: true
-/
#test_msgs in
run_cmd do
  let opts := (← serverOptions).setBool `trace.Elab.Verso.blocks true
    |>.setBool `trace.Elab.reuse true
  let diagnostics (st : IncrementalState) := do
    let tree := toSnapshotTree st.initialSnap
    waitForAll tree
    return (← reportedAt tree).map fun (p, m) =>
      ({ pos := ⟨p.line - 1, p.column⟩, severity := "info", text := m } :
        VersoGen.Server.TextDiagnostic)
  -- Each edit keeps the length of the text, so that the children after it keep their positions.
  let edits := [("C1", fiveEarly (c1 := "hazel")), ("C2", fiveEarly (c2 := "yew")),
    ("P1", fiveEarly.replace "grow beside" "grow around")]
  let mut out := #[]
  for (what, new) in edits do
    let before ← elabInputWith opts fiveEarly none
    let prev ← diagnostics before
    let after ← diagnostics (← elabInputWith opts new (some before))
    let measured := VersoGen.Server.measureEdit (VersoGen.Server.blockOutlines prev) prev new after
      (fiveEarly.firstDiffPos new)
    let { reused, reusable, .. } := measured.result
    -- The children of `fiveEarly` don't contain children of their own.
    let recorded := Verso.Doc.Concrete.ReuseMeasure.totalSize
      (VersoGen.Server.childrenReused prev after)
    out := out.push s!"edit in {what}: reused size from the trace records: {reused == recorded}, \
      reusable at least reused: {decide (reused ≤ reusable)}"
  logInfo ("\n".intercalate out.toList)

/--
Prose that uses {lit}`elm`, code that defines {lit}`elm`, prose that defines {lit}`ash` and code
that defines {lit}`fir` in {name}`plantsScoped`, whose closer follows {name}`gap`, then a paragraph
that uses {lit}`ash` and {lit}`elm`.
-/
meta def fourScoped (gap : String) : String :=
  docs s!":::plantsScoped\nOaks \{stamp}[] grow beside \{use}[elm] trees.\n\n\
    ```plant\nelm\n```\n\nMoss \{stamp}[] covers the \{define}[ash] stones.\n\n\
    ```plant\nfir\n```\n{gap}:::\n\nLeaves \{stamp}[] fall near \{use}[ash] \{use}[elm] trees.\n"

/-
With priorities and `withoutModifyingEnv`, a child sees an earlier child's definition in the order,
`toResult` sees every child's, and none remains after the directive, also when every child is
reused.
-/
/--
info: first paragraph: elm is defined: [true, true]
every child reused: true
after the children: ash is defined: [true, true]
cleanup: ash is defined: [false, false]
after the directive: ash is defined: [false, false], elm is defined: [false, false]
-/
#test_msgs in
run_cmd do
  -- The blank line before the closing delimiter changes the directive and none of its children.
  let (old, new) := (fourScoped "", fourScoped "\n")
  let (before, after) ← elabEdit old new
  let reused := ["Oaks", "elm\n", "Moss", "fir"].all (sameStamp before after old new ·)
  let both (f : Array (Position × String) → String → Option String) :=
    [f before old, f after new].map (·.getD "no message")
  let logged (stage : String) := both fun messages _ =>
    messages.findSome? (·.2.dropPrefix? s!"{stage}: ash is defined: " |>.map (·.copy))
  logInfo m!"first paragraph: elm is defined: {both (messageOn? · · "Oaks" "elm is defined: ")}\n\
    every child reused: {reused}\n\
    after the children: ash is defined: {logged "after the children"}\n\
    cleanup: ash is defined: {logged "cleanup"}\n\
    after the directive: ash is defined: {both (messageOn? · · "Leaves" "ash is defined: ")}, \
      elm is defined: {both (messageOn? · · "Leaves" "elm is defined: ")}"

/-- Whether {name}`b` is a code block {name}`plant`. -/
meta def isPlant (b : Lean.Doc.VersoBlock) : Bool :=
  (Lean.Doc.CodeBlockView.of b).any (·.name?.any (·.getId == `plant))

/--
Priority 1 for a code block {name}`plant` when {lit}`ash` resolves to a constant, and 0 otherwise.
-/
meta def plantsFirstWhenAshResolves (b : Lean.Doc.VersoBlock) : CallbackM Nat := do
  return if isPlant b && (← CallbackM.resolveConst? (mkIdent `ash)).isSome then 1 else 0

/--
Priority 1 for a code block {name}`plant` when the environment contains {lit}`ash`, and 0
otherwise.
-/
meta def plantsFirstWhenAshIsDefined (b : Lean.Doc.VersoBlock) : CallbackM Nat := do
  return if isPlant b && (← CallbackM.getEnv).contains `ash then 1 else 0

/-- A directive that elaborates its {name}`plant` blocks first when {lit}`ash` resolves. -/
@[directive]
public meta def plantsEarlyWhenAshResolves : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents concat (priority := plantsFirstWhenAshResolves)

/-- A directive that elaborates its {name}`plant` blocks first when {lit}`ash` is defined. -/
@[directive]
public meta def plantsEarlyWhenAshIsDefined : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents concat (priority := plantsFirstWhenAshIsDefined)

/-
A priority callback that resolves a name and one that reads the environment observe the constants
defined before the directive, after an edit with reuse and in a fresh elaboration.
-/
/--
info: plantsEarlyWhenAshResolves: after the edit: [elm is defined: true], fresh: [elm is defined: true]
---
info: plantsEarlyWhenAshIsDefined: after the edit: [elm is defined: true], fresh: [elm is defined: true]
-/
#test_msgs in
run_cmd withoutModifyingEnv do
  for directive in ["plantsEarlyWhenAshResolves", "plantsEarlyWhenAshIsDefined"] do
    let input (how : String) := docs s!"```plant\nash\n```\n\n:::{directive}\n\
      Oaks \{use}[elm] grow {how}.\n\n```plant\nelm\n```\n:::\n"
    let (after, fresh) ← mentionsAfterEditAndFresh (input "slowly") (input "quickly")
      "elm is defined"
    logInfo m!"{directive}: after the edit: {after}, fresh: {fresh}"
