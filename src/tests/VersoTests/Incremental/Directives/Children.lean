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

set_option doc.verso true

/-!
Tests of the elaboration and reuse of the children of incremental directives, also of directives
that parse error recovery left partial.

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
