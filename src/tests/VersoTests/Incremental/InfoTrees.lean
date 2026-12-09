/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import VersoManual
meta import Lean.Elab.Frontend
meta import VersoManual
meta import Lean.Language.Lean.Util
public meta import VersoTests.Incremental.DocsCommandSnapshots
meta import all VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Progress
meta import VersoTests.Incremental.Promises
meta import VersoTests.Incremental.Extraction.Orchard

set_option doc.verso true

/-!
Tests of the info trees that the snapshots of a document report to the language server. Requests
such as hovers read the info nodes of an element from them. A failure means that an element's info
nodes are reported more often than needed, which costs time and memory in large documents, or that
the commands' final info trees lose them.

The tests elaborate documents with Lean's incremental processing of commands under the options of
the language server. They count the info nodes of a {lit}`lean` role in each kind of block and of
proofs that are elaborated asynchronously, and look up the term info of a {lit}`#docs` command's
genre and name.
-/

namespace Verso.Tests.Incremental.InfoTrees

open Lean Elab Command Language Language.Lean
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Progress (whilePaused)
open Verso.Tests.Incremental.Promises (waitInTime)

/--
The info trees that the snapshots of {name}`st` report, which the language server's requests read.
-/
public meta def reportedInfoTrees (st : IncrementalState) : IO (Array InfoTree) := do
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return tree.getAll.filterMap (·.infoTree?)

/-- The info trees of the final states of the commands from {name}`s` on. -/
public meta partial def finalInfoTrees (s : CommandParsedSnapshot) : Array InfoTree :=
  let here := s.elabSnap.infoTreeSnap.get.infoTree?.toArray
  here ++ (s.nextCmdSnap?.map (finalInfoTrees ·.get)).getD #[]

/-- The number of term info nodes in an info tree whose syntax is an identifier at {name}`pos`. -/
public meta partial def identifierNodes (pos : String.Pos.Raw) : InfoTree → Nat
  | .context _ t => identifierNodes pos t
  | .hole _ => 0
  | .node info children =>
    let here := match info with
      | .ofTermInfo ti => if ti.stx.isIdent && ti.stx.getPos? == some pos then 1 else 0
      | _ => 0
    children.foldl (· + identifierNodes pos ·) here

/-- Blocks that each contain one {lit}`lean` role on {name}`Nat.succ`, with the role's label. -/
meta def roleBlocks : List (String × String) := [
  ("paragraph", "A paragraph {lean}`Nat.succ 1`.\n\n"),
  ("item", "* An item {lean}`Nat.succ 2`.\n\n"),
  ("nested item", "* Outer.\n\n  * Inner {lean}`Nat.succ 3`.\n\n"),
  ("quote", "> Quoted {lean}`Nat.succ 4`.\n\n"),
  ("directive", ":::Verso.Genre.Manual.paragraph\nIn a directive {lean}`Nat.succ 5`.\n:::\n\n"),
  ("quote in an item in a directive",
    ":::Verso.Genre.Manual.paragraph\n* Item:\n\n  > Deep {lean}`Nat.succ 6`.\n:::\n\n")]

/--
The number of term info nodes of the identifier in each role of {name}`roleBlocks`, among the info
trees that the snapshots of the elaboration of {name}`input` report and in the commands' final info
trees. The role on {lit}`Nat.succ (i + 1)` has the label number {lit}`i` of {name}`labels`.
-/
meta def roleNodeCounts (input : String) (labels := roleBlocks.map (·.1)) :
    CommandElabM String := do
  let st ← elabInput input none
  let reported ← reportedInfoTrees st
  let final := finalInfoTrees st.initialSnap
  let lines := labels.zipIdx.filterMap fun (label, i) =>
    (input.find? s!"Nat.succ {i + 1}`").map fun p =>
      let count (ts : Array InfoTree) := ts.foldl (· + identifierNodes p.offset ·) 0
      s!"{label}: reported {count reported}, in final states {count final}"
  return String.intercalate "\n" lines

/-- A {lit}`#docs` document of the manual genre with the given blocks. -/
meta def manualDocs (blocks : String) : String :=
  s!"open Verso.Genre.Manual.InlineLean\n\n\
    #docs (Verso.Genre.Manual) leanDoc \"Lean\" :=\n:::::::\n{blocks}:::::::\n"

/-
An info node in a top-level block of a `#docs` document, in a list item, in a nested list item, in a
quote, in a directive and in a quote in a list item in a directive is in two of the reported info
trees: in the one of the snapshot of the innermost child that contains it, and in the one of the
document's command.
-/
/--
info: paragraph: reported 2, in final states 1
item: reported 2, in final states 1
nested item: reported 2, in final states 1
quote: reported 2, in final states 1
directive: reported 2, in final states 1
quote in an item in a directive: reported 2, in final states 1
-/
#test_msgs in
run_cmd do
  logInfo (← roleNodeCounts (manualDocs (String.join (roleBlocks.map (·.2)))))

/--
A directive with 70 paragraphs, whose first 64 are a chunk. The first paragraph, the 64th and the
67th each contain a {lit}`lean` role.
-/
meta def chunkedDirective : String :=
  let role := [(0, 1), (63, 2), (66, 3)]
  let paragraph (i : Nat) := match role.lookup i with
    | some k => s!"Moss \{lean}`Nat.succ {k}` grows.\n\n"
    | none => "Moss grows.\n\n"
  s!":::Verso.Genre.Manual.paragraph\n{String.join ((List.range 70).map paragraph)}:::\n\n"

/-
An info node in a child of a directive whose children are in a chunk is in two of the reported info
trees, as in a directive without chunks: in the one of the child's snapshot, and in the one of the
document's command. The child is the chunk's first child, its last child, whose snapshot compiles
the chunk, or a child after the chunk.
-/
/--
info: first child of the chunk: reported 2, in final states 1
last child of the chunk: reported 2, in final states 1
after the chunk: reported 2, in final states 1
-/
#test_msgs in
run_cmd do
  logInfo (← roleNodeCounts (manualDocs chunkedDirective)
    ["first child of the chunk", "last child of the chunk", "after the chunk"])

/--
A directive with extraction whose piece and a paragraph of its body each contain a {lit}`lean` role.
The piece is a paragraph that begins with {lit}`Whole`.
-/
meta def extractingDirective : String :=
  ":::Verso.Tests.Incremental.Extraction.Orchard.orchard (whole := 1)\n\
    Whole {lean}`Nat.succ 1` oaks.\n\nMoss {lean}`Nat.succ 2` grows.\n:::\n\n"

/-
An info node in a piece of a directive with extraction, or in a block of its body, is in two of the
reported info trees, as in a directive without extraction: in the one of the piece's snapshot or the
block's, and in the one of the document's command.
-/
/--
info: piece: reported 2, in final states 1
body: reported 2, in final states 1
-/
#test_msgs in
run_cmd do
  logInfo (← roleNodeCounts (manualDocs extractingDirective) ["piece", "body"])

/-- A {lit}`#doc` document of the manual genre with the given blocks. -/
meta def manualDoc (blocks : String) : String :=
  s!"open Verso.Genre.Manual.InlineLean Verso.Tests.Incremental.Progress\n\n\
    #doc (Verso.Genre.Manual) \"Lean\" =>\n\n{blocks}"

/-
In a `#doc` document, an info node in a top-level block that isn't the document's last block is in
one of the reported info trees, the one of the block's command. An info node in a child of a list, a
quote or a directive is in two of them, as in a `#docs` document.
-/
/--
info: paragraph: reported 1, in final states 1
item: reported 2, in final states 1
nested item: reported 2, in final states 1
quote: reported 2, in final states 1
directive: reported 2, in final states 1
quote in an item in a directive: reported 2, in final states 1
-/
#test_msgs in
run_cmd do
  logInfo (← roleNodeCounts (manualDoc (String.join (roleBlocks.map (·.2)) ++ "The end.\n")))

/--
The first command from {name}`s` on with a range, trailing whitespace included, that contains
{name}`pos`.
-/
meta partial def commandAt (text : FileMap) (pos : String.Pos.Raw) (s : CommandParsedSnapshot) :
    Option CommandParsedSnapshot :=
  match s.stx.getRangeWithTrailing? (canonicalOnly := true) with
  | some r => if text.rangeContainsHoverPos r pos (includeStop := false) then some s else next
  | none => next
where
  next := s.nextCmdSnap?.bind (commandAt text pos ·.get)

/--
Whether the info tree that the language server finds at the third character of {name}`word` in
{name}`input`, after its elaboration {name}`st`, has the term info that the Infoview's term goal
shows there.

The info tree is found as {name}`findInfoTreeAtPos` finds it: in the snapshots of the command at
that position, or else in the command's info tree.
-/
meta def hasTermGoalIn (st : IncrementalState) (input word : String) : IO Bool := do
  let text := FileMap.ofString input
  let pos : String.Pos.Raw := ⟨(input.find word).offset.byteIdx + 3⟩
  let some cmd := commandAt text pos st.initialSnap | return false
  let tree? ← match ← IO.wait (toSnapshotTree cmd.elabSnap |>.findInfoTreeAtPos text pos true) with
    | some tree => pure (some tree)
    | none => pure cmd.elabSnap.infoTreeSnap.get.infoTree?
  return (tree?.bind (·.termGoalAt? pos)).isSome

/-
In a `#docs` command, the info trees that the language server finds at the genre and at the name
have term info for them.
-/
/-- info: genre: true, name: true -/
#test_msgs in
run_cmd do
  let input := "#docs (Verso.Doc.Genre.none) forest \"Trees\" :=\n:::::::\nSome text.\n:::::::\n"
  let st ← elabInput input none
  waitForAll (toSnapshotTree st.initialSnap)
  logInfo m!"genre: {← hasTermGoalIn st input "Verso.Doc.Genre.none"}, \
    name: {← hasTermGoalIn st input "forest"}"

/--
Elaborates the theorem {lit}`name : True := True.intro`.

With {option}`Elab.async`, the theorem's proof is elaborated asynchronously, and its info tree fills
a hole of the info state's {name}`InfoState.lazyAssignment`.
-/
public meta def elabAsyncTheorem (name : Name) : Term.TermElabM Unit := do
  let cmd ← `(command| theorem $(mkIdent name) : True := True.intro)
  let lazy ← liftCommandElabM do
    elabCommand cmd
    return (← getInfoState).lazyAssignment
  modifyInfoState fun s => { s with
    lazyAssignment := lazy.foldl (init := s.lazyAssignment) fun acc k v => acc.insert k v }

/--
Elaborates the theorem {lit}`theoremN : True := True.intro` with {name}`elabAsyncTheorem` for each
top-level paragraph {lit}`Theorem N.`, and throws an error for each top-level paragraph
{lit}`Fail.`. It rejects every other paragraph.
-/
@[part_command Lean.Doc.Parser.Block.para]
public meta def elabTheoremOrFailForParagraph : Verso.Doc.Elab.PartCommand
  | .para v => do
    let text := (v.stx.raw.reprint.getD "").trimAscii.toString
    if text == "Fail." then throwError "the paragraph fails"
    let some n := (text.dropPrefix? "Theorem ").bind (·.toString.dropSuffix? ".")
        |>.bind (·.toString.toNat?)
      | throwUnsupportedSyntax
    elabAsyncTheorem (.mkSimple s!"theorem{n}")
  | _ => throwUnsupportedSyntax

/--
The number of term info nodes for the constant {name}`True.intro` in an info tree. The proof of a
theorem elaborated by {name}`elabTheoremOrFailForParagraph` has two.
-/
public meta partial def trueIntroNodes : InfoTree → Nat
  | .context _ t => trueIntroNodes t
  | .hole _ => 0
  | .node info children =>
    let here := match info with
      | .ofTermInfo ti => if ti.expr.isConstOf ``True.intro then 1 else 0
      | _ => 0
    children.foldl (· + trueIntroNodes ·) here

/--
The number of entries of the asynchronous info trees of each child of the first {lit}`#docs`
command of {name}`st`, and the number of term info nodes for {name}`True.intro` in each child's
reported info tree with its holes filled in and in the command's final info tree.

The entries are those of {name}`Verso.Doc.Elab.Incremental.CommandChildSnapshot.lazyAssignment`.
-/
meta def lazyEntriesAndProofInfo (st : IncrementalState) : IO String := do
  waitForAll (toSnapshotTree st.initialSnap)
  let some parent := DocsCommandSnapshots.docsParent st | return "no #docs command"
  let children := parent.children.map (·.task.get)
  let entries := children.map fun c => c.lazyAssignment.toList.length
  let inChildren := children.map fun c => (c.info.get.infoTree?.map trueIntroNodes).getD 0
  let final := (finalInfoTrees st.initialSnap).foldl (· + trueIntroNodes ·) 0
  return s!"entries: {entries}, nodes in children: {inChildren}, nodes in the command: {final}"

/-- A {lit}`#docs` document with the given top-level paragraphs. -/
meta def docsWithParagraphs (paragraphs : List String) : String :=
  s!"#docs (Verso.Doc.Genre.none) proofs \"Proofs\" :=\n:::::::\n\
    {"\n\n".intercalate paragraphs}\n:::::::\n"

/-
After an edit to the middle one of three top-level blocks of a `#docs` command that each elaborate
a theorem asynchronously, each child's snapshot has the entries of its own asynchronous info trees,
and the command's final info tree has the info of every proof.
-/
/--
info: entries: #[0, 1, 1, 1, 0], nodes in children: #[0, 2, 2, 2, 0], nodes in the command: 6
-/
#test_msgs in
run_cmd do
  let old ← elabInput (docsWithParagraphs ["Theorem 1.", "Theorem 2.", "Theorem 3."]) none
  let new ← elabInput (docsWithParagraphs ["Theorem 1.", "Theorem 4.", "Theorem 3."]) (some old)
  logInfo (← lazyEntriesAndProofInfo new)

/-
When a top-level block of a `#docs` command throws an error between two blocks that each elaborate
a theorem asynchronously, the snapshots of the other blocks and the command's final info tree have
the info of their proofs.
-/
/--
info: entries: #[0, 1, 0, 1, 0], nodes in children: #[0, 2, 0, 2, 0], nodes in the command: 4
-/
#test_msgs in
run_cmd do
  logInfo (← lazyEntriesAndProofInfo (← elabInput (docsWithParagraphs
    ["Theorem 1.", "Fail.", "Theorem 3."]) none))

/--
Elaborates the theorem {lit}`theoremN : True := True.intro`, in which {lit}`N` is the role's
position, and elaborates to an empty inline.

With {option}`Elab.async`, the theorem's proof is elaborated asynchronously, and its info tree fills
a hole of the info state's {name}`InfoState.lazyAssignment`.
-/
@[role]
public meta def asyncTheorem : Verso.Doc.Elab.RoleExpanderOf Unit
  | (), _ => do
    elabAsyncTheorem (.mkSimple s!"theorem{((← getRef).getPos?.getD 0).byteIdx}")
    ``(Verso.Doc.Inline.concat #[])

/--
The number of entries of the asynchronous info trees of each item of the list that is the first
block of the first {lit}`#docs` command of {name}`st`, and the number of term info nodes for
{name}`True.intro` in the info trees that the snapshots report and in the command's final info tree.

The entries are those of {name}`Verso.Doc.Elab.Incremental.BlockChildSnapshot.lazyAssignment`.
-/
meta def listLazyEntriesAndProofInfo (st : IncrementalState) : IO String := do
  waitForAll (toSnapshotTree st.initialSnap)
  let some parent := DocsCommandSnapshots.docsParent st | return "no #docs command"
  -- The first child starts the document, and the list is the second.
  let some inner := parent.children[1]?.bind (·.inner) | return "the list has no children"
  let some list := inner.task.get.toTyped? Verso.Doc.Elab.Incremental.BlockChildrenSnapshot
    | return "the list has no children"
  let children := list.children.map (·.task.get)
  let entries := children.map fun c => c.lazyAssignment.toList.length
  let reported := (← reportedInfoTrees st).foldl (· + trueIntroNodes ·) 0
  let final := (finalInfoTrees st.initialSnap).foldl (· + trueIntroNodes ·) 0
  return s!"entries: {entries}, nodes in reported info trees: {reported}, \
    nodes in the command: {final}"

/-
After an edit to the middle one of three items of a list in a `#docs` command that each elaborate a
theorem asynchronously, each item's snapshot has the entries of its own asynchronous info trees. The
info of every proof is in the reported info trees twice, once in the snapshot of the paragraph that
contains it and once in the command's, and in the command's final info tree once.
-/
/--
info: entries: #[1, 1, 1], nodes in reported info trees: 12, nodes in the command: 6
-/
#test_msgs in
run_cmd do
  let list (middle : String) := "open Verso.Tests.Incremental.InfoTrees\n\n" ++ docsWithParagraphs
    [s!"* One \{asyncTheorem}[].\n\n* {middle} \{asyncTheorem}[].\n\n* Three \{asyncTheorem}[]."]
  let old ← elabInput (list "Two") none
  let new ← elabInput (list "Owt") (some old)
  logInfo (← listLazyEntriesAndProofInfo new)

/--
The info tree that the language server's term goal and completion requests read at {name}`pos` in
{name}`input`, found from the first command {name}`first` as {name}`findCmdDataAtPos` finds it.
-/
meta def infoTreeAt (input : String) (first : CommandParsedSnapshot) (pos : String.Pos.Raw) :
    IO (Option InfoTree) := do
  let mut cmd := first
  repeat
    if (cmd.stx.getRangeWithTrailing? (canonicalOnly := true)).any (·.contains pos) then break
    let some next := cmd.nextCmdSnap? | return none
    cmd ← waitInTime next.task "the next command"
  let tree := (toSnapshotTree cmd.elabSnap).findInfoTreeAtPos (FileMap.ofString input) pos false
    |>.bind (sync := true) fun
      | some t => .pure (some t)
      | none => cmd.elabSnap.infoTreeSnap.task.map (sync := true) (·.infoTree?)
  waitInTime tree "the info tree"

/-
In a `#doc` document, while a later top-level block is paused, the requests that read the info trees
of snapshots find the info nodes of a role in an earlier top-level paragraph and in an earlier list
item.
-/
/-- info: [(true, true), (true, true)] -/
#test_msgs in
run_cmd do
  let input := manualDoc "A paragraph {lean}`Nat.succ 1`.\n\n* An item {lean}`Nat.succ 2`.\n\n\
    Moss {pauseHere}[] grows.\n\nThe end.\n"
  let found ← whilePaused input 1 fun first => do
    let found (k : Nat) := do
      let pos := (input.find s!"Nat.succ {k}").offset
      return (← infoTreeAt input first pos).any (identifierNodes pos · > 0)
    return (← found 1, ← found 2)
  logInfo m!"{found}"
