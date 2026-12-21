/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Std.Data.Iterators
import VersoGen.Server.Reuse
import Verso.Doc.Concrete.ReuseMeasure
import VersoTests.VersoGen.Helpers
import all VersoGen.Fuzz.Difference

set_option doc.verso true

/-!
Tests of the language server's reuse of top-level blocks whose command changes, and of the snapshots
through which a top-level block's command reports the block. The last block of a {lit}`#doc`
document is a Lean command of another kind than the blocks before it, so adding or removing a block
at the end of a document changes the command of the block before it. The semantic tokens of a reused
block's embedded Lean code are tested too, in {lit}`#doc` and {lit}`#docs` documents and in reused
children of lists, description lists, block quotes and incremental directives.

A failure means that a block that could be reused was elaborated again, that a message is on the
wrong snapshot, or that the document's diagnostics or semantic tokens differ from those of a cold
elaboration, for which the server opens the final text again. The tests drive the language server
through {lit}`VersoGen.Server` with the trace class `Elab.Verso.blocks`, under which Verso logs a
trace record with the elaboration time for each top-level block that it elaborates. A block whose
trace record keeps its time after an edit was reused.
-/

open Lean Lean.Lsp Errata VersoGen.Server Verso.Doc.Concrete.ReuseMeasure
open VersoGen.Fuzz (SemanticToken decodeTokens)

namespace Verso.Tests.VersoGen.TopLevelBlockReuse

/-- The preamble of a document of the test genre: the lines before its blocks. -/
def testPreamble : String := "import VersoGen.Genre.Test

open VersoGen.Genre

#doc (TestGenre) \"Top-Level Blocks\" =>

"

/-- The byte position of the first occurrence of {name}`part` in {name}`text`. -/
def posOf (text part : String) : String.Pos.Raw :=
  (text.find part).offset

/-- A document open in the language server, with its current text. -/
structure LspDocument where
  doc : OpenDoc
  text : IO.Ref String

/-- Replaces the text from {name}`start` to {name}`stop` with {name}`new` in one LSP edit. -/
def LspDocument.replace (s : LspDocument) (start stop : String.Pos.Raw) (new : String) :
    ClientM Unit := do
  let fileMap := FileMap.ofString (← s.text.get)
  let edit : TextEdit :=
    { range := ⟨fileMap.utf8PosToLspPos start, fileMap.utf8PosToLspPos stop⟩, newText := new }
  s.doc.change edit
  s.text.modify (VersoGen.TextEdit.applyTextEdit · edit)

/-- Appends {name}`new` to the end of the text. -/
def LspDocument.append (s : LspDocument) (new : String) : ClientM Unit := do
  let end_ := (← s.text.get).rawEndPos
  s.replace end_ end_ new

/-- Removes the first occurrence of {name}`part`. -/
def LspDocument.remove (s : LspDocument) (part : String) : ClientM Unit := do
  let start := posOf (← s.text.get) part
  s.replace start (start + part) ""

/--
The elaboration time of the trace record of the top-level block that starts with the first
occurrence of {name}`blockStart`. The test fails if no trace record describes such a block.
-/
def LspDocument.time (s : LspDocument) (diags : Array TextDiagnostic) (blockStart : String) :
    ClientM String := do
  let pos := posOf (← s.text.get) blockStart
  let some time := diags.findSome? fun d => do
      let trace ← blockElabOutline? d.text
      guard <| trace.blocks.any (·.startPos == pos)
      return trace.elaborated
    | throw <| .userError s!"no trace record for the block at {blockStart.quote}"
  return time

/--
The cold comparison of the document's current diagnostics with those of a cold elaboration of the
current text, for which the document is closed and opened again. The times of trace records are
left out.
-/
def LspDocument.coldComparison (s : LspDocument) : ClientM ColdComparison := do
  let untimed (d : TextDiagnostic) := { d with text := stripElaborationTime d.text }
  let current := (← s.doc.diagnostics).map untimed
  s.doc.close
  s.doc.reopen (← s.text.get)
  let cold := (← s.doc.diagnostics).map untimed
  return ColdComparison.of current cold

/--
Runs {name}`act` on the document {name}`name`, open in the language server with the text
{name}`text`, with the trace class `Elab.Verso.blocks`.
-/
def withLspDocument (name text : String) (act : LspDocument → ClientM α)
    (options : Array String := #[]) : IO α :=
  withServer "." (#["-Dtrace.Elab.Verso.blocks=true"] ++ options) fun server => do
    let doc ← server.openDoc (scratchDir "." "top-level-block-reuse" / s!"{name}.lean") text
    act { doc, text := ← IO.mkRef text }

/-- Fails unless the cold comparison finds no difference. -/
def assertCold (c : ColdComparison) : TestM Unit :=
  assertBEq ({} : ColdComparison) c

/--
After the last block of a document is removed, the block before it keeps its trace record's time.
Verso finishes the document again, which closes its parts and checks its links: the undefined link's
error is reported as in a cold elaboration.
-/
@[test]
def removingKeepsBlockBefore : Test := do
  if ← skipped then return
  let block := ":::note\nMycelium spreads under the forest floor.\n:::\n"
  let base := testPreamble ++ "Trees grow a little [taller][nowhere] every year.\n\n" ++ block ++
    "\nLeaves change color in the fall.\n"
  let (before, after, cold) ← withLspDocument "remove-last" base fun s => do
    let before ← s.time (← s.doc.diagnostics) block
    s.remove "Leaves change color in the fall.\n"
    let after ← s.time (← s.doc.diagnostics) block
    return (before, after, ← s.coldComparison)
  assertBEq before after
  assertCold cold

/--
The preamble of a document of the test genre, with a block command {lit}`boom` that throws an
exception without a position: the lines before its blocks.
-/
def failingPreamble : String := "import VersoGen.Genre.Test

open VersoGen.Genre Verso.Doc.Elab Lean

@[block_command]
meta def boom : BlockCommandOf Unit
  | () => throw (.error .missing m!\"The block failed.\")

#doc (TestGenre) \"Block Commands\" =>

"

/--
A last block whose elaboration throws keeps its trace record's time and its error after a paragraph
is added after it. The error is at the start of the block, where Verso reports the error of the same
block when it isn't last.
-/
@[test]
def failedBlockReused : Test := do
  if ← skipped then return
  let base := failingPreamble ++ "Trees grow a little taller every year.\n\n{boom}\n"
  let (before, after, errors, start, cold) ← withLspDocument "failed-last" base fun s => do
    let before ← s.time (← s.doc.diagnostics) "{boom}"
    s.append "\nLeaves change color in the fall.\n"
    let diags ← s.doc.diagnostics
    let after ← s.time diags "{boom}"
    let text ← s.text.get
    let start := (FileMap.ofString text).utf8PosToLspPos (posOf text "{boom}")
    let errors := diags.filter (·.severity == "error") |>.map fun d => (d.pos, d.text)
    return (before, after, errors, start, ← s.coldComparison)
  assertBEq before after
  assertBEq #[(start, "The block failed.")] errors
  assertCold cold

/--
The preamble of a document of the test genre, with a block command {lit}`chirp` that prints a line
to standard error: the lines before its blocks.
-/
def printingPreamble : String := "import VersoGen.Genre.Test

open VersoGen.Genre Verso.Doc.Elab Lean

@[block_command]
meta def chirp : BlockCommandOf Unit
  | () => do
    IO.eprintln \"The block printed this line.\"
    ``(Verso.Doc.Block.concat #[])

#doc (TestGenre) \"Block Commands\" =>

"

/--
What a block prints to standard error is one of its messages. A last block that is reused when a
paragraph is added after it reports the output once, as a cold elaboration does.
-/
@[test]
def printedOutputReused : Test := do
  if ← skipped then return
  let base := printingPreamble ++ "Trees grow a little taller every year.\n\n{chirp}\n"
  let (printed, cold) ← withLspDocument "printed-last" base fun s => do
    discard s.doc.diagnostics
    s.append "\nLeaves change color in the fall.\n"
    let diags ← s.doc.diagnostics
    let printed := diags.filter (·.text.contains "The block printed this line.") |>.size
    return (printed, ← s.coldComparison)
  assertBEq 1 printed
  assertCold cold

/--
In the snapshot tree of the last block's command, the last block's messages are on its block
snapshot. An undefined link's error is on the snapshot of the command's last child, which checks the
document's links, since a change in any block can change that error.
-/
@[test]
def messagesOnTheirSnapshots : Test := do
  if ← skipped then return
  let base := testPreamble ++ "Trees grow [taller][nowhere] every year.\n\n\
    :::note\nMycelium spreads under the forest floor.\n:::\n"
  let tree ← withLspDocument "snapshot-messages" base
    (options := #["-Dtrace.Elab.snapshotTree=true"]) fun s => do
      let pos := (FileMap.ofString (← s.text.get)).utf8PosToLspPos (posOf base ":::note")
      let diags ← s.doc.diagnostics
      return diags.filter (fun d => d.pos == pos && d.text.startsWith "[Elab.snapshotTree]")
        |>.map (·.text)
  let some tree := tree[0]? | failHere "the last block's command has no snapshot tree"
  -- Each snapshot is a trace node whose line gives its description and range, followed by the lines
  -- of its messages.
  let isNode (line : String.Slice) := line.contains "[Elab.snapshotTree]"
  let messagesOf (desc : String) :=
    let isOf (l : String.Slice) := l.contains s!"✅️ {desc}⟨" || l.contains s!"✅️ {desc}<"
    tree.split '\n' |>.dropWhile (fun l => !(isNode l && isOf l)) |>.drop 1
      |>.takeWhile (!isNode ·)
  assertTrue ((messagesOf "block").any (·.contains "[Elab.Verso.blocks]"))
    s!"the block's snapshot lacks its trace record:\n{tree}"
  assertTrue ((messagesOf "finish").any (·.contains "nowhere"))
    s!"the snapshot of the child that checks the links lacks the undefined link's error:\n{tree}"

/-- The document's semantic tokens, from a {lit}`textDocument/semanticTokens/full` request. -/
def LspDocument.tokens (s : LspDocument) : ClientM (Array SemanticToken) := do
  let params : SemanticTokensParams := { textDocument := { uri := s.doc.uri } }
  match ← s.doc.server.request? "textDocument/semanticTokens/full" params with
  | .ok j => return decodeTokens j
  | .error e => throw <| .userError s!"the semantic token request failed: {e}"

/--
The semantic tokens of a cold elaboration of the document's current text, for which the document is
closed and opened again.
-/
def LspDocument.coldTokens (s : LspDocument) : ClientM (Array SemanticToken) := do
  s.doc.close
  s.doc.reopen (← s.text.get)
  discard s.doc.diagnostics
  s.tokens

/-- A Lean code block of the Manual genre, with a theorem and its tactic proof. -/
def leanBlock : String := "```lean\ntheorem trees_grow : 1 + 0 = 1 := by\n  simp\n```\n"

/--
The elaboration time of the trace record of the innermost child of a list, a description list, a
block quote or an incremental directive that starts with the first occurrence of
{name}`childStart`. The test fails if no trace record describes such a child.

A list's first item starts where the list starts, and the item has the smaller block size.
-/
def LspDocument.childTime (s : LspDocument) (diags : Array TextDiagnostic) (childStart : String) :
    ClientM String := do
  let pos := posOf (← s.text.get) childStart
  let records := diags.filterMap fun d => do
    let trace ← blockElabOutline? d.text
    guard trace.nested
    let child ← trace.blocks.find? (·.startPos == pos)
    return (child.size, trace.elaborated)
  let some (_, time) := (records.qsort (·.1 < ·.1))[0]?
    | throw <| .userError s!"no trace record for the child at {childStart.quote}"
  return time

/--
Checks a session in which the edit {name}`edit` is made after the Lean code block in the document
{name}`text`. The trace record read by {name}`time` keeps its time, and the document's semantic
tokens equal those of a cold elaboration, including the keyword token of {lit}`theorem`.

By default, {name}`time` reads the record of the top-level block {name}`leanBlock`.
-/
def checkReusedTokens (name text : String) (edit : LspDocument → ClientM Unit)
    (time : LspDocument → Array TextDiagnostic → ClientM String := (·.time · leanBlock)) :
    TestM Unit := do
  let (before, after, tokens, cold, keyword) ← withLspDocument name text fun s => do
    let before ← time s (← s.doc.diagnostics)
    edit s
    let after ← time s (← s.doc.diagnostics)
    let tokens ← s.tokens
    let fileMap := FileMap.ofString (← s.text.get)
    let keyword := fileMap.utf8PosToLspPos (posOf (← s.text.get) "theorem")
    return (before, after, tokens, ← s.coldTokens, keyword)
  assertBEq before after
  assertTrue (tokens.any fun t =>
      t.line == keyword.line && t.character == keyword.character && t.tokenType == "keyword")
    "the session's semantic tokens lack the keyword token of `theorem`"
  assertBEq cold tokens

/-- The preamble of a document of the Manual genre: the lines before its {lit}`#doc` command. -/
def manualPreamble : String := "import VersoManual

open Verso.Genre Manual Verso.Stem.InlineLean

"

/--
The embedded Lean code of a reused top-level block has the semantic tokens of a cold elaboration.
In a {lit}`#doc` document, the Lean code block is the last block until a paragraph is added after
it. In a {lit}`#docs` document, a paragraph after the block is edited.
-/
@[test]
def embeddedLeanTokensReused : Test := do
  if ← skipped then return
  result "#doc" do
    let text := manualPreamble ++ "#doc (Manual) \"Embedded Lean\" =>\n\n" ++ leanBlock
    checkReusedTokens "tokens-doc" text (·.append "\nLeaves change color in the fall.\n")
  result "#docs" do
    let text := manualPreamble ++ "#docs (Manual) forest \"Embedded Lean\" :=\n:::::::\n" ++
      leanBlock ++ "\nTrees grow a little taller every year.\n:::::::\n"
    checkReusedTokens "tokens-docs" text fun s => do
      let start := posOf (← s.text.get) "taller"
      s.replace start (start + "taller") "higher"

/--
The preamble of a document of the test genre whose value digests the language server reports: the
lines before its blocks, which start right after the {lit}`#doc` command's line.
-/
def digestPreamble : String := "import VersoGen.Genre.Test
import VersoGen.Fuzz.ValueDigest

open VersoGen.Genre

#doc (TestGenre) \"Top-Level Blocks\" =>
"

/-- Paragraphs that begin with a Lean comment, which are parsed with the block before them. -/
def commentLedRun : Array String :=
  #["-- Oaks keep their leaves.\n", "/- Maples drop them early. -/\n", "-- Birches are bare.\n"]

/--
The blocks of documents with {name}`commentLedRun` at the beginning, in the middle and at the end,
each with a name.
-/
def commentLedRunDocuments : Array (String × String) :=
  let run := "\n".intercalate commentLedRun.toList
  #[("comment-led-start", run ++ "\nLeaves fall.\n\nPines stay green.\n"),
    ("comment-led-middle", "\nLeaves fall.\n\n" ++ run ++ "\nPines stay green.\n"),
    ("comment-led-end", "\nLeaves fall.\n\nPines stay green.\n\n" ++ run)]

/--
An edit of a block in a run of blocks that begin with a Lean comment gives the diagnostics and the
value digests of a cold elaboration, wherever the run is in the document. The blocks of the run
before the edited one keep their trace records' times, so they are reused. Each block of the run is
edited in turn.
-/
@[test]
def commentLedRunReused : Test := do
  if ← skipped then return
  for (name, blocks) in commentLedRunDocuments do
    result name do
      let checks ← withLspDocument name (digestPreamble ++ blocks)
          (options := #["-Dverso.valueDigest=true"]) fun s => do
        let mut current := commentLedRun
        let mut checks := #[]
        for i in [0:commentLedRun.size] do
          let earlier := current.extract 0 i
          let before ← earlier.mapM (s.time (← s.doc.diagnostics))
          let block := current[i]!
          -- The edit is after the comment's opening token, which every block of the run begins with.
          let edited := (block.take 3).copy ++ "Truly, " ++ (block.drop 3).copy
          let start := posOf (← s.text.get) block
          s.replace start (start + block) edited
          current := current.set! i edited
          let after ← earlier.mapM (s.time (← s.doc.diagnostics))
          checks := checks.push (block, before == after, ← s.coldComparison)
        return checks
      for (block, kept, cold) in checks do
        assertTrue kept s!"a block before {block.quote} was elaborated again"
        assertCold cold

/-- Replaces the first occurrence of {lit}`fall` with {lit}`autumn`. -/
def autumn (s : LspDocument) : ClientM Unit := do
  let start := posOf (← s.text.get) "fall"
  s.replace start (start + "fall") "autumn"

/--
The embedded Lean code of a reused child of a list, a description list or a block quote has the
semantic tokens of a cold elaboration, also in a block with a parse error. In each case, a paragraph
after the child with the Lean code block is edited.
-/
@[test]
def embeddedLeanTokensReusedInChildren : Test := do
  if ← skipped then return
  let doc (blocks : String) := manualPreamble ++ "#doc (Manual) \"Embedded Lean\" =>\n\n" ++ blocks
  let item := (·.childTime · "* Trees grow")
  result "list item" do
    let text := doc "* Trees grow:\n\n  ```lean\n  theorem trees_grow : 1 + 0 = 1 := by\n    simp\n  \
      ```\n\n* Leaves change color in the fall.\n"
    checkReusedTokens "tokens-item" text autumn item
  result "list item at depth two" do
    let text := doc "* Forests:\n\n  * Trees grow:\n\n    ```lean\n    \
      theorem trees_grow : 1 + 0 = 1 := by\n      simp\n    ```\n\n  \
      * Leaves change color in the fall.\n"
    checkReusedTokens "tokens-item-depth-two" text autumn item
  result "description list item" do
    let text := doc ": Trees\n\n  ```lean\n  theorem trees_grow : 1 + 0 = 1 := by\n    simp\n  \
      ```\n\n: Leaves\n\n  They change color in the fall.\n"
    checkReusedTokens "tokens-description" text autumn (·.childTime · ": Trees")
  -- The role without contents at the end of the last item is a parse error.
  result "list item with a parse error after it" do
    let text := doc "* Trees grow:\n\n  ```lean\n  theorem trees_grow : 1 + 0 = 1 := by\n    simp\n  \
      ```\n\n* Leaves change color in the fall {index}\n"
    checkReusedTokens "tokens-recovered" text autumn item
  result "block quote" do
    let text := doc "> ```lean\n  theorem trees_grow : 1 + 0 = 1 := by\n    simp\n  ```\n\n  \
      Leaves change color in the fall.\n"
    checkReusedTokens "tokens-block-quote" text autumn (·.childTime · "```lean")
  result "list item in a block quote" do
    let text := doc "> * Trees grow:\n\n    ```lean\n    theorem trees_grow : 1 + 0 = 1 := by\n      \
      simp\n    ```\n\n  * Leaves change color in the fall.\n"
    checkReusedTokens "tokens-item-in-block-quote" text autumn item

/--
The embedded Lean code of a reused child of an incremental directive has the semantic tokens of a
cold elaboration, also when the code is in a list inside the directive. In each case, a paragraph
after the child with the Lean code block is edited.
-/
@[test]
def embeddedLeanTokensReusedInDirective : Test := do
  if ← skipped then return
  let doc (blocks : String) := manualPreamble ++ "#doc (Manual) \"Embedded Lean\" =>\n\n" ++ blocks
  result "directive child" do
    let text := doc (":::paragraph\n" ++ leanBlock ++ "\nLeaves change color in the fall.\n:::\n")
    checkReusedTokens "tokens-directive" text autumn (·.childTime · "```lean")
  result "list item in a directive" do
    let text := doc ":::paragraph\n* Trees grow:\n\n  ```lean\n  theorem trees_grow : 1 + 0 = 1 := by\n    \
      simp\n  ```\n\n* Leaves change color in the fall.\n:::\n"
    checkReusedTokens "tokens-item-in-directive" text autumn (·.childTime · "* Trees grow")

/--
The embedded Lean code of a reused child of a directive whose children are elaborated by priority
has the semantic tokens of a cold elaboration. The directive {lit}`exhibit` elaborates its last
child first and the paragraph after the Lean code block last, so an edit in that paragraph reuses
the Lean code block. The edit keeps the text's length, so the last child keeps its position.
-/
@[test]
def embeddedLeanTokensReusedByPriority : Test := do
  if ← skipped then return
  let text := "import VersoManual\nimport VersoGen.Genre.Test\n\n\
    open Verso.Genre Manual Verso.Stem.InlineLean\nopen VersoGen.Genre\n\n\
    #doc (Manual) \"Embedded Lean\" =>\n\n:::exhibit\n" ++ leanBlock ++
    "\nLeaves change color in the fall.\n\n```defines\nfern\n```\n:::\n"
  let cold (s : LspDocument) : ClientM Unit := do
    let start := posOf (← s.text.get) "fall"
    s.replace start (start + "fall") "cold"
  checkReusedTokens "tokens-priority" text cold (·.childTime · "```lean")
