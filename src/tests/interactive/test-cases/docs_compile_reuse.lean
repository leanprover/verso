import Verso

/-!
This test checks, through the language server, that after an edit to a top-level block of a
`#docs` document, the blocks before it are reused and the blocks from it on are elaborated again.

Each of the document's four paragraphs has the role `{mark}[]`, which expands to the term
`compiledMark%`. When that term is elaborated, it logs the line that starts with "The moss grew on"
as the file reads at that moment. The edit changes "Tuesday" to "Thursday" in that line, which
begins the third paragraph, and so also moves the fourth.

After the edit, the messages of the first two paragraphs still quote "Tuesday", since their blocks
were reused, and those of the last two quote "Thursday", since their blocks were elaborated again.
In prior versions of Verso, a `#docs` command was elaborated all at once, and after the edit, all
four messages quoted "Thursday".
-/

open Lean Elab Term Verso Doc Elab

/--
Logs the line of the file that starts with the words "The moss grew on", and elaborates to an empty
inline.
-/
elab "compiledMark%" : term <= expectedType => do
  let line := (← getFileMap).source.lines.find? (·.startsWith "The moss grew on ") |>.map toString
  logInfo m!"Compiled while the file says: {line.getD "nothing"}"
  elabTerm (← ``(Verso.Doc.Inline.concat #[])) expectedType

/-- Marks a block, so that elaborating the block logs a message. -/
@[role]
def mark : RoleExpanderOf Unit
  | (), _ => ``(compiledMark%)

#docs (.none) forest "The Forest" :=
:::::::

The oak tree {mark}[] grew slowly.

The birch tree {mark}[] grew quickly.
--^ collectDiagnostics

The moss grew on Tuesday.
               --^ change: "Tuesday" "Thursday"
The moss {mark}[] covered the stones that day.
--^ collectDiagnostics

The leaves {mark}[] turned red in the fall.
:::::::
