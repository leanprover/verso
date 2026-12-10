/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import VersoBlog

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := true
  tag := "incremental-lean-code"
  prs := [1157]

#doc (Manual) "Incremental Lean Code Blocks" =>

Verso now supports Lean's native incremental elaboration inside Lean code blocks.
This means that diagnostics, proof states, and other information are delivered as they become available, rather than when the entire code block has been elaborated, and that edits to the block don't necessarily cause the entire block to be re-elaborated.

There is no high-level API for enabling incrementality in code blocks in general.
Authors of custom genres can enable incrementality in Lean code blocks by elaborating them with {name Verso.Doc.Elab.elabLeanCode}`elabLeanCode`.
The code block expander must have the attribute `incremental`.
See the section on {ref "lean-code-blocks"}[Lean Code Blocks] for more details.

Changes that a document or genre may notice:
 * The IDs that link the occurrences of a variable in highlighted code have a prefix that depends on the command, after an update of SubVerso. Rendered HTML has different `data-binding` attributes for variables.
 * The blog genre's {name Verso.Genre.Blog.lean}`lean` code block shows a comment before its first command, which prior versions left out of the rendered code.
 * The blog genre's {name Verso.Genre.Blog.lean}`lean` code block no longer reports the unused variables of its code as warnings of the document, as the manual genre's code block already did.
 * {name Verso.Doc.Elab.disableUnusedVarLinterInInfoTree}`disableUnusedVarLinterInInfoTree` moved from `Verso.Genre.Manual.InlineLean` to `Verso.Doc.Elab`.
 * The function that {name Verso.Genre.Manual.InlineLean.elabCommands}`InlineLean.elabCommands` calls with the highlighted code receives a task that computes the code.
   It also receives the syntax of each command.
 * {name Verso.Doc.reconstructHighlight}`reconstructHighlight` moved from `Verso.Genre.Manual.InlineLean` to `Verso.Doc`.
 * Highlighting of code in manuals has been made asynchronous. Thus, the manual's highlighted Lean code, also that of roles such as {name Verso.Genre.Manual.InlineLean.leanInline}`lean`, is a delayed highlight. {name Verso.Doc.DocReconstruction.delayedHighlights}`DocReconstruction.delayedHighlights` maps each delayed highlight's name to its key in the table of highlighted code, and the keys are assigned in the order of the names.
