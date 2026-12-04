/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := false
  tag := "incremental-top-level-blocks"
  prs := []

#doc (Manual) "Reuse of Unchanged Blocks" =>

In a `#doc` document, the language server reuses a top-level block whose text is unchanged when it becomes or stops being the document's last block.
This happens when the last block is removed or a block is added at the end of the document.
In prior versions of Verso, that block was elaborated again after such an edit, because the document's last block is elaborated by a different command than the blocks before it.

The messages of the document's last block appear in the editor as soon as the block is elaborated.
They don't wait for Verso's checks of the whole document, such as the check of link references.

Inside a list, a description list or a block quote, the language server reuses the items and blocks before an edit, and elaborates the container from the first changed item or block on.
Reuse reaches every depth of nesting among these containers, such as a list inside a list item.
In prior versions of Verso, an edit inside such a container elaborated its whole top-level block again.

In a `#docs` command, the language server reuses the top-level blocks before an edit, and the messages of each top-level block appear as soon as the block is elaborated.
An edit to the command's genre, name or title elaborates every block again.
In prior versions of Verso, an edit anywhere in a `#docs` command elaborated the whole document again, and its messages appeared when the whole command was elaborated.

Inside an incremental directive, the language server reuses the child blocks before an edit, unless the edit changes the directive's name or arguments.
The manual genre's `paragraph`, `row`, `draft`, `table`, `leanSection`, `tactic` and `conv`, the blog genre's `htmlDiv`, `html` and the directives of block components, and the tutorial genre's `displayOnly` and `codeOnly` are incremental.
In a table, an edit in a cell reuses the rows and cells before it.
A genre's author makes a directive incremental with `Incremental.elabChildrenThen`, as the section {ref "incremental-directives"}[Incremental Directives] describes.

A directive whose syntax is incomplete, for instance while it is being typed, is elaborated as far as it was parsed.
In prior versions of Verso, its contents showed neither messages nor hovers.
