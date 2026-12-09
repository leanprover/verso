/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import VersoBlog
import VersoTutorial

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := false
  tag := "incremental-top-level-blocks"
  prs := [1146, 1147, 1148, 1149, 1161]

#doc (Manual) "Nested Incremental Elaboration" =>

Verso now supports Lean's incrementality mechanism.
When a top-level block is unmodified, Verso now skips re-elaborating it and reuses the cached elaboration results.
Additionally, when a list item, description list item, or the contents of a block quote are unmodified, Verso skips re-elaboration, down to any level of nesting.
Directives that elaborate all their child blocks may additionally opt in to nested incremental reuse of the children.
By default, the children are elaborated from top to bottom, but directives may also specify a custom order; however, because "unchanged" for purposes of incrementality includes source position, the custom order may impede reuse.

Directives can be made incremental by elaborating them using {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen`, as described in the section {ref "incremental-directives"}[Incremental Directives].
The manual genre's {name Verso.Genre.Manual.paragraph}`paragraph`, {name Verso.Genre.Manual.row}`row`, {name Verso.Genre.Manual.draftBlock}`draft`, {name Verso.Genre.Manual.table}`table`, {name Verso.Genre.Manual.InlineLean.leanSection}`leanSection`, {name Verso.Genre.Manual.tactic}`tactic` and {name Verso.Genre.Manual.conv}`conv`, the blog genre's {name Verso.Genre.Blog.htmlDiv}`htmlDiv`, {name Verso.Genre.Blog.html}`html` and the directives of block components, and the tutorial genre's {name Verso.Genre.Tutorial.displayOnly}`displayOnly` and {name Verso.Genre.Tutorial.codeOnly}`codeOnly` are incremental.
In a table, editing in a cell reuses the rows and cells before it.

Custom orders may be specified via prioritization callbacks or using an extraction mechanism that provides more control.
Prioritization simply reorders the elaboration of `Incremental.elabChildrenThen`, while extraction adds a custom state.
Directives use extraction by elaborating their contents with {name Verso.Doc.Elab.Incremental.extractThen}`Incremental.extractThen`, as described in the section {ref "incremental-extraction"}[Extraction].
