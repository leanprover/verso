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
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "incremental-top-level-blocks"
  prs := [1146, 1147, 1148, 1149, 1161]

#doc (Manual) "Nested Incremental Elaboration" =>

Verso now supports Lean's incrementality mechanism.
When a top-level block is unmodified, Verso now skips re-elaborating it and reuses the cached elaboration results.
Additionally, when a list item, description list item, or the contents of a block quote are unmodified, Verso skips re-elaboration, down to any level of nesting.
Directives that elaborate all their child blocks may additionally opt in to nested incremental reuse of the children.
By default, the children are elaborated from top to bottom, but directives may also specify a custom order; however, because "unchanged" for purposes of incrementality includes source position, the custom order may impede reuse.

Directives can be made incremental by elaborating them using {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen`, as described in the section {ref "incremental-directives"}[Incremental Directives].
The manual genre's {name Verso.Stem.paragraph}`paragraph`, {name Verso.Stem.row}`row`, {name Verso.Stem.draftBlock}`draft`, {name Verso.Stem.table}`table`, {name Verso.Stem.InlineLean.leanSection}`leanSection`, {name Verso.Genre.Manual.tactic}`tactic` and {name Verso.Genre.Manual.conv}`conv`, the blog genre's {name Verso.Genre.Blog.htmlDiv}`htmlDiv`, {name Verso.Genre.Blog.html}`html` and the directives of block components, and the tutorial genre's {name Verso.Genre.Tutorial.displayOnly}`displayOnly` and {name Verso.Genre.Tutorial.codeOnly}`codeOnly` are incremental.
In a table, editing in a cell reuses the rows and cells before it.

Custom orders may be specified via prioritization callbacks or using an extraction mechanism that provides more control.
Prioritization simply reorders the elaboration of `Incremental.elabChildrenThen`, while extraction adds a custom state.
Directives use extraction by elaborating their contents with {name Verso.Doc.Elab.Incremental.extractThen}`Incremental.extractThen`, as described in the section {ref "incremental-extraction"}[Extraction].

The fields `blocks` and `priorParts` of `Verso.Doc.Elab.PartFrame` and the field `useSites` of `Verso.Doc.Elab.DocUses` are now `Lean.PersistentArray`s instead of `Array`s, and the link and footnote tables of `Verso.Doc.Elab.DocElabM.State` and `Verso.Doc.Elab.PartElabM.State` are now `Lean.PersistentHashMap`s instead of `Std.HashMap`s.
