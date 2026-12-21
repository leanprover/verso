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
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "incremental-top-level-blocks"
  prs := [1146, 1147]

#doc (Manual) "Nested Incremental Elaboration" =>

Verso now supports Lean's incrementality mechanism.
When a top-level block is unmodified, Verso now skips re-elaborating it and reuses the cached elaboration results.
Additionally, when a list item, description list item, or the contents of a block quote are unmodified, Verso skips re-elaboration, down to any level of nesting.
This nested incrementality is available only to built-in blocks.

The fields `blocks` and `priorParts` of `Verso.Doc.Elab.PartFrame` and the field `useSites` of `Verso.Doc.Elab.DocUses` are now `Lean.PersistentArray`s instead of `Array`s, and the link and footnote tables of `Verso.Doc.Elab.DocElabM.State` and `Verso.Doc.Elab.PartElabM.State` are now `Lean.PersistentHashMap`s instead of `Std.HashMap`s.
