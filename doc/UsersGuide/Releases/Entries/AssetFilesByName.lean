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
  tag := "asset-files-by-name"
  prs := [1184]

#doc (Manual) "Deterministic Retention of Clashing HTML Assets" =>

Named HTML assets are now tracked by their names, with duplicate filenames resolved deterministically.
