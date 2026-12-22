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
  breaking := false
  tag := "output-clashes"
  prs := [1217]

#doc (Manual) "Clashing Output Files Are Reported" =>

The manual genre no longer unconditionally emits files.
Instead, it checks for multiple attempts to write the same file, failing if this is detected.
This is done by creating a file tree object ahead of time.
As a consequence, {name}`emitFindHtml`, {name}`emitSearchResultsHtml` and {name}`emitTocResizeJs` are deprecated in favor of {name}`addFindFiles`, {name}`addSearchResultsPage` and {name}`addSupportFiles`.
