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
  tag := "search-shortcut"
  prs := [1195]

#doc (Manual) "Keyboard Shortcut for Search" =>

In genres that use Verso's standard search box, typing `/` outside a text field now focuses the search.
