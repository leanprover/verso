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
  tag := "search-mount"
  prs := [1196]

#doc (Manual) "Attribute-Based Search Box Placement" =>

The search box is now placed in an element with the `data-verso-search-mount` attribute, rather than requiring a `header` element.
Custom page templates that load the search box must therefore now place the attribute on some element.
