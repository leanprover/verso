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
  tag := "details-underline"
  prs := [1214]

#doc (Manual) "Theme Variables for Popover Triggers" =>

The article genre uses popovers for author details and other cases where a `<details>`/`<summary>` element would not work well.
The new class `opens-details` applies consistent formatting to such text, determined by the following CSS variables: `--verso-details-underline-color`, `--verso-details-underline-style`, `--verso-details-underline-highlight-color` and `--verso-details-underline-highlight-style`.
