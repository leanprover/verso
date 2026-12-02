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
  tag := "repaired-html-nesting"
  prs := [1132]

#doc (Manual) "Repaired HTML Nesting" =>

Verso now replaces incorrectly-nested HTML elements to avoid unpredictable output rendering.
When an incorrect nesting occurs, such as `<a>` inside `<a>`, the inner element becomes a `<span>` or `<div>` with a `data-verso-former` attribute that contains the original tag.
Global attributes such as `class` and `id` stay on the replacement, while every other attribute is renamed with the prefix `data-verso-former-` and the original tag, so `href` on a replaced link becomes `data-verso-former-a-href`.
Stylesheets and scripts that select one of these elements by its tag may wish to select `[data-verso-former="a"]` or the corresponding value.
