/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import VersoArticle

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := false
  tag := "suppressible-fallback"
  prs := [1216]

#doc (Manual) "Fallbacks for Suppressed HTML" =>

Verso's HTML hoisting allows content to be suppressed in certain contexts instead of hoisted.
It now supports a fallback for suppression, allowing suppression to e.g. remove hovers while preserving textual content.
The table of contents in {name}`Manual` and {name Verso.Genre.Article}`Article` genres now suppresses the kind `navigation`, as do the copies of a manual's title in its header and sidebar.
