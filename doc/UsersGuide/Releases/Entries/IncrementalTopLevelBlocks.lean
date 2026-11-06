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
  tag := "incremental-top-level-blocks"
  prs := [1146]

#doc (Manual) "Reuse of Unchanged Top-Level Blocks" =>

Verso now supports Lean's incrementality mechanism.
When a top-level block is unmodified, Verso now skips re-elaborating it and reuses the cached elaboration results.
This is an important step towards full nested incrementality, but it changes only the internals of Verso rather than the user-visible behavior.
