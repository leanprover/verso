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
  breaking := true
  tag := "scoped-variable-highlighting"
  prs := [1145]

#doc (Manual) "HTML: Variable Highlighting Accuracy" =>

Hovering over a local variable in highlighted Lean code uses internal variable IDs to match other occurrences to highlight.
However, these IDs are not globally unique, and earlier versions of Verso would spuriously highlight unrelated names.
This has been made much more accurate.

{name}`Verso.Code.highlightCodeWithInfos` now takes a scope as its first argument, which keeps the variables of separately highlighted code apart.
Callers should pass a name that identifies the code, such as the name of the declaration whose signature is being highlighted.
{name}`Verso.Genre.Manual.InlineLean.saveAndReportMessages` now takes the highlighted messages to save, as produced by {name}`Verso.Genre.Manual.InlineLean.highlightOutputs`.
