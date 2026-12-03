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
  tag := "missing-docstring-metric"
  prs := [1136]

#doc (Manual) "Metrics for Missing Docstrings" =>

Each docstring that is missing while {option}`verso.docstring.allowMissing` is enabled or the `+allowMissing` flag is set is now recorded as a code quality entry, so `lake lint --code-quality` lists the undocumented declarations.
Each entry is named `verso.docstring.missing`.
Its source is the module in which the docstring is shown, and its value is a dictionary whose key is the undocumented declaration's name.
An entry is included for each occurrence of the same undocumented name.
