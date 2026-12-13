/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := false
  tag := "manual-epub-export"
  prs := [1151]

#doc (Manual) "Manual EPUB Export" =>

Manuals can now export EPUB 3 with `--with-epub`.

The export includes a nested table of contents, local images, and selectable Lean code with syntax highlighting.
Equations use MathML for offline reading.
See {ref "manual-epub"}[EPUB output] for cover and build options.
