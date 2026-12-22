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
  tag := "bibtex-citations"
  prs := [1219]

#doc (Manual) "BibTeX Databases and Citations" =>

STEM genres ({name Verso.Genre.Article}`Article` and {name}`Manual`) now support a much richer model for citations, based on BibTeX.
All source types supported by BibTeX and `biblatex` are now supported both as ordinary Lean definitions and by importing BibTeX databases using the `bibtex_database` command.
The {name Bibliography.Citable}`Citable` type and its records are now deprecated in favor of {name Verso.Stem.Reference}`Reference`.
