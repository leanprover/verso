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
  tag := "article-genre"
  prs := [1200]

#doc (Manual) "Article Genre" =>

Verso now includes an {name Verso.Genre.Article}`Article` genre for writing research papers.
Built on the STEM meta-genre, articles can reuse extensions from the manual genre.

Articles may be configured to render into a number of _editions_, which are specific output configurations.
Examples include an HTML preprint, an anonymous review version for a particular publisher's LaTeX template, or a camera-ready copy.
Article content may be conditional on edition properties; it's possible to suppress the acknowledgments in anonymous versions, for example.
