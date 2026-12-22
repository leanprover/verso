/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases Verso.Stem

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := false
  tag := "mathjax"
  prs := [1191, 1211]

#doc (Manual) "Bundled MathJax" =>

Verso now bundles MathJax in addition to KaTeX.
The HTML features have been refactored and no longer refer to specific math rendering libraries, but rather to the presence of a math renderer ({name}`HtmlFeature.math`).
The {name HtmlAssets.mathRenderer}`mathRenderer` field of {name}`HtmlAssets` determines which library is used.
