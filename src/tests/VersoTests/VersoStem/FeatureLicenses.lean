/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoStem

open Verso.Stem

/-! Enabling a bundled feature brings its license with it, however the feature is enabled. -/

/-- info: true -/
#test_msgs in
#eval ({ features := {.math} } : HtmlAssets).allLicenseInfo.contains Licenses.KaTeX

/-- info: true -/
#test_msgs in
#eval (({} : HtmlAssets).combine { features := {.math} }).allLicenseInfo.contains Licenses.KaTeX

/-- info: false -/
#test_msgs in
#eval ({} : HtmlAssets).allLicenseInfo.contains Licenses.KaTeX

/-! The page's math renderer decides which license math rendering brings. -/

/-- info: (false, true) -/
#test_msgs in
#eval
  let licenses := ({ features := {.math}, mathRenderer := some .mathJax } : HtmlAssets).allLicenseInfo
  (licenses.contains Licenses.KaTeX, licenses.contains Licenses.MathJax)

/-- info: some (Verso.Stem.MathRenderer.mathJax) -/
#test_msgs in
#eval (({ features := {.math} } : HtmlAssets).combine { mathRenderer := some .mathJax }).mathRenderer
