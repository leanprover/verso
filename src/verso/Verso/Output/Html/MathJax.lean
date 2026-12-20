/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.DataDir

set_option linter.missingDocs true

namespace Verso.Output.Html

/-- A math font that MathJax renders with. -/
public inductive MathJax.Font where
  /-- New Computer Modern Math. -/
  | newComputerModern
  /-- STIX Two Math. -/
  | stixTwo
  /-- TeX Gyre Schola Math. -/
  | schola
deriving DecidableEq, Repr, Inhabited

/-- MathJax's name for the font. -/
public def MathJax.Font.name : MathJax.Font → String
  | .newComputerModern => "mathjax-newcm"
  | .stixTwo => "mathjax-stix2"
  | .schola => "mathjax-schola"

/--
Writes MathJax, its fonts and their licenses to {name}`dir`.

The directory then contains all of MathJax's files, the fonts in {lit}`fonts`, the fonts' licenses
in {lit}`licenses`, and {lit}`verso-mathjax.js`, which configures MathJax and renders Verso's math
with it. A page loads {lit}`verso-mathjax.js` and then {lit}`tex-chtml-nofont.js`, which is MathJax.
The files come from Verso's data files, which {name}`Verso.dataDir` finds.
-/
public def writeMathJax (dir : System.FilePath) : IO Unit :=
  Verso.copyDataDir "mathjax" dir

/--
A script that selects the font that {lit}`verso-mathjax.js` renders math in.

A page runs it before {lit}`verso-mathjax.js`. Without it, math is rendered in New Computer Modern.
-/
public def MathJax.fontScript (font : MathJax.Font) : String :=
  s!"window.versoMathJaxFont = {font.name.quote};"
