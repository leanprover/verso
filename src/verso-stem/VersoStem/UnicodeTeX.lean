/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Std.Data.HashMap

set_option doc.verso true

public section

namespace Verso.Stem.UnicodeTeX

/-- A TeX rendering of a Unicode character for engines that can't use OpenType fonts. -/
structure Rendering where
  /-- The TeX math that shows the character. -/
  math : String
  /-- Whether the math uses commands from the {lit}`amssymb` package. -/
  amssymb : Bool := false

/-- A rendering that is plain TeX math. -/
private def m (math : String) : Rendering := { math }

/-- A rendering that uses {lit}`amssymb`. -/
private def ams (math : String) : Rendering := { math, amssymb := true }

/-- A subscript. -/
private def sub (s : String) : Rendering := m ("{}_{" ++ s ++ "}")

/-- A superscript. -/
private def sup (s : String) : Rendering := m ("{}^{" ++ s ++ "}")

/--
TeX renderings of the characters that are common in Lean code and its output.

The renderings are math, so they don't depend on the text font's encoding.
-/
def table : Std.HashMap Char Rendering := .ofList [
  -- Logic
  ('∀', m "\\forall"), ('∃', m "\\exists"), ('∄', ams "\\nexists"), ('¬', m "\\lnot"),
  ('∧', m "\\land"), ('∨', m "\\lor"), ('⊢', m "\\vdash"), ('⊨', m "\\models"),
  ('⊤', m "\\top"), ('⊥', m "\\bot"),
  -- Arrows
  ('→', m "\\to"), ('←', m "\\leftarrow"), ('↔', m "\\leftrightarrow"), ('⇒', m "\\Rightarrow"),
  ('⇐', m "\\Leftarrow"), ('⇔', m "\\Leftrightarrow"), ('↦', m "\\mapsto"), ('↪', m "\\hookrightarrow"),
  ('↠', ams "\\twoheadrightarrow"), ('↑', m "\\uparrow"), ('↓', m "\\downarrow"), ('⇑', m "\\Uparrow"),
  ('↥', m "\\Uparrow"), ('⟶', m "\\longrightarrow"), ('⟹', m "\\Longrightarrow"),
  -- Relations
  ('≠', m "\\neq"), ('≤', m "\\leq"), ('≥', m "\\geq"), ('≡', m "\\equiv"), ('≈', m "\\approx"),
  ('≃', m "\\simeq"), ('≅', m "\\cong"), ('∼', m "\\sim"), ('≪', m "\\ll"), ('≫', m "\\gg"),
  ('∣', m "\\mid"), ('∈', m "\\in"), ('∉', m "\\notin"), ('∋', m "\\ni"), ('⊆', m "\\subseteq"),
  ('⊂', m "\\subset"), ('⊇', m "\\supseteq"), ('⊃', m "\\supset"), ('≺', m "\\prec"),
  ('≼', m "\\preceq"),
  -- Operators
  ('∘', m "\\circ"), ('×', m "\\times"), ('÷', m "\\div"), ('·', m "\\cdot"), ('⬝', m "\\cdot"),
  ('•', m "\\bullet"), ('∗', m "\\ast"), ('⊕', m "\\oplus"), ('⊗', m "\\otimes"), ('∪', m "\\cup"),
  ('∩', m "\\cap"), ('⋃', m "\\bigcup"), ('⋂', m "\\bigcap"), ('⊓', m "\\sqcap"), ('⊔', m "\\sqcup"),
  ('∖', m "\\setminus"), ('∑', m "\\sum"), ('∏', m "\\prod"), ('∫', m "\\int"), ('∂', m "\\partial"),
  ('√', m "\\surd"), ('∅', m "\\emptyset"), ('∞', m "\\infty"), ('′', m "\\prime"), ('‖', m "\\|"),
  ('⋯', m "\\cdots"), ('★', m "\\star"), ('✝', m "\\dagger"), ('▸', ams "\\blacktriangleright"),
  ('▹', m "\\triangleright"), ('▼', ams "\\blacktriangledown"),
  -- Brackets
  ('⟨', m "\\langle"), ('⟩', m "\\rangle"), ('⟦', m "[\\![" ), ('⟧', m "]\\!]"),
  ('⦃', m "\\{\\!|"), ('⦄', m "|\\!\\}"), ('⟮', m "(\\!("), ('⟯', m ")\\!)"), ('⌊', m "\\lfloor"),
  ('⌋', m "\\rfloor"), ('⌈', m "\\lceil"), ('⌉', m "\\rceil"), ('⁅', m "\\lbrack"), ('⁆', m "\\rbrack"),
  -- Letterlike symbols
  ('ℕ', ams "\\mathbb{N}"), ('ℤ', ams "\\mathbb{Z}"), ('ℚ', ams "\\mathbb{Q}"), ('ℝ', ams "\\mathbb{R}"),
  ('ℂ', ams "\\mathbb{C}"), ('ℓ', m "\\ell"), ('𝒫', m "\\mathcal{P}"),
  -- Greek
  ('α', m "\\alpha"), ('β', m "\\beta"), ('γ', m "\\gamma"), ('δ', m "\\delta"), ('ε', m "\\varepsilon"),
  ('ζ', m "\\zeta"), ('η', m "\\eta"), ('θ', m "\\theta"), ('ι', m "\\iota"), ('κ', m "\\kappa"),
  ('λ', m "\\lambda"), ('μ', m "\\mu"), ('ν', m "\\nu"), ('ξ', m "\\xi"), ('ο', m "o"), ('π', m "\\pi"),
  ('ρ', m "\\rho"), ('σ', m "\\sigma"), ('τ', m "\\tau"), ('υ', m "\\upsilon"), ('φ', m "\\varphi"),
  ('χ', m "\\chi"), ('ψ', m "\\psi"), ('ω', m "\\omega"), ('ϕ', m "\\phi"), ('ϵ', m "\\epsilon"),
  ('Γ', m "\\Gamma"), ('Δ', m "\\Delta"), ('Θ', m "\\Theta"), ('Λ', m "\\Lambda"), ('Ξ', m "\\Xi"),
  ('Π', m "\\Pi"), ('Σ', m "\\Sigma"), ('Υ', m "\\Upsilon"), ('Φ', m "\\Phi"), ('Ψ', m "\\Psi"),
  ('Ω', m "\\Omega"),
  -- Subscripts and superscripts
  ('₀', sub "0"), ('₁', sub "1"), ('₂', sub "2"), ('₃', sub "3"), ('₄', sub "4"), ('₅', sub "5"),
  ('₆', sub "6"), ('₇', sub "7"), ('₈', sub "8"), ('₉', sub "9"), ('₊', sub "+"), ('₋', sub "-"),
  ('₌', sub "="), ('₍', sub "("), ('₎', sub ")"), ('ₐ', sub "a"), ('ₑ', sub "e"), ('ₒ', sub "o"),
  ('ₓ', sub "x"), ('ₕ', sub "h"), ('ᵢ', sub "i"), ('ⱼ', sub "j"), ('ₖ', sub "k"), ('ₗ', sub "l"),
  ('ₘ', sub "m"), ('ₙ', sub "n"), ('ₚ', sub "p"), ('ₛ', sub "s"), ('ₜ', sub "t"), ('ᵤ', sub "u"),
  ('ᵥ', sub "v"), ('⁰', sup "0"), ('¹', sup "1"), ('²', sup "2"), ('³', sup "3"), ('⁴', sup "4"),
  ('⁵', sup "5"), ('⁶', sup "6"), ('⁷', sup "7"), ('⁸', sup "8"), ('⁹', sup "9"), ('⁺', sup "+"),
  ('⁻', sup "-"), ('⁼', sup "="), ('⁽', sup "("), ('⁾', sup ")"), ('ⁿ', sup "n"), ('ⁱ', sup "i"),
  ('ᵀ', sup "T")
]

/--
Whether LaTeX shows the character without a declaration, with UTF-8 input and the {lit}`T1` font
encoding.

These are the Latin letters with diacritics and the common typographic punctuation.
-/
def latexSupports (c : Char) : Bool :=
  c.val < 0x80 ||
  (0xA0 ≤ c.val && c.val ≤ 0x17F) ||
  [0x2013, 0x2014, 0x2018, 0x2019, 0x201A, 0x201C, 0x201D, 0x201E, 0x2020, 0x2021, 0x2022, 0x2026,
    0x2030, 0x2039, 0x203A, 0x20AC].contains c.val
