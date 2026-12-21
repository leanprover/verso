/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoManual
import VersoStem.LengthSyntax

set_option doc.verso true

namespace Verso.Tests.VersoStem.Lengths

open Lean Verso Doc Elab ArgParse Genre Manual
open Verso.Stem

/-! Tests for lengths and their syntax. -/

/-! Equal lengths are equal however they're written. -/

/-- info: true -/
#test_msgs in
#eval length%(0.9textwidth - 1cm) == length%(-1cm + 0.9 textwidth)

/-- info: true -/
#test_msgs in
#eval length%(10mm) == length%(1cm) && length%(72.27pt) == length%(2.54cm)

/-- info: true -/
#test_msgs in
#eval length%(2 * (1em - 1ex) + 1ex) == length%(2em - 1ex)

/-! Each unit, a scaled group, and negation. -/

/-- info: { textWidth := 1, lineWidth := 1, em := 1, ex := 1, cm := 2 / 5 } -/
#test_msgs in
#eval length%(1textwidth + 1linewidth + 1em + 1ex + 3mm + 0.1cm)

/-- info: { lineWidth := -1 / 2, em := 1, ex := 2, cm := 1 / 2 } -/
#test_msgs in
#eval length%(1em + 2 ex - (0.5 * (1linewidth - 10mm)))

/-- info: { cm := -508 / 7227 } -/
#test_msgs in
#eval length%(-2pt)

/-! A length that's a function argument. -/

/-- info: true -/
#test_msgs in
#eval id length%(1textwidth) == length%(1 textwidth)

/-! A length survives a round trip through JSON. -/

/-- info: true -/
#test_msgs in
#eval
  let x := length%(0.9textwidth - 3pt + 1.5em)
  match (fromJson? (toJson x) : Except String Length) with
  | .ok y => y == x
  | .error _ => false

/-! Lengths lower to TeX dimensions and CSS widths. -/

/--
info: \dimexpr 0.9\textwidth - 1cm\relax
calc(0.9 * var(--verso-text-width) - 1cm)
\dimexpr 0pt\relax
0px
\dimexpr 1\textwidth\relax
var(--verso-text-width)
\dimexpr -1\textwidth\relax
calc(-1 * var(--verso-text-width))
\dimexpr 0.5\linewidth + 0.33333em\relax
calc(50% + 0.33333em)
\dimexpr -0.07029cm\relax
-0.07029cm
-/
#test_msgs in
#eval
  for x in [length%(0.9textwidth - 1cm), length%(0cm), length%(1textwidth), length%(-1textwidth),
      length%(0.5linewidth + 1em) - (2 : Rat) / 3 * length%(1em), length%(-2pt)] do
    IO.println x.toTeX
    IO.println x.toCss

/-! A string argument has the same syntax, with errors at their positions in the string. -/

structure LengthArg where
  width : Length

instance : FromArgs LengthArg DocElabM where
  fromArgs := LengthArg.mk <$> .positional `width .length

@[role]
def showLength : RoleExpanderOf LengthArg
  | { width }, _ => ``(Verso.Doc.Inline.text $(quote (toString (repr width))))

/--
error: expected a unit (textwidth, linewidth, em, ex, cm, mm or pt)
---
error: Expected '+', '-' or the end of the length
---
error: unexpected end of input; expected '(', '-' or number
---
error: expected '(', '-' or number
-/
#test_msgs in
#docs (Manual) badLengths "Lengths" :=
:::::::
{showLength "2"}[] {showLength "1cm 2"}[] {showLength "1cm -"}[] {showLength "0.5 * (1textwidth - 2em)"}[] {showLength "textwidth"}[]
:::::::
