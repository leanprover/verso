/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
meta import all VersoManual.Docstring

namespace Verso.Tests.VersoManual.Docstring

open Verso.Genre.Manual

/-! ## Tests for `indentColumn`

`indentColumn` finds the smallest indentation of any nonblank line, which is the common indentation
to strip when rendering a docstring's code block.
-/

/-- info: 0 -/
#test_msgs in
#eval indentColumn ""
/-- info: 0 -/
#test_msgs in
#eval indentColumn "abc"
/-- info: 3 -/
#test_msgs in
#eval indentColumn "   abc"
/-- info: 3 -/
#test_msgs in
#eval indentColumn "   abc\n\n   def"
/-- info: 2 -/
#test_msgs in
#eval indentColumn "   abc\n\n  def"
/-- info: 2 -/
#test_msgs in
#eval indentColumn "   abc\n\n  def\n    a"

/-! ## Tests for `tryTacticName`

Inline code in a docstring that names one tactic gets that tactic's documentation. When several
tactics share the name, the code is highlighted as a keyword without documentation or a link.
-/

section
open Lean Elab Tactic.Doc
open Verso.Doc.Elab

meta def exampleTactics : Array TacticDoc := #[
  { internalName := `withDot, userName := "match", tags := {}, docString := some "No alternatives", extensionDocs := #[] },
  { internalName := `withAlts, userName := "match", tags := {}, docString := some "Alternatives", extensionDocs := #[] },
  { internalName := `arith, userName := "omega", tags := {}, docString := some "Arithmetic", extensionDocs := #[] }
]

/--
The internal names and docstrings from `exampleTactics` that occur in the result of `tryTacticName`.
-/
meta def tacticNameResult (str : String) : TermElabM (Array String) := do
  let ctx := {
    genreSyntax := .missing, genre := mkConst ``Verso.Genre.Manual, refsAllowed := .always,
    docReconstructionPlaceholder := none, docConstName := .anonymous
  }
  let (tm, _) ← (tryTacticName exampleTactics str).run ctx default default
  let found := toString tm.raw
  return exampleTactics.flatMap (fun t => #[t.internalName.toString, t.docString.getD ""])
    |>.filter (found.contains ·)

/-- info: #["arith", "Arithmetic"] -/
#test_msgs in
#eval tacticNameResult "omega"
/-- info: #[] -/
#test_msgs in
#eval tacticNameResult "match"
/-- error: Not a tactic name: simp -/
#test_msgs in
#eval tacticNameResult "simp"

end
