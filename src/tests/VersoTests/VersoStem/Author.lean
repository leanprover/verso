/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoStem.Author

set_option doc.verso true

namespace Verso.Tests.VersoStem.Author

open Verso.Stem

/-! Tests for splitting contributor names and converting them to CSL-JSON. -/

/-- Shows the CSL-JSON for each name, with parts from splitting its display form. -/
def parsed (names : List String) : IO Unit :=
  for n in names do
    IO.println s!"{n}: {(Author.Name.parse n).toCsl.compress}"

/--
info: Ada Example: {"family":"Example","given":"Ada"}
Ludwig van Beethoven: {"family":"Beethoven","given":"Ludwig","non-dropping-particle":"van"}
Jean de La Fontaine: {"family":"La Fontaine","given":"Jean","non-dropping-particle":"de"}
Charles Louis de la Vallée Poussin: {"family":"Vallée Poussin","given":"Charles Louis","non-dropping-particle":"de la"}
Plato: {"family":"Plato"}
Jean-Paul Sartre: {"family":"Sartre","given":"Jean-Paul"}
J. R. R. Tolkien: {"family":"Tolkien","given":"J. R. R."}
bell hooks: {"family":"hooks","non-dropping-particle":"bell"}
Jean d’Alembert: {"family":"Alembert","given":"Jean","non-dropping-particle":"d’"}
Jean d'Alembert: {"family":"Alembert","given":"Jean","non-dropping-particle":"d'"}
Flann O’Brien: {"family":"O’Brien","given":"Flann"}
Jean D’Alembert: {"family":"D’Alembert","given":"Jean"}
Émile Zola: {"family":"Zola","given":"Émile"}
: {}
-/
#guard_msgs in
#eval parsed [
  "Ada Example", "Ludwig van Beethoven", "Jean de La Fontaine",
  "Charles Louis de la Vallée Poussin", "Plato", "Jean-Paul Sartre", "J. R. R. Tolkien",
  "bell hooks", "Jean d’Alembert", "Jean d'Alembert", "Flann O’Brien", "Jean D’Alembert",
  "Émile Zola", ""
]

/-- info: #["van Beethoven", "d’Alembert", "d'Alembert"] -/
#guard_msgs in
#eval #[("van", "Beethoven"), ("d’", "Alembert"), ("d'", "Alembert")].map fun (p, f) =>
  Author.Name.joinParticle p f

/-- An explicit name keeps its display form and uses exactly the parts that it's given. -/
def hooks : Author.Name :=
  { display := "bell hooks", parts := some { family := some "hooks", given := some "bell" } }

/-- info: "bell hooks" -/
#guard_msgs in
#eval hooks.display

/-- info: {"family":"hooks","given":"bell"} -/
#guard_msgs in
#eval IO.println hooks.toCsl.compress

/--
info: {"comma-suffix":true,"family":"Yamada","given":"Taro","static-ordering":true,"suffix":"Jr."}
-/
#guard_msgs in
#eval
  let parts : Author.Name.Parts :=
    { family := some "Yamada", given := some "Taro", suffix := some (.afterComma "Jr."),
      order := .familyFirst }
  IO.println ({ display := "Yamada Taro, Jr.", parts } : Author.Name).toCsl.compress

/-- info: {"literal":"The Lean Developers"} -/
#guard_msgs in
#eval IO.println ({ display := "The Lean Developers" } : Author.Name).toCsl.compress
