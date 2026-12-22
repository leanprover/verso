/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Json
public import Lean.Elab.Term
meta import Verso.Instances.Deriving

set_option doc.verso true

/-! The form of a citation and the part of a work that it points to. -/

namespace Verso.Stem.Citation

open Lean (ToJson FromJson Quote)

public section

/-- How a citation appears in the text. -/
inductive Style where
  /-- The authors are part of the sentence, as in {lit}`Knuth (1984)`. -/
  | textual
  /-- The whole citation is in parentheses, as in {lit}`(Knuth, 1984)`. -/
  | parenthetical
  /-- The full reference appears in the text. -/
  | here
deriving Inhabited, Repr, BEq, Hashable, ToJson, FromJson, Quote

/-- The kind of part that a locator points to. -/
inductive LocatorKind where
  | chapter
  | section
  | theorem
  | proposition
  | lemma
  | corollary
  | page
  | equation
  | figure
deriving Inhabited, Repr, BEq, Hashable, ToJson, FromJson, Quote

/--
Reads the name of a locator kind.

Each kind has its full name and abbreviations, such as {lit}`lemma` and {lit}`lem`. Letter case is
insignificant.
-/
def LocatorKind.parse? (name : String) : Option LocatorKind :=
  match name.trimAscii.toString.toLower with
  | "chapter" | "ch" => some .chapter
  | "section" | "sec" => some .section
  | "theorem" | "thm" => some .theorem
  | "proposition" | "prop" => some .proposition
  | "lemma" | "lem" => some .lemma
  | "corollary" | "cor" => some .corollary
  | "page" | "p" | "pp" => some .page
  | "equation" | "eq" => some .equation
  | "figure" | "fig" => some .figure
  | _ => none

/-- The text of a locator kind in a citation. -/
def LocatorKind.text : LocatorKind → String
  | .chapter => "Chapter"
  | .section => "Section"
  | .theorem => "Theorem"
  | .proposition => "Proposition"
  | .lemma => "Lemma"
  | .corollary => "Corollary"
  | .page => "p."
  | .equation => "Equation"
  | .figure => "Figure"

/-- The part of a work that a citation points to, such as {lit}`Lemma 3`. -/
structure Locator where
  /-- The kind of part. -/
  kind : Option LocatorKind := none
  /-- The number or name of the part. -/
  index : Option String := none
deriving Inhabited, Repr, BEq, Hashable, ToJson, FromJson, Quote

/-- The index of a locator without surrounding whitespace, when it has characters. -/
def Locator.index? (locator : Locator) : Option String :=
  locator.index.map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/--
The text of a locator in a citation, such as {lit}`Lemma 3`.

The result is {name}`none` when the locator has neither a kind nor an index.
-/
def Locator.text? (locator : Locator) : Option String :=
  match locator.kind, locator.index? with
  | none, none => none
  | some kind, none => some kind.text
  | none, some index => some index
  | some kind, some index => some s!"{kind.text} {index}"
