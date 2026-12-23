/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import MultiVerso.InternalId
public import MultiVerso.Link
public import MultiVerso.Slug
public import VersoStem.Citation.Locator
public import VersoStem.Citation.Source

set_option doc.verso true

/-!
The citations of a document.

A genre keeps a {lit}`CitationState` in its traversal state. The state holds the references that
the document cites and the places that cite them.
-/

namespace Verso.Stem.Citation

open Lean (ToJson FromJson)
open Verso.Multi

public section

/-- The header of a chapter or section that contains a citation. -/
structure Heading where
  title : String
  /-- The header's number, such as {lit}`2.1`. -/
  number : Option String := none
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- One place that cites a reference. -/
structure CiteUse where
  /-- The identifier of the citing element. -/
  id : InternalId
  /-- The link to the citing element. -/
  link : Option Link := none
  /-- The chapter that contains the citation. -/
  chapter : Option Heading := none
  /-- The innermost section that contains the citation, when it is inside a chapter's section. -/
  «section» : Option Heading := none
  /-- The part of the reference that the citation points to. -/
  locator : Locator := {}
deriving Inhabited, Repr, BEq, ToJson, FromJson

/--
The citations of a document, for references of type {name}`ρ`.

Both arrays are ordered by label, so equal states have equal serializations.
-/
structure CitationState (ρ : Type) where
  /-- The cited references, by label. -/
  cited : Array (Lean.Name × ρ) := #[]
  /-- The places that cite each label. -/
  uses : Array (Lean.Name × Array CiteUse) := #[]
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- A cited reference, ready for a list of works cited. -/
structure CitedReference (ρ : Type) where
  label : Lean.Name
  reference : ρ
  /--
  The letter that follows the year, such as {lit}`a`.

  It is empty unless several cited references share their short author text and year.
  -/
  yearSuffix : String := ""
  /-- The HTML identifier of the reference in the list of works cited. -/
  htmlId : Slug
  /-- The places that cite the reference. -/
  uses : Array CiteUse := #[]

namespace CitationState

variable {ρ : Type}

/--
Returns the cited references in the order of a list of works cited.

The references are ordered by author, year and title. References that share their short author
text and year get the year suffixes {lit}`a`, {lit}`b`, and so on.
-/
def references [Source ρ] (state : CitationState ρ) : Array (CitedReference ρ) := Id.run do
  -- Each reference's sort key and the author text and year that its suffix depends on.
  let keyed :=
    state.cited.map fun (label, reference) => (
      Source.sortKey reference,
      label,
      reference,
      (Source.authorText reference, Source.year reference)
    )
  let sorted := keyed.qsort fun (k1, l1, _) (k2, l2, _) => k1 < k2 || (k1 == k2 && l1.cmp l2 == .lt)
  -- The number of references that share each author text and year.
  let mut groupSizes : Std.HashMap (String × String) Nat := {}
  for (_, _, _, group) in sorted do
    groupSizes := groupSizes.insert group (groupSizes.getD group 0 + 1)
  let uses : Std.HashMap Lean.Name (Array CiteUse) :=
    ({} : Std.HashMap Lean.Name (Array CiteUse)).insertMany state.uses
  let mut seen : Std.HashMap (String × String) Nat := {}
  let mut out : Array (CitedReference ρ) := #[]
  let mut ids : Std.HashSet Slug := {}
  for (_, label, reference, group) in sorted do
    let index := seen.getD group 0
    seen := seen.insert group (index + 1)
    let yearSuffix := if groupSizes.getD group 0 ≤ 1 then "" else suffixOf index
    -- Different labels can have the same slug, so later ones get a number.
    let base := s!"--ref-{label}".sluggify
    let mut htmlId := base
    let mut n := 2
    while ids.contains htmlId do
      htmlId := s!"{base}-{n}".sluggify
      n := n + 1
    ids := ids.insert htmlId
    out := out.push { label, reference, yearSuffix, htmlId, uses := uses.getD label #[] }
  return out
where
  /-- The year suffix for an index in a group: {lit}`a` to {lit}`z`, then {lit}`aa`. -/
  suffixOf (i : Nat) : String :=
    let letter := Char.ofNat ('a'.toNat + i % 26)
    if i < 26 then letter.toString else suffixOf (i / 26 - 1) ++ letter.toString

end CitationState
