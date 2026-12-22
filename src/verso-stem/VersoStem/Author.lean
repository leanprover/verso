/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json
import VersoStem.Unicode.Case
import VersoUtil.Strings

set_option doc.verso true

public section

open Lean (Json ToJson FromJson)
open Verso.Strings (intercalate)

namespace Verso.Stem.Author

/-- A suffix of a person's name, such as {lit}`Jr.` or {lit}`III`. -/
inductive Name.Suffix where
  /-- A suffix that follows the family name directly, as in {lit}`John Doe III`. -/
  | plain (text : String)
  /-- A suffix that follows the family name after a comma, as in {lit}`John Doe, Jr.`. -/
  | afterComma (text : String)
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/-- The text of the suffix. -/
def Name.Suffix.text : Name.Suffix → String
  | .plain text | .afterComma text => text

/-- The order in which the parts of a person's name are written. -/
inductive Name.Order where
  /-- The given name comes first, and citation styles may reorder the name. -/
  | givenFirst
  /-- The family name always comes first, as is usual for many East Asian names. -/
  | familyFirst
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/--
The parts of a person's name, following the name model of CSL-JSON.

Citation styles and bibliography backends use the parts to sort, abbreviate and reorder names.
-/
structure Name.Parts where
  /-- The family name, without particles. -/
  family : Option String := none
  /-- The given names. -/
  given : Option String := none
  /--
  A particle that citation styles leave out when they show only the family name, such as the
  {lit}`de` in {lit}`Charles de Gaulle`.
  -/
  droppingParticle : Option String := none
  /--
  A particle that stays with the family name, such as the {lit}`van` in
  {lit}`Ludwig van Beethoven`.
  -/
  nonDroppingParticle : Option String := none
  /-- The suffix, such as {lit}`Jr.`. -/
  suffix : Option Name.Suffix := none
  /-- The order in which the parts are written. -/
  order : Name.Order := .givenFirst
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/-- The name of an author or other contributor. -/
structure Name where
  /-- The name as it is shown, exactly as written. -/
  display : String
  /--
  The parts of the name, for citation styles and bibliography backends. A name without parts, such
  as the name of an organization, is never split or abbreviated.
  -/
  parts : Option Name.Parts := none
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/--
Joins a particle to the family name that follows it.

A particle that ends in an apostrophe, such as the {lit}`d’` in {lit}`d’Alembert`, is joined
without a space.
-/
def Name.joinParticle (particle family : String) : String :=
  if particle.endsWith "’" || particle.endsWith "'" then
    particle ++ family
  else
    s!"{particle} {family}"

/--
Splits a person's name into parts with BibTeX's rules for names of the form
{lit}`First von Last`.

The name is split into words at whitespace. The particle runs from the first to the last word that
starts with a lowercase letter, but never includes the last word. The family name is everything
after the particle, or the last word if there is no particle. The given names are everything
before the particle or the family name.

Without such a particle, a family name that starts with a lowercase particle that ends in an
apostrophe, such as {lit}`d’Alembert`, is split into the particle and the family name.
-/
def Name.Parts.parse (display : String) : Name.Parts := Id.run do
  let words := (display.split Char.isWhitespace).toArray.filter (!·.isEmpty)
  let lower (w : String.Slice) := w.front?.any Unicode.isUnicodeLower
  let join (ws : Array String.Slice) : Option String :=
    if ws.isEmpty then none else some (intercalate " " (ws.map (·.copy)))
  let n := words.size
  let mut firstLower : Option Nat := none
  let mut lastLower := 0
  for h : i in 0...(n - 1) do
    if lower words[i] then
      if firstLower.isNone then firstLower := some i
      lastLower := i
  match firstLower with
  | some i =>
    return {
      family := join (words.extract (lastLower + 1))
      given := join (words.extract 0 i)
      nonDroppingParticle := join (words.extract i (lastLower + 1))
    }
  | none =>
    let given := join (words.extract 0 (n - 1))
    match words.back? with
    | none => return {}
    | some family =>
      match apostropheParticle? family with
      | some (particle, rest) =>
        return { family := some rest, given, nonDroppingParticle := some particle }
      | none => return { family := some family.copy, given }
where
  /-- Splits a particle that ends in an apostrophe off a word that starts in lower case. -/
  apostropheParticle? (word : String.Slice) : Option (String × String) := Id.run do
    let word := word.copy
    unless word.front?.any Unicode.isUnicodeLower do
      return none
    let mut p := word.startPos
    while h : p ≠ word.endPos do
      let c := p.get h
      let next := p.next h
      if c == '\'' || c == '’' then
        if next == word.endPos then return none
        return some (word.extract word.startPos next, word.extract next word.endPos)
      p := next
    return none

/-- A name whose parts come from its display form, split with {name}`Name.Parts.parse`. -/
def Name.parse (display : String) : Name :=
  { display, parts := some (Name.Parts.parse display) }

instance : Coe String Name where
  coe := Name.parse

/-- The name as a CSL-JSON name object. A name without parts is a CSL literal name. -/
def Name.toCsl (n : Name) : Json :=
  match n.parts with
  | none => Json.mkObj [("literal", n.display)]
  | some p => Json.mkObj <|
    (p.family.map (("family", Json.str ·))).toList ++
    (p.given.map (("given", Json.str ·))).toList ++
    (p.droppingParticle.map (("dropping-particle", Json.str ·))).toList ++
    (p.nonDroppingParticle.map (("non-dropping-particle", Json.str ·))).toList ++
    (p.suffix.map (("suffix", Json.str ·.text))).toList ++
    (match p.suffix with | some (.afterComma _) => [("comma-suffix", Json.bool true)] | _ => []) ++
    (if p.order == .familyFirst then [("static-ordering", Json.bool true)] else [])

end Verso.Stem.Author

namespace Verso.Stem

/-- An institution that an author is affiliated with. -/
structure Affiliation where
  /-- The institution's name. -/
  institution : String
  /-- The department within the institution. -/
  department : Option String := none
  /-- The street address or other location details, as free text. -/
  address : Option String := none
  /-- The city where the institution is. -/
  city : Option String := none
  /-- The country where the institution is. -/
  country : Option String := none
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

instance : Coe String Affiliation where
  coe institution := { institution }

/--
The affiliation's details in the order of a postal address: the department, institution, address,
city and country, leaving out the ones that are missing.
-/
def Affiliation.addressParts (aff : Affiliation) : List String :=
  aff.department.toList ++ [aff.institution] ++ aff.address.toList ++ aff.city.toList ++
    aff.country.toList

/-- Whether an author is a person or an organization, with the identifier that applies to each. -/
inductive Author.Kind where
  /-- A person, optionally with their ORCID iD. -/
  | person (orcid : Option String := none)
  /-- An organization or collective, optionally with its ROR ID. -/
  | organization (ror : Option String := none)
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/-- A note about an author that templates show with the author's name. -/
inductive Author.Note where
  /-- The author is the corresponding author. -/
  | corresponding
  /-- The author contributed equally with the other authors who have this note. -/
  | equalContribution
  /-- A note with any other text. -/
  | other (text : String)
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

/-- The note's text, as templates show it. -/
def Author.Note.text : Author.Note → String
  | .corresponding => "Corresponding author."
  | .equalContribution => "Equal contribution."
  | .other text => text

/-- An author of a document. -/
structure Author where
  /-- The author's name. -/
  name : Author.Name
  /-- Whether the author is a person or an organization. -/
  kind : Author.Kind := .person
  /-- The author's email address. -/
  email : Option String := none
  /-- The author's web page. -/
  url : Option String := none
  /-- The author's affiliations. -/
  affiliation : List Affiliation := []
  /-- Notes about the author. -/
  notes : List Author.Note := []
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson

instance : Coe String Author where
  coe name := { name := Author.Name.parse name }

instance : Coe Author.Name Author where
  coe name := { name }

/--
An organization or collective as an author, such as {lit}`The Lean Developers`.

Its name has no parts, so it's never split or abbreviated.
-/
def Author.organization (name : String) (ror : Option String := none) : Author :=
  { name := { display := name }, kind := .organization ror }

/-- The author's name as it is shown. -/
def Author.displayName (a : Author) : String := a.name.display

/-- The author's ORCID iD, if the author is a person who has one. -/
def Author.orcid : Author → Option String
  | { kind := .person orcid, .. } => orcid
  | _ => none

/-- The organization's ROR ID, if the author is an organization that has one. -/
def Author.ror : Author → Option String
  | { kind := .organization ror, .. } => ror
  | _ => none

/-- Whether the author is a person. -/
def Author.isPerson (a : Author) : Bool := a.kind matches .person _

/-- The distinct affiliations of some authors, in the order in which they first appear. -/
def distinctAffiliations (authors : List Author) : Array Affiliation :=
  authors.foldl (init := #[]) fun acc a =>
    a.affiliation.foldl (init := acc) fun acc aff => if acc.contains aff then acc else acc.push aff
