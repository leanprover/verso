/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.BibTeX.Database
public import VersoStem.BibTeX.Name
public import VersoStem.BibTeX.Text
public import VersoStem.Reference.Basic
import VersoUtil.Strings

set_option doc.verso true

/-! Things that can be cited. -/

namespace Verso.Stem
open Verso.Strings (intercalate)

public section

namespace Citation

/--
A type of references that can be cited in author-year form.

{name}`Reference` is an instance. A genre with its own type of references provides another.
-/
class Source (ρ : Type) where
  /-- The short text for the authors in a citation, such as {lit}`Knuth` or {lit}`Knuth et al.`. -/
  authorText : ρ → String
  /-- The text for the year in a citation. -/
  year : ρ → String
  /--
  The key that orders references in a list of works cited.

  It covers the authors, the year and the title, in that order.
  -/
  sortKey : ρ → String

/--
The short text for a list of family names.

One or two names are written out, and more are abbreviated with {lit}`et al.`.
-/
def shortAuthorText (lastNames : Array String) (others : Bool := false) : String :=
  match lastNames[0]?, lastNames[1]? with
  | none, _ => "?"
  | some first, second? =>
    if others || lastNames.size > 2 then
      s!"{first} et al."
    else
      match second? with
      | some second => s!"{first} and {second}"
      | none => first

end Citation

namespace Reference

/--
The short text for a work's creators in a citation.

A work that lacks authors and editors is cited by its organization, institution or title.
-/
def authorText (r : Reference) : String :=
  let creators := r.creators
  if creators.names.isEmpty then
    let first (ts : Array RefText.Text) := ts[0]?.map RefText.plain
    first r.organization <|> first r.institution
      |>.getD (if RefText.isEmpty r.title then "?" else RefText.plain r.title)
  else
    Citation.shortAuthorText (creators.names.map familyText) creators.others

/-- The year of a work in a citation, or its publication state when it lacks a date. -/
def yearText (r : Reference) : String :=
  match r.year?, r.pubstate with
  | some y, _ => toString y
  | none, some .forthcoming => "forthcoming"
  | none, some .inPress => "in press"
  | none, some .submitted => "submitted"
  | none, some (.other t) => t
  | none, none => "n.d."

/-- The key that orders a work in a list of works cited. -/
def sortKey (r : Reference) : String :=
  let names := r.creators.names.map nameSortKey
  let names := if names.isEmpty then #[Unicode.foldForSort r.authorText] else names
  let title := Unicode.foldForSort (RefText.plain r.title)
  -- Years have a fixed width, so that they are compared as numbers, and works without a date come
  -- after those with one.
  let year :=
    match r.year? with
    | some y =>
      let digits := toString (y + 10000).toNat
      "0" ++ "".pushn '0' (5 - digits.length) ++ digits
    | none => "1" ++ r.yearText
  s!"{intercalate ", " names}  {year}  {title}"

instance : Citation.Source Reference where
  authorText := Reference.authorText
  year := Reference.yearText
  sortKey := Reference.sortKey

end Reference
