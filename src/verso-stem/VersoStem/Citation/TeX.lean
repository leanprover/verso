/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Output.TeX
public import VersoStem.BibTeX.Database
public import VersoStem.Citation.Locator
public import VersoStem.BibTeX.Export

set_option doc.verso true

/-!
TeX for citations, with biblatex and biber.

The document cites with biblatex's commands, and the cited references are written to a BibTeX
file that biber reads.
-/

namespace Verso.Stem.Citation.TeX

open Verso.Output (TeX)

public section

/-- The name of the generated BibTeX file. -/
def bibFileName : String := "verso-works-cited.bib"

/-- The line that loads biblatex. -/
def usePackage : String :=
  "\\usepackage[backend=biber,style=authoryear,backref=true]{biblatex}"

/-- The line that tells biblatex to read the generated BibTeX file. -/
def addBibResource : String :=
  "\\addbibresource{" ++ bibFileName ++ "}"

/--
The command that prints the list of works cited.

The list has no heading of its own, because the author places it under a header of the document.
-/
def printBibliography : TeX := .raw "\\printbibliography[heading=none]\n"

/--
The key of a label in the generated BibTeX file.

Letters, digits and a few punctuation characters are kept. Each other character becomes its code
point, so different labels have different keys.
-/
def texKey (label : String) : String :=
  label.foldl (init := "") fun out c =>
    if c.isAlphanum || c == '-' || c == '.' || c == ':' || c == '/' || c == '+' then out.push c
    else out ++ s!"_{c.toNat}_"

/--
A citation command for some labels.

The locator and the note become the optional argument that follows the citation, as in
{lit}`\citep[Section 2, note]{key}`.
-/
def citeWith (command : String) (labels : Array String) (locator : Locator := {})
    (note? : Option TeX := none) : TeX :=
  let postnote : Array TeX :=
    (match locator.text? with | some text => #[TeX.text text] | none => #[]) ++
    (match note? with | some note => #[note] | none => #[])
  let postnote : TeX :=
    match postnote with
    | #[] => .empty
    | #[one] => .raw "[{" ++ one ++ .raw "}]"
    | parts => .raw "[{" ++ parts[0]! ++ .raw ", " ++ parts[1]! ++ .raw "}]"
  .raw s!"\\{command}" ++ postnote ++ .raw ("{" ++ ",".intercalate (labels.map texKey).toList ++ "}")

/--
A biblatex citation command for some labels.

The command is {lit}`\textcite`, {lit}`\parencite` or {lit}`\fullcite`, according to the style.
-/
def citeCommand (style : Style) (labels : Array String) (locator : Locator := {})
    (note? : Option TeX := none) : TeX :=
  let name := match style with
    | .textual => "textcite"
    | .parenthetical => "parencite"
    | .here => "fullcite"
  citeWith name labels locator note?

/-- The numbers of the months, by English name and by three-letter abbreviation. -/
private def monthNumbers : List (String × Nat) :=
  let names := ["january", "february", "march", "april", "may", "june", "july", "august",
    "september", "october", "november", "december"]
  (names.zipIdx.map fun (name, i) => (name, i + 1)) ++
    (names.zipIdx.map fun (name, i) => ((name.take 3).toString, i + 1))

/--
The text of an entry for the generated BibTeX file, from a raw BibTeX entry.

The entry is written under the key of its label, with its macros expanded and its inherited fields
in place, so its {lit}`crossref` field is left out. A month name becomes a number, which is the form
that biber reads.
-/
def bibEntryText (label : String) (entry : BibTeX.Entry) : String :=
  let fields := entry.fields.filterMap fun (name, value) =>
    if name == "crossref" || name == "xref" then none
    else if name == "month" then
      match monthNumbers.lookup (value.trimAscii.toString.toLower) with
      | some n => some (name, toString n)
      | none => some (name, value)
    else some (name, value)
  { entry with key := texKey label, fields }.toBibTeX

/-- The text of an entry for the generated BibTeX file, from a reference. -/
def referenceText (label : String) (reference : Reference) : String :=
  reference.toBibTeX (texKey label) { dialect := .biblatex }
