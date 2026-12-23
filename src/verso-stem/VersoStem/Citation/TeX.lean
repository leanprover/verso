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
import VersoUtil.Strings

set_option doc.verso true

/-!
TeX for citations, with biblatex and biber.

The document cites with biblatex's commands, and the cited references are written to a BibTeX
file that biber reads.
-/

namespace Verso.Stem.Citation.TeX
open Verso.Strings (intercalate)

open Verso.Output (TeX)

public section

/-- The name of the generated BibTeX file. -/
def bibFileName : String := "verso-works-cited.bib"

/-- The line that loads biblatex. -/
def usePackage : String := "\\usepackage[backend=biber,style=authoryear,backref=true]{biblatex}"

/-- The line that tells biblatex to read the generated BibTeX file. -/
def addBibResource : String := "\\addbibresource{" ++ bibFileName ++ "}"

/--
The command that prints the list of works cited.

The list doesn't have a heading of its own, because the author places it under a header of the
document.
-/
def printBibliography : TeX := .raw "\\printbibliography[heading=none]\n"

/--
Writes a label with the characters that BibTeX keys can hold.

Letters, digits and a few punctuation characters are kept. Each other character becomes its code
point, so different labels are written differently.
-/
def keyText (label : Lean.Name) : String :=
  label.toString.foldl (init := "") fun out c =>
    if c.isAlphanum || c == '-' || c == '.' || c == ':' || c == '/' || c == '+' then
      out.push c
    else
      out ++ s!"_{c.toNat}_"

/--
The key of a label in the generated BibTeX file, given the cited labels whose keys are equal to its
key up to letter case.

BibTeX doesn't distinguish keys that differ only in letter case. A label that comes after another
such label in the order of names gets a suffix, as in {lit}`Foo_2`, so the keys of different labels
are different for BibTeX.
-/
def texKey (sameKeys : Array Lean.Name) (label : Lean.Name) : String :=
  let earlier := sameKeys.filter fun l => l.cmp label == .lt
  if earlier.isEmpty then keyText label else s!"{keyText label}_{earlier.size + 1}"

/--
A citation command for some keys.

The locator and the note become the optional argument that follows the citation, as in
{lit}`\citep[Section 2, note]{key}`.
-/
def citeWith
    (command : String) (keys : Array String) (locator : Locator := {}) (note? : Option TeX := none)
    : TeX :=
  let postnote : TeX :=
    match locator.text?, note? with
    | none, none => .empty
    | some text, none => .raw "[{" ++ TeX.text text ++ .raw "}]"
    | none, some note => .raw "[{" ++ note ++ .raw "}]"
    | some text, some note => .raw "[{" ++ TeX.text text ++ .raw ", " ++ note ++ .raw "}]"
  .raw s!"\\{command}" ++ postnote ++ .raw ("{" ++ intercalate "," keys ++ "}")

/--
A biblatex citation command for some keys.

The command is {lit}`\textcite`, {lit}`\parencite` or {lit}`\fullcite`, according to the style.
-/
def citeCommand
    (style : Style) (keys : Array String) (locator : Locator := {}) (note? : Option TeX := none)
    : TeX :=
  let name :=
    match style with
    | .textual => "textcite"
    | .parenthetical => "parencite"
    | .here => "fullcite"
  citeWith name keys locator note?
