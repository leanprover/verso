/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoStem.Reference.Basic
public import VersoStem.Unicode.Accents
import VersoStem.Unicode.Case

set_option doc.verso true

/-!
Writing {name}`Verso.Stem.Reference`s as entries of BibTeX databases.

Classic BibTeX styles and biblatex know different entry types and field names, so the output has a
dialect. Classic BibTeX also mishandles letters outside ASCII when it abbreviates and sorts names,
so the output can write accented letters with TeX's accent commands.
-/

namespace Verso.Stem.BibTeX

open Verso.Stem.Reference
open Verso.Stem.Unicode (isUnicodeUpper)

public section

/-- The program that reads the database, which determines the entry types and field names. -/
inductive Dialect where
  /-- BibTeX with a classic style, such as {lit}`plainnat` or {lit}`ACM-Reference-Format`. -/
  | bibtex
  /-- Biber, for biblatex. -/
  | biblatex
deriving BEq, Repr, Inhabited

/-- How references are written as BibTeX entries. -/
structure ExportOptions where
  dialect : Dialect := .biblatex
  /-- Whether letters outside ASCII are written with TeX's commands where TeX has one. -/
  ascii : Bool := false
deriving Repr, Inhabited

end

/-- Escapes TeX's special characters in text. -/
private def escapeChar (ascii : Bool) (c : Char) : String :=
  match c with
  | '\\' => "\\textbackslash{}"
  | '{' => "\\{"
  | '}' => "\\}"
  | '&' => "\\&"
  | '%' => "\\%"
  | '$' => "\\$"
  | '#' => "\\#"
  | '_' => "\\_"
  | '~' => "\\textasciitilde{}"
  | '^' => "\\textasciicircum{}"
  | '\u00A0' => "~"
  | c =>
    if !ascii || c.val < 0x80 then String.singleton c
    else match c with
      | '“' => "``"
      | '”' => "''"
      | '‘' => "`"
      | '’' => "'"
      | '–' => "--"
      | '—' => "---"
      | '…' => "\\ldots{}"
      | c =>
        match Unicode.decompose? c with
        | some (accent, base) =>
          let base := if base == 'i' && accent != "." then "\\i" else String.singleton base
          if accent.all Char.isAlpha then s!"\{\\{accent}\{{base}}}" else s!"\{\\{accent}{base}}"
        | none =>
          match Unicode.letterCommand? c with
          | some cmd => s!"\{\\{cmd}}"
          | none => String.singleton c

private def escape (ascii : Bool) (s : String) : String :=
  s.foldl (init := "") fun out c => out ++ escapeChar ascii c

/-- Escapes the characters of an address that TeX treats specially in {lit}`\url` and {lit}`\href`. -/
private def escapeUrl (url : String) : String :=
  url.replace "%" "\\%" |>.replace "#" "\\#"

/-- Writes rich text as TeX. -/
private partial def texOf (ascii : Bool) (t : RefText.Text) : String :=
  let seq (xs : Array RefText.Text) := xs.foldl (init := "") fun out x => out ++ texOf ascii x
  match t with
  | .text s => escape ascii s
  | .emph xs => s!"\\emph\{{seq xs}}"
  | .bold xs => s!"\\textbf\{{seq xs}}"
  | .code s => s!"\\texttt\{{escape ascii s}}"
  | .math .inline s => s!"${s}$"
  | .math .display s => s!"\\[{s}\\]"
  | .link #[.code u] url => if u == url then s!"\\url\{{escapeUrl url}}" else s!"\\href\{{escapeUrl url}}\{\\texttt\{{escape ascii u}}}"
  | .link xs url => s!"\\href\{{escapeUrl url}}\{{seq xs}}"
  | .concat xs => seq xs
  | .other .nocase xs => s!"\{{seq xs}}"
  | .other .superscript xs => s!"\\textsuperscript\{{seq xs}}"
  | .other .subscript xs => s!"\\textsubscript\{{seq xs}}"
  | .other .smallCaps xs => s!"\\textsc\{{seq xs}}"
  | .footnote .. | .image .. | .linebreak .. => ""

/--
Writes a particle so that BibTeX reads it as the von part.

BibTeX reads a word as part of the von part when its first letter outside braces is in lower case.
The first letter of each word that starts in upper case is therefore put in braces, as in
{lit}`{V}an`.
-/
private def particleOf (ascii : Bool) (particle : String) : String :=
  " ".intercalate <| particle.splitOn " "
    |>.map fun word =>
      match word.toList with
      | c :: rest =>
        if isUnicodeUpper c then
          s!"\{{escapeChar ascii c}}{escape ascii (String.ofList rest)}"
        else
          escape ascii word
      | [] => ""

/-- Writes a name in the form {lit}`von Last, Jr, First`. -/
private def nameOf (ascii : Bool) (n : Author.Name) : String :=
  match n.parts with
  | none => s!"\{{escape ascii n.display}}"
  | some p =>
    let family := escape ascii (p.family.getD "")
    -- A family name with spaces is grouped so that BibTeX doesn't read part of it as the von part.
    -- BibTeX always reads a single word as the family name.
    let family := if family.any (· == ' ') then s!"\{{family}}" else family
    let von := (p.nonDroppingParticle <|> p.droppingParticle).map (particleOf ascii)
    let last :=
      match von with
      | some v => s!"{v} {family}"
      | none => family
    let given := (p.given.map (escape ascii)).getD ""
    match p.suffix with
    | some s => s!"{last}, {escape ascii s.text}, {given}"
    | none => if given.isEmpty then last else s!"{last}, {given}"

private def namesOf (ascii : Bool) (list : Reference.NameList) : String :=
  let names := list.names.map (nameOf ascii) |>.toList
  " and ".intercalate (if list.others then names ++ ["others"] else names)

/-- The entry type in a dialect, and the value of the {lit}`type` field that the type implies. -/
private def typeName (d : Dialect) : EntryType → String × Option String
  | .article => ("article", none)
  | .book => ("book", none)
  | .inbook => ("inbook", none)
  | .collection => (if d == .biblatex then "collection" else "book", none)
  | .incollection => ("incollection", none)
  | .proceedings => ("proceedings", none)
  | .inproceedings => ("inproceedings", none)
  | .phdThesis => if d == .biblatex then ("thesis", some "phdthesis") else ("phdthesis", none)
  | .mastersThesis => if d == .biblatex then ("thesis", some "mathesis") else ("mastersthesis", none)
  | .thesis => if d == .biblatex then ("thesis", none) else ("phdthesis", none)
  | .techReport => if d == .biblatex then ("report", some "techreport") else ("techreport", none)
  | .report => if d == .biblatex then ("report", none) else ("techreport", none)
  | .manual => ("manual", none)
  | .online => (if d == .biblatex then "online" else "misc", none)
  | .software => (if d == .biblatex then "software" else "misc", none)
  | .dataset => (if d == .biblatex then "dataset" else "misc", none)
  | .patent => (if d == .biblatex then "patent" else "misc", none)
  | .unpublished => ("unpublished", none)
  | .booklet => ("booklet", none)
  | .misc => ("misc", none)
  | .other name => (name, none)

private def pubstateText : PubState → String
  | .forthcoming => "forthcoming"
  | .inPress => "in press"
  | .submitted => "submitted"
  | .other t => t

public section

/--
Writes a reference as a BibTeX entry with a key.

Each value is written in braces, so the result doesn't depend on macros. A field that couldn't be
imported is written as its source.
-/
def _root_.Verso.Stem.Reference.toBibTeX (key : String) (r : Reference) (options : ExportOptions := {}) : String :=
  Id.run do
  let ascii := options.ascii
  let d := options.dialect
  let (type, impliedType) := typeName d r.type
  let mut fields : Array (String × String) := #[]
  for (name, list) in r.nameFields do
    unless list.isEmpty do fields := fields.push (name, namesOf ascii list)
  for (name, t) in r.textFields do
    let name := if name == "journaltitle" && d == .bibtex then "journal" else name
    fields := fields.push (name, texOf ascii t)
  if let some t := impliedType then
    if RefText.isEmpty r.type' then fields := fields.push ("type", t)
  for (name, ts) in r.listFields do
    let name :=
      if d == .bibtex && name == "location" then "address"
      else if d == .bibtex && name == "institution" &&
          [.phdThesis, .mastersThesis, .thesis].contains r.type then "school"
      else name
    let items := ts.map fun t =>
      let tex := texOf ascii t
      if (RefText.plain t).toLower.splitOn " and " |>.length |> (· > 1) then s!"\{{tex}}" else tex
    fields := fields.push (name, " and ".intercalate items.toList)
  for (name, v) in r.literalFields do
    -- Styles write addresses and DOIs verbatim, as in `\url`.
    if name == "url" || name == "doi" then
      fields := fields.push (name, escapeUrl v)
    else fields := fields.push (name, escape ascii v)
  unless r.pages.isEmpty do
    fields := fields.push ("pages", ", ".intercalate (r.pages.map fun p =>
      match p.stop with
      | some stop => s!"{escape ascii p.start}--{escape ascii stop}"
      | none => escape ascii p.start).toList)
  match r.date, d with
  | some date, .biblatex => fields := fields.push ("date", date.iso)
  | some date, .bibtex =>
    let year := match date.stop with
      | some stop => s!"{date.start.year}--{stop.year}"
      | none => toString date.start.year
    fields := fields.push ("year", year)
    if let some m := date.start.month then fields := fields.push ("month", toString m)
    if let some day := date.start.day then fields := fields.push ("day", toString day)
  | none, _ => pure ()
  if let some p := r.pubstate then
    if d == .biblatex then fields := fields.push ("pubstate", pubstateText p)
    else if r.date.isNone then fields := fields.push ("year", pubstateText p)
  if d == .biblatex then
    for (name, date?) in [("urldate", r.urldate), ("eventdate", r.eventdate), ("origdate", r.origdate)] do
      if let some date := date? then fields := fields.push (name, date.iso)
  if let some e := r.eprint then
    fields := fields.push ("eprint", e.id)
    if let some a := e.archive then
      fields := fields.push (if d == .biblatex then "eprinttype" else "archiveprefix", a)
    if let some c := e.primaryClass then
      fields := fields.push (if d == .biblatex then "eprintclass" else "primaryclass", c)
  for (name, t) in r.fields do
    fields := fields.push (name, texOf ascii t)
  let (openDelim, closeDelim) := if key.contains '}' then ("(", ")") else ("{", "}")
  let mut out := s!"@{type}{openDelim}{key}"
  for (name, value) in fields do
    out := out ++ s!",\n  {name} = \{{value}}"
  return out ++ s!"\n{closeDelim}\n"

end
