/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Reference.Basic
public import VersoStem.Unicode.Accents
import VersoStem.Unicode.Case
import VersoUtil.Strings

set_option doc.verso true

/-!
Writing {name}`Verso.Stem.Reference`s as entries of BibTeX databases.

Classic BibTeX styles and biblatex know different entry types and field names, so the output has a
dialect. Classic BibTeX also mishandles letters outside ASCII when it abbreviates and sorts names,
so the output can write accented letters with TeX's accent commands.
-/

namespace Verso.Stem.BibTeX
open Verso.Strings (intercalate)

open Verso.Stem.Reference
open Verso.Stem.Unicode (isUnicodeLower isUnicodeUpper)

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

/--
Writes a letter with TeX's accent commands and letter commands.

A letter with several accents becomes nested commands. Other characters are written as themselves.
-/
private partial def texLetter (c : Char) : String :=
  match Unicode.accentOf? c with
  | some (accent, base) =>
    let base := if base == 'i' && accent != "." then "\\i" else texLetter base
    if accent.all Char.isAlpha then s!"\{\\{accent}\{{base}}}" else s!"\{\\{accent}{base}}"
  | none =>
    match Unicode.letterCommand? c with
    | some cmd => s!"\{\\{cmd}}"
    | none => String.singleton c

/-- Escapes TeX's special characters in text. -/
private def escapeChar (ascii : Bool) (c : Char) : String :=
  match c with
  | '\\' => "\\textbackslash{}"
  -- BibTeX counts `\{` and `\}` as braces, so a literal brace is written with a command.
  | '{' => "{\\textbraceleft}"
  | '}' => "{\\textbraceright}"
  | '&' => "\\&"
  | '%' => "\\%"
  | '$' => "\\$"
  | '#' => "\\#"
  | '_' => "\\_"
  | '~' => "\\textasciitilde{}"
  | '^' => "\\textasciicircum{}"
  | '\u00A0' => "~"
  | c =>
    if !ascii || c.val < 0x80 then
      String.singleton c
    else
      match c with
      | '“' => "``"
      | '”' => "''"
      | '‘' => "`"
      | '’' => "'"
      | '–' => "--"
      | '—' => "---"
      | '…' => "\\ldots{}"
      | c => texLetter c

private def escape (ascii : Bool) (s : String) : String :=
  s.foldl (init := "") fun out c => out ++ escapeChar ascii c

/--
Escapes the characters of an address that TeX treats specially in {lit}`\url` and {lit}`\href`.
-/
private def escapeUrl (url : String) : String := url.replace "%" "\\%" |>.replace "#" "\\#"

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
  | .link #[.code u] url =>
    if u == url then
      s!"\\url\{{escapeUrl url}}"
    else
      s!"\\href\{{escapeUrl url}}\{\\texttt\{{escape ascii u}}}"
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
The first letter of a word that starts in upper case is therefore put in braces, as in {lit}`{V}an`.
In a word with no other lowercase letter, such as {lit}`D'`, an ASCII capital is written as
{lit}`{\uppercase{d}}`. BibTeX reads the case of a group that starts with a command from the
group's first letter.
-/
private def particleOf (ascii : Bool) (particle : String) : String :=
  intercalate " " <| (particle.split ' ').toArray.map fun word =>
    match word.front? with
    | none => ""
    | some c =>
      let rest := (word.drop 1).copy
      if ! isUnicodeUpper c then
        escape ascii word.copy
      else if c.val < 0x80 && ! rest.any isUnicodeLower then
        s!"\{\\uppercase\{{c.toLower}}}{escape ascii rest}"
      else
        s!"\{{escapeChar ascii c}}{escape ascii rest}"

/--
Writes a family name so that BibTeX reads all of it as the family name.

BibTeX separates the tokens of a name with spaces, hyphens and the non-breaking space {lit}`~`. It
reads a token whose first letter is in lower case as part of the von part, except for the last
token, and it reads the word {lit}`and` in any letter case as the end of a name. Each such token is
put in braces, which hide its letters from those tests.
-/
private def familyOf (ascii : Bool) (family : String) : String := Id.run do
  let mut out := ""
  let mut token := ""
  for c in family.chars do
    if c == ' ' || c == '~' || c == '-' then
      out := out ++ protect token (last := false) ++ c.toString
      token := ""
    else
      token := token.push c
  return out ++ protect token (last := true)
where
  protect (token : String) (last : Bool) : String :=
    let firstLetterLower :=
      (token.chars.find? fun c => isUnicodeLower c || isUnicodeUpper c).any isUnicodeLower
    if token.toLower == "and" || (!last && firstLetterLower) then
      s!"\{{escape ascii token}}"
    else
      escape ascii token

/-- Checks whether text contains the word {lit}`and`, which separates names in BibTeX. -/
private def hasAnd (s : String) : Bool :=
  (s.split (fun c => c == ' ' || c == '~')).any fun word => word.toString.toLower == "and"

/--
Encloses text in braces when it contains the word {lit}`and`, so that BibTeX doesn't split there.
-/
private def protectAnd (ascii : Bool) (s : String) : String :=
  if hasAnd s then s!"\{{escape ascii s}}" else escape ascii s

/-- Writes a name in the form {lit}`von Last, Jr, First`. -/
private def nameOf (ascii : Bool) (n : Author.Name) : String :=
  match n.parts with
  | none => s!"\{{escape ascii n.display}}"
  | some p =>
    let family := familyOf ascii (p.family.getD "")
    -- BibTeX has one von part, which holds both particles, as in `de La Fontaine, Jean`.
    let particles := #[p.droppingParticle, p.nonDroppingParticle].filterMap id
    let von :=
      if particles.isEmpty then none else some (particleOf ascii (intercalate " " particles))
    let last :=
      match von with
      -- BibTeX reads a particle that is joined to the family name by an apostrophe as part of the
      -- family name, which keeps it from printing a space after the apostrophe.
      | some v => Author.Name.joinParticle v family
      | none => family
    -- A given name with the word `and` is grouped, so that BibTeX doesn't split the name there.
    let given := (p.given.map (protectAnd ascii)).getD ""
    match p.suffix with
    -- An empty given name is written as an empty group, so that the suffix isn't read as one.
    | some s => s!"{last}, {protectAnd ascii s.text}, {if given.isEmpty then "{}" else given}"
    | none =>
      if !given.isEmpty then
        s!"{last}, {given}"
      -- Without a given name, BibTeX would read the first words of a family name of several words
      -- as the given name, so the family name is grouped.
      else if von.isNone && last.any (fun c => c == ' ' || c == '~') then
        s!"\{{escape ascii (p.family.getD "")}}"
      else
        last

private def namesOf (ascii : Bool) (list : Reference.NameList) : String :=
  let names := list.names.map (nameOf ascii)
  intercalate " and " (if list.others then names.push "others" else names)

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
  | .mastersThesis =>
    if d == .biblatex then ("thesis", some "mathesis") else ("mastersthesis", none)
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

private def pubstateText (ascii : Bool) : PubState → String
  | .forthcoming => "forthcoming"
  | .inPress => "in press"
  | .submitted => "submitted"
  | .other t => escape ascii t

/-- The standard BibTeX macros of the months, from January. -/
private def monthMacros : Array String :=
  #["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]

public section

/--
Writes a reference as a BibTeX entry with a key.

Each value is written in braces, except that classic BibTeX gets the month as one of the standard
macros {lit}`jan` to {lit}`dec`. A field that couldn't be imported completely is written as the part
of it that was understood.
-/
def _root_.Verso.Stem.Reference.toBibTeX
    (key : String) (r : Reference) (options : ExportOptions := {})
    : String := Id.run do
  let ascii := options.ascii
  let d := options.dialect
  let (type, impliedType) := typeName d r.type
  let mut fields : Array (String × String) := #[]
  -- The fields whose values are written without braces.
  let mut bare : Std.HashSet String := {}
  for (name, list) in r.nameFields do
    unless list.isEmpty do
      fields := fields.push (name, namesOf ascii list)
  for (name, t) in r.textFields do
    let name := if name == "journaltitle" && d == .bibtex then "journal" else name
    fields := fields.push (name, texOf ascii t)
  if let some t := impliedType then
    if RefText.isEmpty r.type' then fields := fields.push ("type", t)
  for (name, ts) in r.listFields do
    let name :=
      if d == .bibtex && name == "location" then
        "address"
      else if d == .bibtex && name == "institution"
          && #[.phdThesis, .mastersThesis, .thesis].contains r.type then
        "school"
      else
        name
    let items :=
      ts.map fun t =>
        let tex := texOf ascii t
        if (RefText.plain t).toLower.contains " and " then s!"\{{tex}}" else tex
    fields := fields.push (name, intercalate " and " items)
  for (name, v) in r.literalFields do
    -- Styles write addresses and DOIs verbatim, as in `\url`.
    if name == "url" || name == "doi" then
      fields := fields.push (name, escapeUrl v)
    else
      fields := fields.push (name, escape ascii v)
  unless r.pages.isEmpty do
    fields :=
      fields.push (
        "pages",
        intercalate ", "
          (r.pages.map fun p =>
            match p.stop with
            | some stop => s!"{escape ascii p.start}--{escape ascii stop}"
            | none => escape ascii p.start)
      )
  match r.date, d with
  | some date, .biblatex => fields := fields.push ("date", date.iso)
  | some date, .bibtex =>
    let year :=
      match date.stop with
      | some stop => s!"{date.start.year}--{stop.year}"
      | none => toString date.start.year
    fields := fields.push ("year", year)
    -- Classic styles print a month as written, and they define macros such as `mar` for the
    -- names of months.
    if let some m := date.start.month then
      if let some name := monthMacros[m - 1]? then
        fields := fields.push ("month", name)
        bare := bare.insert "month"
    if let some day := date.start.day then fields := fields.push ("day", toString day)
  | none, _ => pure ()
  if let some p := r.pubstate then
    if d == .biblatex then
      fields := fields.push ("pubstate", pubstateText ascii p)
    else if r.date.isNone then
      fields := fields.push ("year", pubstateText ascii p)
  if d == .biblatex then
    for (name, date?)
        in [("urldate", r.urldate), ("eventdate", r.eventdate), ("origdate", r.origdate)] do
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
    let value := if bare.contains name then value else s!"\{{value}}"
    out :=
      out ++ s!",\
        \n  {name} = {value}"
  return out ++ s!"\n{closeDelim}\n"

end
