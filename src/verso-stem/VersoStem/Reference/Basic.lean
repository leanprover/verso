/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.ToExpr
public import Lean.Data.Json
public import VersoStem.Author
public import VersoStem.Reference.RefText
public import VersoStem.BibTeX.Name
public import VersoStem.Unicode.Fold

set_option doc.verso true

/-!
References: the works that documents cite.

The data model follows biblatex, so a reference can be written to and read from BibTeX databases
without loss. A reference doesn't depend on TeX: its text is
{name}`Verso.Stem.RefText.Text` and its names are {name}`Verso.Stem.Author.Name`s.
-/

namespace Verso.Stem

open Lean (ToJson FromJson ToExpr)

public section

deriving instance ToExpr for Author.Name.Suffix
deriving instance ToExpr for Author.Name.Order
deriving instance ToExpr for Author.Name.Parts
deriving instance ToExpr for Author.Name

namespace Reference

/-- The kind of a work. -/
inductive EntryType where
  | article
  | book
  | inbook
  | collection
  | incollection
  | proceedings
  | inproceedings
  /-- A doctoral thesis. -/
  | phdThesis
  /-- A master's thesis. -/
  | mastersThesis
  /-- A thesis of another kind, which the {lit}`type` field names. -/
  | thesis
  /-- A technical report. -/
  | techReport
  /-- A report of another kind, which the {lit}`type` field names. -/
  | report
  | manual
  | online
  | software
  | dataset
  | patent
  | unpublished
  | booklet
  | misc
  /-- A kind of work that has no constructor, by its biblatex name. -/
  | other (name : String)
deriving BEq, DecidableEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- The names in a field, such as the authors of a work. -/
structure NameList where
  /-- The names, in order. -/
  names : Array Author.Name := #[]
  /-- Whether the list ends with {lit}`and others`. -/
  others : Bool := false
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- Checks whether a list has no names. -/
def NameList.isEmpty (list : NameList) : Bool := list.names.isEmpty && !list.others

/--
Checks whether text is one brace group, which means that its last character closes its first brace.

Text such as {lit}`{\v{d}}urovi{\v{c}}` starts and ends with braces of different groups.
-/
private def isOneGroup (s : String) : Bool := Id.run do
  unless s.startsWith "{" && s.endsWith "}" do
    return false
  let mut depth := 0
  let mut i := 0
  let n := s.length
  for c in s do
    i := i + 1
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth == 0 then return i == n
  return false

/--
Splits TeX source at the last space or {lit}`~` outside of braces into the text in front of it and
the last word.
-/
private def splitLastWord (s : String) : String × String := Id.run do
  let mut depth := 0
  let mut split : Option (s.Pos × s.Pos) := none
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
    else if depth == 0 && (c == ' ' || c == '~') then
      split := some (p, next)
    p := next
  match split with
  | some (stop, start) => (s.extract s.startPos stop, s.extract start s.endPos)
  | none => ("", s)

/--
Converts a name that BibTeX's rules split into parts.

Each part is converted to plain text with {name}`convert`. A name that is a single brace group, such
as {lit}`{Barnes and Noble, Inc.}`, is the name of an organization and isn't split. A family name
that starts with a particle that ends in an apostrophe, such as {lit}`d’Alembert`, is split into
the particle and the family name. A particle that is joined to the family name by a hyphen, as in
{lit}`al-Hassan`, is part of the family name.
-/
def nameOfBibTeX [Monad m] (convert : String → m String) (name : BibTeX.Name) : m Author.Name := do
  let isGroup :=
    name.first.isEmpty && name.von.isEmpty && name.jr.isEmpty && isOneGroup name.last
      && (BibTeX.Name.tokens name.last).size == 1
  if isGroup then
    return { display := ← convert name.last, parts := none }
  let (vonSource, lastSource) :=
    match name.von.isEmpty, BibTeX.Name.splitApostropheParticle? name.last with
    | true, some (particle, family) => (particle, family)
    | false, _ =>
      if name.vonHyphen then
        let (particle, joined) := splitLastWord name.von
        (particle, joined ++ "-" ++ name.last)
      else
        (name.von, name.last)
    | true, none => (name.von, name.last)
  let given ← convert name.first
  let von ← convert vonSource
  let family ← convert lastSource
  let jr ← convert name.jr
  let nonempty (s : String) : Option String := if s.isEmpty then none else some s
  let lastName := if von.isEmpty then family else Author.Name.joinParticle von family
  let display :=
    if given.isEmpty then
      lastName
    else if lastName.isEmpty then
      given
    else
      given ++ " " ++ lastName
  let display := if jr.isEmpty then display else s!"{display}, {jr}"
  return {
    display
    parts :=
      some {
        family := nonempty family
        given := nonempty given
        nonDroppingParticle := nonempty von
        suffix := (nonempty jr).map .afterComma
      }
  }

/-- Removes the braces from text, which is how names written in Lean are read. -/
def stripBraces (s : String) : String :=
  s.foldl (fun out c => if c == '{' || c == '}' then out else out.push c) ""

/--
Reads names with BibTeX's rules.

Names are separated by {lit}`and`, and each one has the form {lit}`First von Last`,
{lit}`von Last, First` or {lit}`von Last, Jr, First`. Braces group words and are removed.
-/
def NameList.ofString (value : String) : NameList :=
  let list := BibTeX.NameList.parse value
  {
    names := list.names.map fun n => Id.run (nameOfBibTeX (pure ∘ stripBraces) n)
    others := list.others
  }

instance : Coe String NameList := ⟨NameList.ofString⟩

/--
Combines the name lists of several fields, in order.

The result ends in “and others” when any of the lists does.
-/
def NameList.ofStrings (values : Array String) : NameList :=
  values.foldl (init := {}) fun out value =>
    let list := NameList.ofString value
    { names := out.names ++ list.names, others := out.others || list.others }

instance : Coe (Array String) NameList := ⟨NameList.ofStrings⟩

instance : Coe (List String) NameList := ⟨(NameList.ofStrings ·.toArray)⟩

instance : Coe (Array Author.Name) NameList := ⟨fun names => { names }⟩

/-- One part of a date: a year, and optionally its month and day. -/
structure DatePart where
  year : Int
  month : Option Nat := none
  day : Option Nat := none
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- A date or a range of dates. -/
structure Date where
  /-- The date, or the start of the range. -/
  start : DatePart
  /-- The end of the range. -/
  stop : Option DatePart := none
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

instance : OfNat Date n := ⟨{ start := { year := n } }⟩
instance : OfNat (Option Date) n := ⟨some { start := { year := n } }⟩

/-- The text of a date part in ISO 8601 form, such as {lit}`1984-05`. -/
def DatePart.iso (d : DatePart) : String :=
  let pad (n : Nat) := if n < 10 then s!"0{n}" else toString n
  -- ISO 8601 writes a year with at least four digits.
  let year :=
    let digits := toString d.year.natAbs
    let digits := "".pushn '0' (4 - digits.length) ++ digits
    if d.year < 0 then "-" ++ digits else digits
  match d.month, d.day with
  | some m, some day => s!"{year}-{pad m}-{pad day}"
  | some m, none => s!"{year}-{pad m}"
  | none, _ => year

/-- The text of a date in ISO 8601 form, with {lit}`/` between the ends of a range. -/
def Date.iso (d : Date) : String :=
  match d.stop with
  | some stop => s!"{d.start.iso}/{stop.iso}"
  | none => d.start.iso

/-- The number of days in a month of a year in the Gregorian calendar. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  match month with
  | 2 => if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Checks whether a day is a day of a month of a year. -/
def isDayOf (year : Int) (month day : Nat) : Bool :=
  1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysInMonth year month

/-- Reads a date part in ISO 8601 form. -/
private def datePartOfIso? (s : String.Slice) : Option DatePart := do
  let parts := (s.trimAscii.split '-').toArray
  let (neg, parts) := if parts[0]?.any (·.isEmpty) then (true, parts.extract 1) else (false, parts)
  let num (p : String.Slice) : Option Nat := if p.isEmpty then none else p.toNat?
  let year (y : String.Slice) : Option Int := (num y).map fun n => if neg then -(n : Int) else n
  match parts with
  | #[y] => pure { year := ← year y }
  | #[y, m] =>
    let m ← num m
    guard (1 ≤ m && m ≤ 12)
    pure { year := ← year y, month := m }
  | #[y, m, d] =>
    let y ← year y
    let m ← num m
    let d ← num d
    guard (isDayOf y m d)
    pure { year := y, month := m, day := d }
  | _ => none

/-- Reads a date part in ISO 8601 form. -/
def DatePart.ofIso? (s : String) : Option DatePart := datePartOfIso? s.toSlice

/-- Reads a date in ISO 8601 form, which is a range when two dates are separated by {lit}`/`. -/
def Date.ofIso? (s : String) : Option Date :=
  match (s.trimAscii.split '/').toArray with
  | #[d] => datePartOfIso? d |>.map ({ start := · })
  | #[a, b] => do pure { start := ← datePartOfIso? a, stop := ← datePartOfIso? b }
  | _ => none

/-- A range of pages, or a single page. The ends are text, so pages such as {lit}`xii` work. -/
structure PageRange where
  start : String
  stop : Option String := none
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- The text of a page range, with an en dash between its ends. -/
def PageRange.text (r : PageRange) : String :=
  match r.stop with
  | some stop => s!"{r.start}–{stop}"
  | none => r.start

/--
Reads the pages of a work, such as {lit}`97–111, 115`.

Ranges are separated by commas, and the ends of a range by an en dash, by {lit}`--`, or by one
hyphen between digits.
-/
def PageRange.ofString (s : String) : Array PageRange :=
  (s.split ',').toArray.filterMap fun part =>
    let part := part.trimAscii.toString
    if part.isEmpty then
      none
    else
      let part := part.replace "--" "–" |>.replace "—" "–"
      match (part.split '–').toArray with
      | #[a, b] => some { start := a.trimAscii.copy, stop := some b.trimAscii.copy }
      | _ =>
        match (part.split '-').toArray with
        | #[a, b] =>
          if a.all Char.isDigit && b.all Char.isDigit && !a.isEmpty && !b.isEmpty then
            some { start := a.copy, stop := some b.copy }
          else
            some { start := part }
        | _ => some { start := part }

instance : Coe String (Array PageRange) := ⟨PageRange.ofString⟩

/-- An edition: a number, or text such as {lit}`Revised`. -/
inductive Edition where
  | number (n : Nat)
  | text (text : String)
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

instance : OfNat Edition n := ⟨.number n⟩
instance : OfNat (Option Edition) n := ⟨some (.number n)⟩

instance : Coe String Edition where
  coe s :=
    match s.toNat? with
    | some n => .number n
    | none => .text s

/-- The text of an edition. -/
def Edition.text' : Edition → String
  | .number n => toString n
  | .text t => t

/-- A preprint or other work in an archive such as arXiv. -/
structure Eprint where
  /-- The identifier in the archive. -/
  id : String
  /-- The archive, such as {lit}`arXiv`. -/
  archive : Option String := none
  /-- The archive's class for the work, such as {lit}`cs.PL`. -/
  primaryClass : Option String := none
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- How far a work is from publication. -/
inductive PubState where
  | forthcoming
  | inPress
  | submitted
  | other (text : String)
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/--
A field of an imported entry that couldn't be read.

The reference that has the error holds the part of the field that was understood.
-/
structure ImportError where
  /-- The Lean file of the command that imported the entry, such as {lit}`Refs.lean`. -/
  origin : String := ""
  /-- The file of the entry, as the command names it. -/
  file : String
  /-- The line of the field in its file. -/
  line : Nat
  /-- The column of the field in its file. -/
  column : Nat
  /-- The entry's key. -/
  key : String
  /-- The field's name in lower case, as it is written in the file. -/
  field : String
  /-- What is wrong with the field. -/
  message : String
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- The position of an import error, such as {lit}`refs.bib:12:3`. -/
def ImportError.place (e : ImportError) : String := s!"{e.file}:{e.line}:{e.column}"

/-- A description of an import error that gives its place, entry and field. -/
def ImportError.describe (e : ImportError) : String :=
  let origin := if e.origin.isEmpty then "" else s!" (imported at {e.origin})"
  s!"{e.place}: `{e.key}`, field `{e.field}`: {e.message}{origin}"

end Reference

open Reference in
/-- A work that documents can cite. -/
structure Reference where
  /-- The kind of work. -/
  type : EntryType := .misc
  author : NameList := {}
  editor : NameList := {}
  editora : NameList := {}
  editorb : NameList := {}
  editorc : NameList := {}
  translator : NameList := {}
  annotator : NameList := {}
  commentator : NameList := {}
  introduction : NameList := {}
  foreword : NameList := {}
  afterword : NameList := {}
  bookauthor : NameList := {}
  holder : NameList := {}
  shortauthor : NameList := {}
  shorteditor : NameList := {}
  sortname : NameList := {}
  namea : NameList := {}
  nameb : NameList := {}
  namec : NameList := {}
  /-- The role of the editors, such as {lit}`compiler`. -/
  editortype : Option String := none
  editoratype : Option String := none
  editorbtype : Option String := none
  editorctype : Option String := none
  nameatype : Option String := none
  namebtype : Option String := none
  namectype : Option String := none
  title : RefText.Text := .empty
  subtitle : RefText.Text := .empty
  titleaddon : RefText.Text := .empty
  booktitle : RefText.Text := .empty
  booksubtitle : RefText.Text := .empty
  maintitle : RefText.Text := .empty
  /-- The title of the journal, {lit}`journaltitle` in biblatex. -/
  journal : RefText.Text := .empty
  journalsubtitle : RefText.Text := .empty
  issuetitle : RefText.Text := .empty
  eventtitle : RefText.Text := .empty
  series : RefText.Text := .empty
  /-- The kind of thesis or report, such as {lit}`Habilitation`. -/
  «type'» : RefText.Text := .empty
  howpublished : RefText.Text := .empty
  note : RefText.Text := .empty
  addendum : RefText.Text := .empty
  version : RefText.Text := .empty
  venue : RefText.Text := .empty
  publisher : Array RefText.Text := #[]
  institution : Array RefText.Text := #[]
  organization : Array RefText.Text := #[]
  location : Array RefText.Text := #[]
  volume : Option String := none
  volumes : Option String := none
  number : Option String := none
  issue : Option String := none
  chapter : Option String := none
  part : Option String := none
  eid : Option String := none
  edition : Option Edition := none
  pages : Array PageRange := #[]
  pagetotal : Option String := none
  date : Option Date := none
  urldate : Option Date := none
  eventdate : Option Date := none
  origdate : Option Date := none
  pubstate : Option PubState := none
  doi : Option String := none
  url : Option String := none
  isbn : Option String := none
  issn : Option String := none
  eprint : Option Eprint := none
  /-- The language of the work, as a biblatex language name such as {lit}`german`. -/
  langid : Option String := none
  /-- The fields that the model doesn't name, with their names in lower case. -/
  fields : Array (String × RefText.Text) := #[]
  /-- The fields that couldn't be read when the reference was imported from a BibTeX database. -/
  importErrors : Array ImportError := #[]
deriving BEq, Hashable, Repr, Inhabited, ToJson, FromJson, ToExpr

instance : Coe String (Array RefText.Text) := ⟨fun s => #[RefText.text s]⟩
instance : Coe (List String) (Array RefText.Text) := ⟨fun s => s.toArray.map RefText.text⟩

namespace Reference

/-- The name lists of a reference, with their biblatex field names. -/
def nameFields (r : Reference) : Array (String × NameList) := #[
  ("author", r.author), ("editor", r.editor), ("editora", r.editora), ("editorb", r.editorb),
  ("editorc", r.editorc), ("translator", r.translator), ("annotator", r.annotator),
  ("commentator", r.commentator), ("introduction", r.introduction), ("foreword", r.foreword),
  ("afterword", r.afterword), ("bookauthor", r.bookauthor), ("holder", r.holder),
  ("shortauthor", r.shortauthor), ("shorteditor", r.shorteditor), ("sortname", r.sortname),
  ("namea", r.namea), ("nameb", r.nameb), ("namec", r.namec)
]

/-- The rich-text fields of a reference that aren't empty, with their biblatex field names. -/
def textFields (r : Reference) : Array (String × RefText.Text) :=
  #[
    ("title", r.title), ("subtitle", r.subtitle), ("titleaddon", r.titleaddon),
    ("booktitle", r.booktitle), ("booksubtitle", r.booksubtitle), ("maintitle", r.maintitle),
    ("journaltitle", r.journal), ("journalsubtitle", r.journalsubtitle),
    ("issuetitle", r.issuetitle), ("eventtitle", r.eventtitle), ("series", r.series),
    ("type", r.type'), ("howpublished", r.howpublished), ("note", r.note),
    ("addendum", r.addendum), ("version", r.version), ("venue", r.venue)
  ].filter (! RefText.isEmpty ·.2)

/-- The literal lists of a reference that aren't empty, with their biblatex field names. -/
def listFields (r : Reference) : Array (String × Array RefText.Text) :=
  #[
    ("publisher", r.publisher), ("institution", r.institution),
    ("organization", r.organization), ("location", r.location)
  ].filter (!·.2.isEmpty)

/-- The short literal fields of a reference that are present, with their biblatex field names. -/
def literalFields (r : Reference) : Array (String × String) :=
  #[
    ("editortype", r.editortype), ("editoratype", r.editoratype),
    ("editorbtype", r.editorbtype), ("editorctype", r.editorctype),
    ("nameatype", r.nameatype), ("namebtype", r.namebtype), ("namectype", r.namectype),
    ("volume", r.volume), ("volumes", r.volumes), ("number", r.number), ("issue", r.issue),
    ("chapter", r.chapter), ("part", r.part), ("eid", r.eid),
    ("edition", r.edition.map (·.text')), ("pagetotal", r.pagetotal), ("doi", r.doi),
    ("url", r.url), ("isbn", r.isbn), ("issn", r.issn), ("langid", r.langid)
  ].filterMap fun (n, v?) => v?.map (n, ·)

/-- Checks whether a reference has a date or a publication state. -/
def hasDate (r : Reference) : Bool := r.date.isSome || r.pubstate.isSome

/--
Describes each field that a reference lacks among those that biblatex requires for its type.

A work without authors may have editors instead where biblatex allows it, and a publication state
stands in for the date of a work that isn't published yet.
-/
def missingFields (r : Reference) : Array String := Id.run do
  let mut out := #[]
  let need (cond : Bool) (what : String) (out : Array String) := if cond then out else out.push what
  let authorOrEditor := !r.author.isEmpty || !r.editor.isEmpty
  let title := !r.title.isEmpty
  let date := r.hasDate
  match r.type with
  | .article =>
    out :=
      need (!r.author.isEmpty) "author" out
        |> need title "title"
        |> need (!r.journal.isEmpty) "journal"
        |> need date "date"
  | .book | .unpublished =>
    out := need (!r.author.isEmpty) "author" out |> need title "title" |> need date "date"
  | .inbook | .incollection | .inproceedings =>
    out :=
      need (!r.author.isEmpty) "author" out
        |> need title "title"
        |> need (!r.booktitle.isEmpty) "booktitle"
        |> need date "date"
  | .collection =>
    out := need (!r.editor.isEmpty) "editor" out |> need title "title" |> need date "date"
  | .proceedings =>
    out := need title "title" out |> need date "date"
  | .phdThesis | .mastersThesis | .techReport =>
    out :=
      need (!r.author.isEmpty) "author" out
        |> need title "title"
        |> need (!r.institution.isEmpty) "institution"
        |> need date "date"
  | .thesis | .report =>
    out :=
      need (!r.author.isEmpty) "author" out
        |> need title "title"
        |> need (!r.type'.isEmpty) "type"
        |> need (!r.institution.isEmpty) "institution"
        |> need date "date"
  | .online =>
    out :=
      need authorOrEditor "author or editor" out
        |> need title "title"
        |> need date "date"
        |> need (r.url.isSome || r.doi.isSome || r.eprint.isSome) "url, doi or eprint"
  | .manual | .misc | .software | .dataset | .booklet =>
    out := need authorOrEditor "author or editor" out |> need title "title" |> need date "date"
  | .patent =>
    out :=
      need (!r.author.isEmpty) "author" out
        |> need title "title"
        |> need r.number.isSome "number"
        |> need date "date"
  | .other _ => pure ()
  return out

/-- Describes each part of a reference's rich text that references can't contain. -/
def textProblems (r : Reference) : Array String :=
  let texts := r.textFields ++ (r.listFields.flatMap fun (n, ts) => ts.map (n, ·)) ++ r.fields
  texts.flatMap fun (n, t) => (RefText.problems t).map (s!"The field `{n}` contains {·}")

/-- The names that stand for a work's creators: its authors, or else its editors. -/
def creators (r : Reference) : NameList := if !r.author.isEmpty then r.author else r.editor

/-- The year of a work, if it has a date. -/
def year? (r : Reference) : Option Int := r.date.map (·.start.year)

/-- The family name of a name, with its particle, or the whole name of an organization. -/
def familyText (n : Author.Name) : String :=
  match n.parts with
  | some p =>
    let family := p.family.getD n.display
    match p.nonDroppingParticle with
    | some particle => Author.Name.joinParticle particle family
    | none => family
  | none => n.display

/-- The key that sorts a name: family name, particle, given names and suffix, folded for sorting. -/
def nameSortKey (n : Author.Name) : String :=
  let parts :=
    match n.parts with
    | some p => [
      p.family.getD "", p.nonDroppingParticle.getD "", p.droppingParticle.getD "",
      p.given.getD "", (p.suffix.map Author.Name.Suffix.text).getD ""
    ]
    | none => [n.display]
  Unicode.foldForSort (" ".intercalate (parts.filter (!·.isEmpty)))

end Reference
