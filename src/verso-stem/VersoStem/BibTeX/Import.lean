/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoStem.BibTeX.Database
public import VersoStem.BibTeX.Macros
public import VersoStem.BibTeX.Name
public import VersoStem.BibTeX.Text
public import VersoStem.Reference.Basic

set_option doc.verso true

/-!
Reading the entries of BibTeX databases as {name}`Verso.Stem.Reference`s.

The TeX in field values becomes Unicode and rich text, BibTeX's entry types and field names become
biblatex's, and the year, month and date fields become one date. A field with TeX that isn't
understood is an import error, which the reference records along with the part of the field that is
understood. In fields that the model doesn't name, such TeX stays uninterpreted with a warning.
-/

namespace Verso.Stem.BibTeX

open Verso.Stem.Reference
open Lean (Position)

public section

/-- An entry of a database, read as a reference. -/
structure ImportedEntry where
  /-- The entry's key. -/
  key : String
  /-- The file and position of the entry, when they are known. -/
  source? : Option (String × Position)
  /-- The reference, with the fields that could be read. -/
  reference : Reference
  /-- The problems that prevent the entry from being read. -/
  errors : Array String := #[]
  /-- The problems that don't prevent the entry from being read. -/
  warnings : Array String := #[]

end

/-- What reading one entry needs to know. -/
private structure ImportContext where
  /-- The macros that the database's preamble defines. -/
  macros : Std.HashMap String Macro := {}
  /-- The entry's key. -/
  key : String := ""
  /-- The file and position of each field. -/
  fieldSource? : String → Option (String × Position) := fun _ => none

/-- The state of reading one entry. -/
private structure ImportState where
  reference : Reference := {}
  errors : Array String := #[]
  warnings : Array String := #[]

private abbrev ImportM := ReaderT ImportContext (StateM ImportState)

/-- Records that a field can't be read completely. -/
private def error (field message : String) : ImportM Unit := do
  let ctx ← read
  let (file, pos) := (ctx.fieldSource? field).getD ("", ⟨0, 0⟩)
  let e : ImportError := {
    file, line := pos.line, column := pos.column, key := ctx.key, field, message }
  modify fun s => { s with
    errors := s.errors.push s!"The field `{field}`: {message}"
    reference := { s.reference with importErrors := s.reference.importErrors.push e } }

private def warning (text : String) : ImportM Unit :=
  modify fun s => { s with warnings := s.warnings.push text }

private def setRef (f : Reference → Reference) : ImportM Unit :=
  modify fun s => { s with reference := f s.reference }

/--
Removes the TeX commands that aren't known from source. Their arguments, the braces and the escaped
characters remain.
-/
private def withoutUnknownCommands (value : String) : String := Id.run do
  let s := value.toList.toArray
  let mut out := ""
  let mut i := 0
  while h : i < s.size do
    let c := s[i]
    if c == '\\' && (s[i + 1]?.map Char.isAlpha).getD false then
      let mut j := i + 1
      let mut name := ""
      while (s[j]?.map Char.isAlpha).getD false do
        name := name.push s[j]!
        j := j + 1
      if isKnownCommand name then
        out := out ++ "\\" ++ name
      else
        while s[j]? == some ' ' do j := j + 1
      i := j
    else if c == '\\' then
      out := out.push c
      if let some d := s[i + 1]? then out := out.push d
      i := i + 2
    else
      out := out.push c
      i := i + 1
  return out

/--
The text of TeX source without its commands and braces, keeping the arguments of commands and the
characters that commands escape.
-/
private def withoutCommands (value : String) : String := Id.run do
  let s := value.toList.toArray
  let mut out := ""
  let mut i := 0
  while h : i < s.size do
    let c := s[i]
    if c == '\\' then
      if let some d := s[i + 1]? then
        if d.isAlpha then
          i := i + 1
          while (s[i]?.map Char.isAlpha).getD false do i := i + 1
          while s[i]? == some ' ' do i := i + 1
          continue
        else
          if "&%$#_{} ".contains d then out := out.push d
          i := i + 2
          continue
      i := i + 1
    else if c == '{' || c == '}' then
      i := i + 1
    else
      out := out.push c
      i := i + 1
  return out

/--
Reads a field value with a conversion. When the conversion fails, the result is the error and the
reading of the part that is understood: the value without the commands that aren't known, or else,
when that fails too, without any commands or braces.
-/
private def readUnderstood (value : String) (convert : String → Except String α) :
    ImportM (Except (String × Option α) α) := do
  let macros := (← read).macros
  let attempt : Except String α := do
    convert (← expandMacros macros isKnownCommand value)
  match attempt with
  | .ok v => return .ok v
  | .error e =>
    let expanded := (expandMacros macros isKnownCommand value).toOption.getD value
    let understood := match convert (withoutUnknownCommands expanded) with
      | .ok v => some v
      | .error _ => (convert (withoutCommands value)).toOption
    return .error (e, understood)

/--
Reads a field value with a conversion. When the conversion fails, the error is recorded and the
result is the reading of the part that is understood.
-/
private def readWith (field value : String) (convert : String → Except String α) :
    ImportM (Option α) := do
  match ← readUnderstood value convert with
  | .ok v => return some v
  | .error (e, understood?) =>
    error field e
    return understood?


/-- Reads a field value as rich text. -/
private def text (field value : String) : ImportM (Option RefText.Text) :=
  readWith field value toRefText

/-- Reads a field value as plain text. -/
private def plain (field value : String) : ImportM (Option String) :=
  readWith field value fun v => toPlainText v |>.map (·.trimAscii.toString)

/-- Reads a field value as a list of names. -/
private def names (field value : String) : ImportM Reference.NameList := do
  let convert (value : String) : Except String Reference.NameList := do
    let list := BibTeX.NameList.parse value
    let names ← list.names.mapM
      (nameOfBibTeX (fun s => toPlainText s |>.map (·.trimAscii.toString)))
    return { names, others := list.others }
  return (← readWith field value convert).getD {}

/--
Splits a value at each {lit}`and` that has whitespace on both sides and is outside of braces.
-/
private def splitAnd (value : String) : Array String := Id.run do
  let s := value.toList.toArray
  let mut out := #[]
  let mut current := ""
  let mut depth := 0
  let mut i := 0
  while h : i < s.size do
    let c := s[i]
    if c == '{' then depth := depth + 1
    else if c == '}' then depth := depth - 1
    let atAnd := depth == 0 && isWhitespace c && i + 4 < s.size &&
      (s[i + 1]! == 'a' || s[i + 1]! == 'A') && (s[i + 2]! == 'n' || s[i + 2]! == 'N') &&
      (s[i + 3]! == 'd' || s[i + 3]! == 'D') && isWhitespace s[i + 4]!
    if atAnd then
      out := out.push current
      current := ""
      i := i + 5
    else
      current := current.push c
      i := i + 1
  return out.push current |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- Reads a field value as a list of rich text separated by {lit}`and`. -/
private def list (field value : String) : ImportM (Array RefText.Text) := do
  return (← readWith field value fun v => (splitAnd v).mapM toRefText).getD #[]

/-- The months by their English names and three-letter abbreviations, in lower case. -/
private def monthNumbers : List (String × Nat) :=
  let names := ["january", "february", "march", "april", "may", "june", "july", "august",
    "september", "october", "november", "december"]
  (names.zipIdx.map fun (n, i) => (n, i + 1)) ++
    (names.zipIdx.map fun (n, i) => ((n.take 3).toString, i + 1))

/-- Reads a month: a number from 1 to 12, or an English month name. -/
private def monthOf? (s : String) : Option Nat :=
  let s := s.trimAscii.toString.toLower
  let s := if s.endsWith "." then (s.dropEnd 1).toString else s
  match s.toNat? with
  | some n => if 1 ≤ n && n ≤ 12 then some n else none
  | none => monthNumbers.lookup s

/-- Reads a year, a range of years, or a statement that a work isn't published yet. -/
private def readYear (y : String) : ImportM Unit := do
  let lower := y.toLower
  if lower == "to appear" || lower == "forthcoming" then
    setRef ({ · with pubstate := some .forthcoming })
  else if lower == "in press" then
    setRef ({ · with pubstate := some .inPress })
  else if lower == "submitted" then
    setRef ({ · with pubstate := some .submitted })
  else
    let part (p : String) : Option DatePart :=
      let p := p.trimAscii.toString
      if !p.isEmpty && p.all Char.isDigit then some { year := p.toNat! } else none
    match y.splitOn "–" with
    | [a] =>
      match part a with
      | some d => setRef ({ · with date := some { start := d } })
      | none => error "year" s!"`{y}` isn't a number"
    | [a, b] =>
      match part a, part b with
      | some a, some b => setRef ({ · with date := some { start := a, stop := some b } })
      | _, _ => error "year" s!"`{y}` isn't a number or a range of years"
    | _ => error "year" s!"`{y}` isn't a number"

/-- Reads a date in ISO 8601 form. -/
private def dateField (field value : String) : ImportM (Option Date) := do
  let some v ← plain field value | return none
  match Date.ofIso? v with
  | some d => return some d
  | none => error field s!"`{v}` isn't a date in the form YYYY-MM-DD"; return none

/-- Removes the address prefixes of a DOI. -/
private def doiOf (doi : String) : String :=
  ["https://doi.org/", "http://doi.org/", "https://dx.doi.org/", "http://dx.doi.org/", "doi:"].foldl
    (init := doi.trimAscii.toString) fun d pre =>
      if d.startsWith pre then (d.drop pre.length).toString else d

/-- The address in a field, without {lit}`\url` and TeX escapes. -/
private def urlOf (value : String) : String :=
  let value := value.trimAscii.toString
  let value :=
    if value.startsWith "\\url{" && value.endsWith "}" then (value.drop 5).dropEnd 1 |>.toString
    else value
  ["_", "%", "#", "&", "~", "$"].foldl (init := value) fun v c => v.replace ("\\" ++ c) c

/--
Checks whether a field belongs to the author's own tools: attached files, keywords, and the fields
of JabRef, Zotero, Mendeley and BibDesk that hold notes, reading state and local paths.
-/
private def isPrivateField (name : String) : Bool :=
  ["file", "keywords", "annote", "annotation", "comment", "comments", "owner", "timestamp", "groups",
    "ranking", "readstatus", "priority", "printed", "qualityassured", "relevance", "review", "pdf",
    "local-url", "date-added", "date-modified"].contains name ||
  ["comment-", "mendeley-", "bdsk-"].any fun (pre : String) => name.startsWith pre

/-- The entry types that BibTeX and biblatex name differently, and biblatex's types. -/
private def entryTypeOf (type : String) : EntryType :=
  match type with
  | "article" => .article
  | "book" => .book
  | "inbook" => .inbook
  | "collection" => .collection
  | "incollection" => .incollection
  | "proceedings" => .proceedings
  | "inproceedings" | "conference" => .inproceedings
  | "phdthesis" => .phdThesis
  | "mastersthesis" => .mastersThesis
  | "thesis" => .thesis
  | "techreport" => .techReport
  | "report" => .report
  | "manual" => .manual
  | "online" | "electronic" | "www" => .online
  | "software" => .software
  | "dataset" => .dataset
  | "patent" => .patent
  | "unpublished" => .unpublished
  | "booklet" => .booklet
  | "misc" => .misc
  | other => .other other

/-- The name fields of biblatex. -/
private def nameFieldNames : List String := [
  "author", "editor", "editora", "editorb", "editorc", "translator", "annotator", "commentator",
  "introduction", "foreword", "afterword", "bookauthor", "holder", "shortauthor", "shorteditor",
  "sortname", "namea", "nameb", "namec"]

private def setNames (field : String) (list : Reference.NameList) (r : Reference) : Reference :=
  match field with
  | "author" => { r with author := list }
  | "editor" => { r with editor := list }
  | "editora" => { r with editora := list }
  | "editorb" => { r with editorb := list }
  | "editorc" => { r with editorc := list }
  | "translator" => { r with translator := list }
  | "annotator" => { r with annotator := list }
  | "commentator" => { r with commentator := list }
  | "introduction" => { r with introduction := list }
  | "foreword" => { r with foreword := list }
  | "afterword" => { r with afterword := list }
  | "bookauthor" => { r with bookauthor := list }
  | "holder" => { r with holder := list }
  | "shortauthor" => { r with shortauthor := list }
  | "shorteditor" => { r with shorteditor := list }
  | "sortname" => { r with sortname := list }
  | "namea" => { r with namea := list }
  | "nameb" => { r with nameb := list }
  | "namec" => { r with namec := list }
  | _ => r

/-- The rich-text fields, with the BibTeX and biblatex names that each one has. -/
private def setText (field : String) (t : RefText.Text) (r : Reference) : Option Reference :=
  match field with
  | "title" => some { r with title := t }
  | "subtitle" => some { r with subtitle := t }
  | "titleaddon" => some { r with titleaddon := t }
  | "booktitle" => some { r with booktitle := t }
  | "booksubtitle" => some { r with booksubtitle := t }
  | "maintitle" => some { r with maintitle := t }
  | "journal" | "journaltitle" => some { r with journal := t }
  | "journalsubtitle" => some { r with journalsubtitle := t }
  | "issuetitle" => some { r with issuetitle := t }
  | "eventtitle" => some { r with eventtitle := t }
  | "series" => some { r with series := t }
  | "type" => some { r with type' := t }
  | "howpublished" => some { r with howpublished := t }
  | "note" => some { r with note := t }
  | "addendum" => some { r with addendum := t }
  | "version" => some { r with version := t }
  | "venue" => some { r with venue := t }
  | _ => none

/-- The fields that hold short plain text. -/
private def setLiteral (field : String) (v : String) (r : Reference) : Option Reference :=
  match field with
  | "editortype" => some { r with editortype := v }
  | "editoratype" => some { r with editoratype := v }
  | "editorbtype" => some { r with editorbtype := v }
  | "editorctype" => some { r with editorctype := v }
  | "nameatype" => some { r with nameatype := v }
  | "namebtype" => some { r with namebtype := v }
  | "namectype" => some { r with namectype := v }
  | "volume" => some { r with volume := v }
  | "volumes" => some { r with volumes := v }
  | "number" => some { r with number := v }
  | "issue" => some { r with issue := v }
  | "chapter" => some { r with chapter := v }
  | "part" => some { r with part := v }
  | "eid" => some { r with eid := v }
  | "pagetotal" => some { r with pagetotal := v }
  | "isbn" => some { r with isbn := v }
  | "issn" => some { r with issn := v }
  | "langid" => some { r with langid := v }
  | "edition" => some { r with edition := some (v : Edition) }
  | "pages" => some { r with pages := PageRange.ofString v }
  | _ => none

/-- The fields that hold literal lists, with the BibTeX and biblatex names that each one has. -/
private def setList (field : String) (ts : Array RefText.Text) (r : Reference) : Option Reference :=
  match field with
  | "publisher" => some { r with publisher := ts }
  | "institution" | "school" => some { r with institution := ts }
  | "organization" => some { r with organization := ts }
  | "location" | "address" => some { r with location := ts }
  | _ => none

/-- The fields that are read separately: dates, identifiers and fields that BibTeX resolves. -/
private def specialFields : List String := [
  "year", "month", "day", "date", "urldate", "eventdate", "origdate", "pubstate", "doi", "url",
  "eprint", "archiveprefix", "eprinttype", "primaryclass", "eprintclass", "crossref", "xref"]

private def literalFieldNames : List String := [
  "editortype", "editoratype", "editorbtype", "editorctype", "nameatype", "namebtype",
  "namectype", "volume", "volumes", "number", "issue", "chapter", "part", "eid", "pagetotal",
  "isbn", "issn", "langid", "edition", "pages"]

private def textFieldNames : List String := [
  "title", "subtitle", "titleaddon", "booktitle", "booksubtitle", "maintitle", "journal",
  "journaltitle", "journalsubtitle", "issuetitle", "eventtitle", "series", "type", "howpublished",
  "note", "addendum", "version", "venue"]

private def listFieldNames : List String :=
  ["publisher", "institution", "school", "organization", "location", "address"]

/-- Reads one field. A field that belongs to the author's own tools is left out. -/
private def readField (field value : String) : ImportM Unit := do
  if isPrivateField field then
    pure ()
  else if nameFieldNames.contains field then
    let list ← names field value
    setRef (setNames field list)
  else if textFieldNames.contains field then
    if let some t ← text field value then
      setRef fun r => (setText field t r).getD r
  else if literalFieldNames.contains field then
    if let some v ← plain field value then
      setRef fun r => (setLiteral field v r).getD r
  else if listFieldNames.contains field then
    let ts ← list field value
    setRef fun r => (setList field ts r).getD r
  else if specialFields.contains field then
    pure ()
  else
    -- A field that the model doesn't name keeps the part that is understood, with a warning.
    match ← readUnderstood value toRefText with
    | .ok t => setRef fun r => { r with fields := r.fields.push (field, t) }
    | .error (e, understood?) =>
      warning s!"The field `{field}` keeps only the part that is understood, because {e}"
      if let some t := understood? then setRef fun r => { r with fields := r.fields.push (field, t) }

/-- Reads the fields that are read separately. -/
private def readSpecial (field? : String → Option String) : ImportM Unit := do
  if let some d := field? "date" then
    if let some date ← dateField "date" d then setRef ({ · with date := some date })
  else if let some y := field? "year" then
    if let some y ← plain "year" y then readYear y
  if let some m := field? "month" then
    if let some m ← plain "month" m then
      match monthOf? m, (← get).reference.date with
      | some n, some d =>
        if (field? "date").isNone then
          setRef ({ · with date := some { d with start := { d.start with month := some n } } })
      | some _, none => warning "The field `month` is ignored, because the entry has no year"
      | none, _ => error "month" s!"`{m}` isn't a month"
  if let some day := field? "day" then
    if let some day ← plain "day" day then
      match day.toNat?.filter (fun n => 1 ≤ n && n ≤ 31), (← get).reference.date with
      | some n, some d =>
        if (field? "date").isNone && d.start.month.isSome then
          setRef ({ · with date := some { d with start := { d.start with day := some n } } })
      | _, _ => error "day" s!"`{day}` isn't a day of a month"
  let dateSetters : List (String × (Reference → Date → Reference)) := [
    ("urldate", fun r d => { r with urldate := some d }),
    ("eventdate", fun r d => { r with eventdate := some d }),
    ("origdate", fun r d => { r with origdate := some d })]
  for (field, set) in dateSetters do
    if let some v := field? field then
      if let some d ← dateField field v then setRef (set · d)
  if let some p := field? "pubstate" then
    if let some p ← plain "pubstate" p then
      let state : PubState := match p.toLower with
        | "forthcoming" => .forthcoming
        | "inpress" | "in press" => .inPress
        | "submitted" => .submitted
        | other => .other other
      setRef ({ · with pubstate := some state })
  -- A DOI is an identifier, so it is read literally, like an address.
  if let some d := field? "doi" then setRef ({ · with doi := some (doiOf (urlOf d)) })
  if let some u := field? "url" then setRef ({ · with url := some (urlOf u) })
  if let some e := field? "eprint" then
    let archive ← (field? "archiveprefix" <|> field? "eprinttype").mapM (plain "eprinttype")
    let primaryClass ← (field? "primaryclass" <|> field? "eprintclass").mapM (plain "eprintclass")
    setRef ({ · with eprint := some { id := urlOf e, archive := archive.join, primaryClass := primaryClass.join } })

/-- Reads one entry as a reference. -/
private def importEntry (entry : Entry) : ImportM Unit := do
  setRef ({ · with type := entryTypeOf entry.type })
  for (field, value) in entry.fields do
    readField field value
  readSpecial entry.field?
  -- The `type` field of a thesis or report can name its kind in biblatex's terms.
  let r := (← get).reference
  let kind := (RefText.plain r.type').toLower
  match r.type, kind with
  | .thesis, "phdthesis" => setRef ({ · with type := .phdThesis, type' := .empty })
  | .thesis, "mathesis" | .thesis, "mastersthesis" =>
    setRef ({ · with type := .mastersThesis, type' := .empty })
  | .report, "techreport" => setRef ({ · with type := .techReport, type' := .empty })
  | _, _ => pure ()
  -- A field that couldn't be read is reported as an import error, which explains what it lacks.
  let r := (← get).reference
  let failed := r.importErrors.map fun e => match e.field with
    | "year" | "month" | "day" => "date"
    | "journaltitle" => "journal"
    | "school" => "institution"
    | other => other
  for problem in r.missingFields do
    unless (problem.splitOn " or ").any failed.contains do
      warning s!"The entry lacks its {problem}"

/-- The entry types whose parent's title is their book title, by the parent's entry types. -/
private def partOfBook : List (List String × List String) := [
  (["book", "mvbook"], ["inbook", "bookinbook", "suppbook"]),
  (["collection", "mvcollection", "reference", "mvreference"],
    ["incollection", "suppcollection", "inreference"]),
  (["proceedings", "mvproceedings"], ["inproceedings", "conference"])
]

/--
Adds the fields that an entry inherits from its {lit}`crossref` parent under other names, as biblatex
does. A part of a book, a collection or proceedings gets the parent's title as its book title, and a
part of a book gets the parent's authors as the book's authors. The entry's own fields take
precedence. The parent's title, subtitle and title addon belong to the book's title, so the entry
doesn't keep them as its own.

The result also gives the position of each field that comes from the parent under another name: the
position of the parent's field.
-/
private def withParentTitles (db : Database) (i : Nat) (entry : Entry) :
    Entry × (String → Option (String × Position)) := Id.run do
  let noSources : String → Option (String × Position) := fun _ => none
  let some ref := entry.field? "crossref" | return (entry, noSources)
  let some p := db.findIdx? ref | return (entry, noSources)
  let some parent := db.entries[p]? | return (entry, noSources)
  unless partOfBook.any fun (parents, children) =>
      parents.contains parent.type && children.contains entry.type do
    return (entry, noSources)
  let mut renamed := [("title", "booktitle"), ("subtitle", "booksubtitle"),
    ("titleaddon", "booktitleaddon")]
  if ["book", "mvbook"].contains parent.type then renamed := renamed ++ [("author", "bookauthor")]
  let mut fields := entry.fields.filter fun (name, _) =>
    !(["title", "subtitle", "titleaddon"].contains name && db.inherits i name)
  let mut sources : Array (String × String) := #[]
  for (parentField, field) in renamed do
    if let some value := parent.field? parentField then
      unless fields.any (·.1 == field) do
        fields := fields.push (field, value)
        sources := sources.push (field, parentField)
  let source? (field : String) := do
    let (_, parentField) ← sources.find? (·.1 == field)
    db.fieldSource? p parentField
  return ({ entry with fields }, source?)

public section

/--
Reads the entries of a database as references.

The macros that the database's preamble defines are expanded in field values. An entry with a
{lit}`crossref` parent gets the parent's title as its book title, as biblatex does.
-/
def Database.references (db : Database) : Array ImportedEntry := Id.run do
  let macros := parseDefinitions db.preamble
  let mut out := #[]
  for h : i in [0:db.entries.size] do
    let (entry, parentSource?) := withParentTitles db i db.entries[i]
    let ctx : ImportContext :=
      { macros, key := entry.key, fieldSource? := fun f => parentSource? f <|> db.fieldSource? i f }
    let ((), s) := importEntry entry |>.run ctx |>.run {}
    out := out.push {
      key := entry.key, source? := db.source? i, reference := s.reference,
      errors := s.errors, warnings := s.warnings }
  return out

end
