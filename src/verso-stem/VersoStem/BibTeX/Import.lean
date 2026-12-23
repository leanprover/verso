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
import VersoUtil.Strings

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
open Verso.Strings (skipWhile)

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
  /-- Checks whether the entry inherits a field from its {lit}`crossref` parent. -/
  inherits : String → Bool := fun _ => false
  /-- The undefined macros that the value of a field uses. -/
  undefinedMacros : String → Array String := fun _ => #[]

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
    file
    line := pos.line
    column := pos.column
    key := ctx.key
    field
    message
  }
  modify fun s => {
    s with
    errors := s.errors.push s!"The field `{field}`: {message}"
    reference := { s.reference with importErrors := s.reference.importErrors.push e }
  }

private def warning (text : String) : ImportM Unit :=
  modify fun s => { s with warnings := s.warnings.push text }

private def setRef (f : Reference → Reference) : ImportM Unit :=
  modify fun s => { s with reference := f s.reference }

/--
The position after the math at {name}`p` and its closing delimiter {name}`close`, or the end of the
text when the math isn't closed.
-/
private def mathEnd {s : String} (p : s.Pos) (close : String) : s.Pos := Id.run do
  let mut p := p
  while h : p ≠ s.endPos do
    if (s.sliceFrom p).startsWith close then
      return p.nextn close.length
    let c := p.get h
    p := p.next h
    -- An escaped character doesn't close the math.
    if c == '\\' && ! close.startsWith "\\" then
      if h' : p ≠ s.endPos then p := p.next h'
  return p

/--
Removes the commands rejected by {name}`isKnownCommand` from TeX source.

The arguments of a removed command stay, as do braces, escaped characters, math and the commands
accepted by {name}`isKnownCommand`.
-/
private def withoutUnknownCommands (s : String) : String := Id.run do
  let mut out := ""
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    p := next
    if c == '$' then
      let stop :=
        if h' : next ≠ s.endPos then
          if next.get h' == '$' then mathEnd (next.next h') "$$" else mathEnd next "$"
        else
          next
      out := out ++ "$" ++ s.extract next stop
      p := stop
    else if c == '\\' then
      if h' : next ≠ s.endPos then
        let d := next.get h'
        if d == '(' || d == '[' then
          let stop := mathEnd (next.next h') (if d == '(' then "\\)" else "\\]")
          out := out ++ "\\" ++ s.extract next stop
          p := stop
        else if d.isAlpha then
          let stop := skipWhile next Char.isAlpha
          let name := s.extract next stop
          if isKnownCommand name then
            out := out ++ "\\" ++ name
            p := stop
          else
            p := skipWhile stop (· == ' ')
        else
          out := out.push c |>.push d
          p := next.next h'
      else
        out := out.push c
    else
      out := out.push c
  return out

/--
The text of TeX source without its commands and braces, keeping the arguments of commands and the
characters that commands escape.
-/
private def withoutCommands (s : String) : String := Id.run do
  let mut out := ""
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    p := next
    if c == '\\' then
      if h' : next ≠ s.endPos then
        let d := next.get h'
        if d.isAlpha then
          p := skipWhile (skipWhile next Char.isAlpha) (· == ' ')
        else
          if "&%$#_{} ".contains d then out := out.push d
          p := next.next h'
    else if c != '{' && c != '}' then
      out := out.push c
  return out

/--
Reads a field value with a conversion. When the conversion fails, the result is the error and the
reading of the part that is understood: the value without the commands that aren't known, or else,
when that fails too, without any commands or braces.
-/
private def readUnderstood (value : String) (convert : String → Except String α)
    : ImportM (Except (String × Option α) α) := do
  let macros := (← read).macros
  let expansion := expandMacros macros isKnownCommand value
  let attempt : Except String α := do convert (← expansion)
  match attempt with
  | .ok v => return .ok v
  | .error e =>
    let expanded := expansion.toOption.getD value
    let understood :=
      match convert (withoutUnknownCommands expanded) with
      | .ok v => some v
      | .error _ => (convert (withoutCommands value)).toOption
    return .error (e, understood)

/--
Reads a field value with a conversion. When the conversion fails, the error is recorded and the
result is the reading of the part that is understood.
-/
private def readWith (field value : String) (convert : String → Except String α)
    : ImportM (Option α) := do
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
    let names ←
      list.names.mapM (nameOfBibTeX (fun s => toPlainText s |>.map (·.trimAscii.toString)))
    return { names, others := list.others }
  return (← readWith field value convert).getD {}

/--
The end of the first item in a value and the start of the next item, when the value has more than
one item.

An item ends in front of an {lit}`and` that has whitespace on both sides and is outside of braces.
-/
private def nextItem? (s : String.Slice) : Option (s.Pos × s.Pos) := Id.run do
  let mut depth := 0
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
    if depth == 0 && isWhitespace c then
      if let some after := andAfter? next then
        return some (p, after)
    p := next
  return none

/-- Splits a value into its items, without the whitespace around them and without empty items. -/
private def splitAnd (s : String) : Array String.Slice := Id.run do
  let mut out := #[]
  let mut rest := s.toSlice
  repeat
    let some (stop, after) := nextItem? rest
      | break
    out := out.push (rest.sliceTo stop)
    rest := rest.sliceFrom after
  return out.push rest |>.map (·.trimAscii) |>.filter (!·.isEmpty)

/-- Reads a field value as a list of rich text separated by {lit}`and`. -/
private def list (field value : String) : ImportM (Array RefText.Text) := do
  return (← readWith field value fun v => (splitAnd v).mapM (toRefText ·.copy)).getD #[]

/-- The English names of the months, in lower case. -/
private def monthNames : Array String := #[
  "january", "february", "march", "april", "may", "june",
  "july", "august", "september", "october", "november", "december"
]

/-- Reads a month: a number from 1 to 12, or an English month name or its first three letters. -/
private def monthOf? (s : String) : Option Nat :=
  let s := s.trimAscii.toString.toLower
  let s := if s.endsWith "." then (s.dropEnd 1).toString else s
  match s.toNat? with
  | some n => if 1 ≤ n && n ≤ 12 then some n else none
  | none => (monthNames.findIdx? fun name => name == s || (name.take 3).toString == s).map (· + 1)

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
    let part (p : String.Slice) : Option DatePart :=
      let p := p.trimAscii
      if p.all Char.isDigit then p.toNat?.map fun year => { year } else none
    match (y.split "–").toArray with
    | #[a] =>
      match part a with
      | some d => setRef ({ · with date := some { start := d } })
      | none => error "year" s!"`{y}` isn't a number"
    | #[a, b] =>
      match part a, part b with
      | some a, some b => setRef ({ · with date := some { start := a, stop := some b } })
      | _, _ => error "year" s!"`{y}` isn't a number or a range of years"
    | _ => error "year" s!"`{y}` isn't a number"

/-- Reads a date in ISO 8601 form. -/
private def dateField (field value : String) : ImportM (Option Date) := do
  let some v ← plain field value
    | return none
  match Date.ofIso? v with
  | some d => return some d
  | none => error field s!"`{v}` isn't a date in the form YYYY-MM-DD"; return none

/-- Removes the address prefixes of a DOI. -/
private def doiOf (doi : String) : String :=
  let doi := doi.trimAscii
  let prefixes :=
    #["https://doi.org/", "http://doi.org/", "https://dx.doi.org/", "http://dx.doi.org/", "doi:"]
  (prefixes.foldl (init := doi) fun d pre => (d.dropPrefix? pre).getD d).copy

/-- The address in a field, without {lit}`\url` and TeX escapes. -/
private def urlOf (value : String) : String :=
  let value := value.trimAscii.toString
  let value :=
    if value.startsWith "\\url{" && value.endsWith "}" then
      (value.drop 5).dropEnd 1 |>.toString
    else
      value
  #["_", "%", "#", "&", "~", "$"].foldl (init := value) fun v c => v.replace ("\\" ++ c) c

/--
Checks whether a field belongs to the author's own tools: attached files, keywords, and the fields
of JabRef, Zotero, Mendeley and BibDesk that hold notes, reading state and local paths.
-/
private def isPrivateField (name : String) : Bool :=
  match name with
  | "file"
  | "keywords"
  | "annote"
  | "annotation"
  | "comment"
  | "comments"
  | "owner"
  | "timestamp"
  | "groups"
  | "ranking"
  | "readstatus"
  | "priority"
  | "printed"
  | "qualityassured"
  | "relevance"
  | "review"
  | "pdf"
  | "local-url"
  | "date-added"
  | "date-modified" =>
    true
  | _ => #["comment-", "mendeley-", "bdsk-"].any fun (pre : String) => name.startsWith pre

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

/-- Sets one of the name fields of biblatex. -/
private def nameSetter? : String → Option (Reference.NameList → Reference → Reference)
  | "author" => some fun list r => { r with author := list }
  | "editor" => some fun list r => { r with editor := list }
  | "editora" => some fun list r => { r with editora := list }
  | "editorb" => some fun list r => { r with editorb := list }
  | "editorc" => some fun list r => { r with editorc := list }
  | "translator" => some fun list r => { r with translator := list }
  | "annotator" => some fun list r => { r with annotator := list }
  | "commentator" => some fun list r => { r with commentator := list }
  | "introduction" => some fun list r => { r with introduction := list }
  | "foreword" => some fun list r => { r with foreword := list }
  | "afterword" => some fun list r => { r with afterword := list }
  | "bookauthor" => some fun list r => { r with bookauthor := list }
  | "holder" => some fun list r => { r with holder := list }
  | "shortauthor" => some fun list r => { r with shortauthor := list }
  | "shorteditor" => some fun list r => { r with shorteditor := list }
  | "sortname" => some fun list r => { r with sortname := list }
  | "namea" => some fun list r => { r with namea := list }
  | "nameb" => some fun list r => { r with nameb := list }
  | "namec" => some fun list r => { r with namec := list }
  | _ => none

/-- Sets one of the rich-text fields, with each field's BibTeX and biblatex names. -/
private def textSetter? : String → Option (RefText.Text → Reference → Reference)
  | "title" => some fun t r => { r with title := t }
  | "subtitle" => some fun t r => { r with subtitle := t }
  | "titleaddon" => some fun t r => { r with titleaddon := t }
  | "booktitle" => some fun t r => { r with booktitle := t }
  | "booksubtitle" => some fun t r => { r with booksubtitle := t }
  | "maintitle" => some fun t r => { r with maintitle := t }
  | "journal" | "journaltitle" => some fun t r => { r with journal := t }
  | "journalsubtitle" => some fun t r => { r with journalsubtitle := t }
  | "issuetitle" => some fun t r => { r with issuetitle := t }
  | "eventtitle" => some fun t r => { r with eventtitle := t }
  | "series" => some fun t r => { r with series := t }
  | "type" => some fun t r => { r with type' := t }
  | "howpublished" => some fun t r => { r with howpublished := t }
  | "note" => some fun t r => { r with note := t }
  | "addendum" => some fun t r => { r with addendum := t }
  | "version" => some fun t r => { r with version := t }
  | "venue" => some fun t r => { r with venue := t }
  | _ => none

/-- Sets one of the fields that hold short plain text. -/
private def literalSetter? : String → Option (String → Reference → Reference)
  | "editortype" => some fun v r => { r with editortype := v }
  | "editoratype" => some fun v r => { r with editoratype := v }
  | "editorbtype" => some fun v r => { r with editorbtype := v }
  | "editorctype" => some fun v r => { r with editorctype := v }
  | "nameatype" => some fun v r => { r with nameatype := v }
  | "namebtype" => some fun v r => { r with namebtype := v }
  | "namectype" => some fun v r => { r with namectype := v }
  | "volume" => some fun v r => { r with volume := v }
  | "volumes" => some fun v r => { r with volumes := v }
  | "number" => some fun v r => { r with number := v }
  | "issue" => some fun v r => { r with issue := v }
  | "chapter" => some fun v r => { r with chapter := v }
  | "part" => some fun v r => { r with part := v }
  | "eid" => some fun v r => { r with eid := v }
  | "pagetotal" => some fun v r => { r with pagetotal := v }
  | "isbn" => some fun v r => { r with isbn := v }
  | "issn" => some fun v r => { r with issn := v }
  | "langid" => some fun v r => { r with langid := v }
  | "edition" => some fun v r => { r with edition := some (v : Edition) }
  | "pages" => some fun v r => { r with pages := PageRange.ofString v }
  | _ => none

/-- Sets one of the fields that hold literal lists, with their BibTeX and biblatex names. -/
private def listSetter? : String → Option (Array RefText.Text → Reference → Reference)
  | "publisher" => some fun ts r => { r with publisher := ts }
  | "institution" | "school" => some fun ts r => { r with institution := ts }
  | "organization" => some fun ts r => { r with organization := ts }
  | "location" | "address" => some fun ts r => { r with location := ts }
  | _ => none

/--
Checks whether a field is read separately: dates, identifiers and fields that BibTeX resolves.
-/
private def isSpecialField : String → Bool
  | "year"
  | "month"
  | "day"
  | "date"
  | "urldate"
  | "eventdate"
  | "origdate"
  | "pubstate"
  | "doi"
  | "url"
  | "eprint"
  | "archiveprefix"
  | "eprinttype"
  | "primaryclass"
  | "eprintclass"
  | "crossref"
  | "xref" =>
    true
  | _ => false

/-- Reads one field. A field that belongs to the author's own tools is left out. -/
private def readField (field value : String) : ImportM Unit := do
  if isPrivateField field then
    pure ()
  else if let some set := nameSetter? field then
    let list ← names field value
    setRef (set list)
  else if let some set := textSetter? field then
    if let some t ← text field value then
      setRef (set t)
  else if let some set := literalSetter? field then
    if let some v ← plain field value then
      setRef (set v)
  else if let some set := listSetter? field then
    let ts ← list field value
    setRef (set ts)
  else if isSpecialField field then
    pure ()
  else
    -- A field that the model doesn't name keeps the part that is understood, with a warning.
    match ← readUnderstood value toRefText with
    | .ok t => setRef fun r => { r with fields := r.fields.push (field, t) }
    | .error (e, understood?) =>
      warning s!"The field `{field}` keeps only the part that is understood, because {e}"
      if let some t := understood? then
        setRef fun r => { r with fields := r.fields.push (field, t) }

/--
The first of several fields that are present in the entry, with its value.

The entry's own fields come before the fields that it inherits, so that an inherited field doesn't
take the place of a field that is present in the entry under another name.
-/
private def firstOf (field? : String → Option String) (fields : Array String)
    : ImportM (Option (String × String)) := do
  let inherits := (← read).inherits
  let found (own : Bool) : Option (String × String) :=
    fields.findSome? fun f => if inherits f == own then none else (field? f).map (f, ·)
  return found true <|> found false

/-- Reads the fields that are read separately. -/
private def readSpecial (field? : String → Option String) : ImportM Unit := do
  let dateSource ← firstOf field? #["date", "year"]
  match dateSource with
  | some ("date", d) =>
    if let some date ← dateField "date" d then setRef ({ · with date := some date })
  | some (_, y) => if let some y ← plain "year" y then readYear y
  | none => pure ()
  -- The month and the day add to a year. A date has its own month and day, so an inherited month
  -- or day doesn't apply to it.
  let fromYear := dateSource.any (·.1 == "year")
  let inherits := (← read).inherits
  let field? (f : String) :=
    if dateSource.any (·.1 == "date") && inherits f && (f == "month" || f == "day") then
      none
    else
      field? f
  if let some m := field? "month" then
    if let some m ← plain "month" m then
      match monthOf? m, (← get).reference.date with
      | some n, some d =>
        if fromYear then
          setRef ({ · with date := some { d with start := { d.start with month := some n } } })
      | some _, none => warning "The field `month` is ignored, because the entry has no year"
      | none, _ => error "month" s!"`{m}` isn't a month"
  if let some day := field? "day" then
    if let some day ← plain "day" day then
      match day.toNat?, (← get).reference.date with
      | none, _ => error "day" s!"`{day}` isn't a day of a month"
      | some _, none => warning "The field `day` is ignored, because the entry has no year"
      | some n, some d =>
        if fromYear then
          match d.start.month with
          | none => warning "The field `day` is ignored, because the entry has no month"
          | some m =>
            if isDayOf d.start.year m n then
              setRef ({ · with date := some { d with start := { d.start with day := some n } } })
            else
              error "day" s!"`{day}` isn't a day of month {m} of {d.start.year}"
  let dateSetters : Array (String × (Reference → Date → Reference)) := #[
    ("urldate", fun r d => { r with urldate := some d }),
    ("eventdate", fun r d => { r with eventdate := some d }),
    ("origdate", fun r d => { r with origdate := some d })
  ]
  for (field, set) in dateSetters do
    if let some v := field? field then
      if let some d ← dateField field v then setRef (set · d)
  if let some p := field? "pubstate" then
    if let some p ← plain "pubstate" p then
      let state : PubState :=
        match p.toLower with
        | "forthcoming" => .forthcoming
        | "inpress" | "in press" => .inPress
        | "submitted" => .submitted
        | _ => .other p
      setRef ({ · with pubstate := some state })
  -- A DOI is an identifier, so it is read literally, like an address.
  if let some d := field? "doi" then setRef ({ · with doi := some (doiOf (urlOf d)) })
  if let some u := field? "url" then setRef ({ · with url := some (urlOf u) })
  if let some e := field? "eprint" then
    let archive ← (← firstOf field? #["archiveprefix", "eprinttype"]).mapM fun (f, v) => plain f v
    let primaryClass ←
      (← firstOf field? #["primaryclass", "eprintclass"]).mapM fun (f, v) => plain f v
    setRef ({
      · with
      eprint := some { id := urlOf e, archive := archive.join, primaryClass := primaryClass.join }
    })

/-- The reference field that is set by a BibTeX or biblatex field. -/
private def sameField : String → String
  | "address" => "location"
  | "journaltitle" => "journal"
  | "school" => "institution"
  | "year" => "date"
  | "eprinttype" => "archiveprefix"
  | "eprintclass" => "primaryclass"
  | other => other

/-- Reads one entry as a reference. -/
private def importEntry (entry : Entry) : ImportM Unit := do
  setRef ({ · with type := entryTypeOf entry.type })
  -- An inherited field isn't read when the entry gives the same field under any of its names, so
  -- that the problems of the parent's value aren't reported.
  let inherits := (← read).inherits
  let ownFields :=
    entry.fields.filterMap fun (f, _) => if inherits f then none else some (sameField f)
  let used (f : String) := ! inherits f || ! ownFields.contains (sameField f)
  for (field, value) in entry.fields do
    if used field then
      readField field value
      -- The database's reader leaves out an undefined macro, so the value is incomplete.
      for name in (← read).undefinedMacros field do
        error field s!"The macro `{name}` is undefined"
  readSpecial fun f => if used f then entry.field? f else none
  -- The `type` field of a thesis or report can name its kind in biblatex's terms.
  let r := (← get).reference
  let kind := (RefText.plain r.type').toLower
  match r.type, kind with
  | .thesis, "phdthesis" => setRef ({ · with type := .phdThesis, type' := .empty })
  | .thesis, "mathesis"
  | .thesis, "mastersthesis" =>
    setRef ({ · with type := .mastersThesis, type' := .empty })
  | .report, "techreport" => setRef ({ · with type := .techReport, type' := .empty })
  | _, _ => pure ()
  -- A field that couldn't be read is reported as an import error, which explains what it lacks.
  let r := (← get).reference
  let failed :=
    r.importErrors.map fun e =>
      match e.field with
      | "year" | "month" | "day" => "date"
      | "journaltitle" => "journal"
      | "school" => "institution"
      | other => other
  for problem in r.missingFields do
    unless (problem.split " or ").any (fun p => failed.any (p == ·.toSlice)) do
      warning s!"The entry lacks its {problem}"

/-- The kinds of books that an entry can be part of. -/
private inductive BookKind where
  | book
  | collection
  | proceedings
deriving BEq

/-- The kind of book that an entry type describes, if any. -/
private def bookKind? : String → Option BookKind
  | "book" | "mvbook" => some .book
  | "collection" | "mvcollection" | "reference" | "mvreference" => some .collection
  | "proceedings" | "mvproceedings" => some .proceedings
  | _ => none

/-- The kind of book that an entry type is part of. -/
private def partOfBookKind? : String → Option BookKind
  | "inbook" | "bookinbook" | "suppbook" => some .book
  | "incollection" | "suppcollection" | "inreference" => some .collection
  | "inproceedings" | "conference" => some .proceedings
  | _ => none

/--
Adds the fields that an entry inherits from its {lit}`crossref` parent under other names, as biblatex
does. A part of a book, a collection or proceedings gets the parent's title as its book title, and a
part of a book gets the parent's authors as the book's authors. The entry's own fields take
precedence. The parent's title, subtitle and title addon belong to the book's title, so the entry
doesn't keep them as its own.

The result also gives the origin of each field that comes from the parent under another name: the
parent's index in the database and the name of the parent's field.
-/
private def withParentTitles (db : Database) (i : Nat) (entry : Entry)
    : Entry × (String → Option (Nat × String)) := Id.run do
  let noSources : String → Option (Nat × String) := fun _ => none
  let some ref := entry.field? "crossref"
    | return (entry, noSources)
  let some p := db.findIdx? ref
    | return (entry, noSources)
  let some parent := db.entries[p]?
    | return (entry, noSources)
  let some kind := bookKind? parent.type
    | return (entry, noSources)
  unless partOfBookKind? entry.type == some kind do
    return (entry, noSources)
  let mut renamed := #[
    ("title", "booktitle"), ("subtitle", "booksubtitle"),
    ("titleaddon", "booktitleaddon")
  ]
  if kind == .book then renamed := renamed.push ("author", "bookauthor")
  let isTitle : String → Bool
    | "title" | "subtitle" | "titleaddon" => true
    | _ => false
  let mut fields := entry.fields.filter fun (name, _) => !(isTitle name && db.inherits i name)
  let mut sources : Array (String × String) := #[]
  for (parentField, field) in renamed do
    if let some value := parent.field? parentField then
      unless fields.any (·.1 == field) do
        fields := fields.push (field, value)
        sources := sources.push (field, parentField)
  let origin? (field : String) := (p, ·.2) <$> sources.find? (·.1 == field)
  return ({ entry with fields }, origin?)

public section

/--
Reads the entries of a database as references.

The macros that the database's preamble defines are expanded in field values. An entry with a
{lit}`crossref` parent gets the parent's title as its book title, as biblatex does.
-/
def Database.references (db : Database) : Array ImportedEntry := Id.run do
  let macros := parseDefinitions db.preamble
  let mut out := #[]
  for h : i in 0...db.entries.size do
    let (entry, origin?) := withParentTitles db i db.entries[i]
    let ctx : ImportContext := {
      macros
      key := entry.key
      fieldSource? := fun f =>
        match origin? f with
        | some (p, parentField) => db.fieldSource? p parentField
        | none => db.fieldSource? i f
      inherits := fun f => (origin? f).isSome || db.inherits i f
      undefinedMacros := fun f =>
        match origin? f with
        | some (p, parentField) => db.undefinedMacros? p parentField
        | none => db.undefinedMacros? i f
    }
    let ((), s) := importEntry entry |>.run ctx |>.run {}
    out :=
      out.push {
        key := entry.key
        source? := db.source? i
        reference := s.reference
        errors := s.errors
        warnings := s.warnings
      }
  return out

end
