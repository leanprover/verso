/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Doc.Html
public import Verso.Output.Html
public import VersoStem.BibTeX.Database
public import VersoStem.BibTeX.Name
public import VersoStem.BibTeX.Text
public import VersoStem.Citation.Locator
public import VersoStem.Citation.Source
public import VersoStem.Citation.State
public import VersoStem.Reference.Basic
public import VersoUtil.Strings

set_option doc.verso true

/-!
HTML for citations, for lists of works cited, and for references.

Everything here works for any genre. The genre supplies the links and the rendering of inline
elements.
-/

namespace Verso.Stem
open Verso.Strings (intercalate)

open Verso Doc Output
open Verso.Doc.Html (HtmlT)
open Verso.Output.Html

public section

namespace Citation

/-- One reference of an in-text citation. -/
structure InTextItem where
  /-- The short text for the authors. -/
  authorText : String
  /-- The year, with its suffix. -/
  year : String
  /-- The address of the reference's full entry. -/
  href? : Option String := none

/-- Joins HTML with a separator. -/
def joinHtml (separator : Html) (parts : Array Html) : Html := Id.run do
  let mut out := .empty
  for h : i in 0...parts.size do
    out := if i == 0 then parts[i] else out ++ separator ++ parts[i]
  return out

/--
Renders one reference of an in-text citation in author-year form.

A textual citation writes the reference as {lit}`Author (Year)`, and the other styles write it as
{lit}`Author, Year`. The reference links to the address of its full entry.
-/
def inTextItem (style : Style) (item : InTextItem) : Html :=
  let text :=
    match style with
    | .textual => s!"{item.authorText} ({item.year})"
    | .parenthetical | .here => s!"{item.authorText}, {item.year}"
  match item.href? with
  | some href => html%{<a href={href}>{text}</a>}
  | none => html%{<span>{text}</span>}

/--
Renders an in-text citation from the rendered text of its references.

A textual citation has the form {lit}`Author (Year), Lemma 3, note`. A parenthetical citation has
the form {lit}`(Author, Year; Author, Year, Lemma 3, note)`. Each reference is rendered by
{name}`inTextItem`.
-/
def inTextCitation
    (style : Style) (items : Array Html) (locator : Locator := {}) (note? : Option Html := none)
    : Html :=
  let parts := #[joinHtml (.text "; ") items]
  let parts :=
    match locator.text? with
    | some text => parts.push (.text text)
    | none => parts
  let parts :=
    match note? with
    | some note => parts.push note
    | none => parts
  let core := joinHtml (.text ", ") parts
  match style with
  | .parenthetical => html%{<span class="citation-in-text">({core})</span>}
  | .textual | .here => html%{<span class="citation-in-text">{core}</span>}

/--
The text that describes where a citation is.

The text gives the innermost heading that contains the citation, as in
{lit}`2.1. Literate Programming`, or else the citation's number among the uses of its reference.
The element that contains the citation, such as a theorem, is named by {name}`within`.
-/
def CiteUse.placeText (use : CiteUse) (index : Nat) (within : Option String := none) : String :=
  let heading (h : Heading) : String :=
    match h.number with
    | some n => s!"{n}. {h.title}"
    | none => h.title
  let place := #[(use.section <|> use.chapter).map heading, within].filterMap fun text? => text?
  let place := if place.isEmpty then s!"Citation {index + 1}" else intercalate ", " place
  match use.locator.text? with
  | some locator => s!"{place} ({locator})"
  | none => place

/--
Renders a list of works cited.

Each reference has its HTML identifier, its full entry, and a collapsed list of links to the
places that cite it.
The function {name}`entry` renders a full entry, and {name}`useHref` gives the address of a citing
element.
-/
def worksCited
    {g : Genre} {m : Type → Type} {ρ : Type} [Monad m]
    (references : Array (CitedReference ρ)) (entry : CitedReference ρ → HtmlT g m Html)
    (useHref : CiteUse → Option String)
    : HtmlT g m Html := do
  let rows ←
    references.mapM fun reference => do
      let uses :=
        reference.uses.mapIdx fun i use =>
          let text := use.placeText i
          match useHref use with
          | some href => html%{<li><a href={href}>{text}</a></li>}
          | none => html%{<li>{text}</li>}
      let citedFrom :=
        if uses.isEmpty then
          Html.empty
        else
          html%{
        <details class="cited-from">
          <summary>{s!"Cited from ({uses.size})"}</summary>
          <ul>{uses}</ul>
        </details>
      }
      return html%{<li id={reference.htmlId.toString}>{← entry reference}{citedFrom}</li>}
  return html%{<ul class="works-cited">{rows}</ul>}

/-- The style sheet for citations and lists of works cited. -/
def css : String :=
  r#"
.works-cited {
  list-style: none;
  padding-left: 0;
}
.works-cited > li {
  margin-bottom: 0.75em;
  padding-left: 2em;
  text-indent: -2em;
}
.works-cited > li > * {
  text-indent: 0;
}
.works-cited .cited-from {
  font-size: 0.9em;
}
.works-cited .cited-from summary {
  cursor: pointer;
}
.works-cited .cited-from ul {
  margin: 0.25em 0 0 0;
  padding-left: 1.5em;
}
/* An entry looks like text and opens the details of its work. Genres style the details further. */
.reference-entry {
  font: inherit;
  color: inherit;
  background: none;
  border: none;
  margin: 0;
  padding: 0;
  text-align: inherit;
  text-indent: inherit;
  cursor: pointer;
}
.reference-details:popover-open {
  display: grid;
  grid-template-columns: auto 1fr;
  gap: 0.25em 1em;
  color: var(--verso-tooltip-color);
  background: var(--verso-tooltip-bg-color);
  border: 1px solid var(--verso-tooltip-border-color);
  text-indent: 0;
  text-align: start;
}
@supports (position-area: bottom) {
  .reference-details:popover-open {
    inset: auto;
    margin: 0;
    position-area: bottom span-right;
    position-try-fallbacks: flip-block, flip-inline;
  }
}
.reference-details .value {
  overflow-wrap: anywhere;
}
"#

end Citation

namespace Reference

/-- A human-readable list, as in {lit}`A, B and C`. -/
private def andList (items : Array Html) : Html :=
  match items.back? with
  | none => .empty
  | some last =>
    if items.size == 1 then
      last
    else
      Citation.joinHtml (.text ", ") items.pop ++ .text " and " ++ last

section
variable {g : Genre} {m : Type → Type} [Monad m]

/--
Renders rich text from a reference.

Text, code and math are rendered by {name}`go`, so the genre decides how math looks. The markup
of the rich text has its usual HTML. When {name}`links` is false, links are shown as their text.
-/
partial def textHtml (go : Doc.Inline g → HtmlT g m Html) (t : RefText.Text) (links := true)
    : HtmlT g m Html := do
  let many (xs : Array RefText.Text) : HtmlT g m Html := Html.seq <$> xs.mapM (textHtml go · links)
  match t with
  | .text s => go (.text s)
  | .code s => go (.code s)
  | .math mode s => go (.math mode s)
  | .linebreak s => go (.linebreak s)
  | .image alt url => go (.image alt url)
  | .emph xs => return html%{<em>{← many xs}</em>}
  | .bold xs => return html%{<strong>{← many xs}</strong>}
  | .concat xs | .footnote _ xs | .other .nocase xs => many xs
  | .link xs url => if links then return html%{<a href={url}>{← many xs}</a>} else many xs
  | .other .superscript xs => return html%{<sup>{← many xs}</sup>}
  | .other .subscript xs => return html%{<sub>{← many xs}</sub>}
  | .other .smallCaps xs => return html%{<span style="font-variant: small-caps">{← many xs}</span>}

/-- Renders rich text, when it isn't empty. -/
private def textHtml? (go : Doc.Inline g → HtmlT g m Html) (t : RefText.Text) (links := true)
    : HtmlT g m (Option Html) :=
  if RefText.isEmpty t then pure none else some <$> textHtml go t links

/-- Renders a list of rich text as a human-readable list, when the list isn't empty. -/
private def listHtml? (go : Doc.Inline g → HtmlT g m Html) (ts : Array RefText.Text) (links := true)
    : HtmlT g m (Option Html) :=
  if ts.isEmpty then
    pure none
  else
    some <$> (andList <$> ts.mapM (textHtml go · links))

/-- Renders a list of names in reading order. -/
private def namesHtml (list : NameList) : Html :=
  let names := andList (list.names.map (.text ·.display))
  if list.others then names ++ html%{ <em>et al.</em>} else names

/-- The English ordinal of a number, such as {lit}`2nd`. -/
def ordinal (n : Nat) : String :=
  let suffix :=
    if [11, 12, 13].contains (n % 100) then
      "th"
    else
      match n % 10 with
      | 1 => "st"
      | 2 => "nd"
      | 3 => "rd"
      | _ => "th"
  s!"{n}{suffix}"

/-- The text of an edition, such as {lit}`2nd edition`. -/
def editionText : Edition → String
  | .number n => s!"{ordinal n} edition"
  | .text t =>
    let lower := t.toLower
    if lower.contains "edition" || lower.contains "ed." then t else s!"{t} edition"

/-- The names of the months. -/
private def monthNames : Array String := #[
  "January", "February", "March", "April", "May", "June",
  "July", "August", "September", "October", "November", "December"
]

/-- The text of a date, such as {lit}`1 May 2024`. -/
def DatePart.text (d : DatePart) : String :=
  match d.month.bind (monthNames[· - 1]?), d.day with
  | some month, some day => s!"{day} {month} {d.year}"
  | some month, none => s!"{month} {d.year}"
  | none, _ => toString d.year

/-- The text of a date or a range of dates. -/
def dateText (d : Date) : String :=
  match d.stop with
  | some stop => s!"{d.start.text}–{stop.text}"
  | none => d.start.text

/-- The text of a publication state, such as {lit}`Forthcoming`. -/
def PubState.text : PubState → String
  | .forthcoming => "Forthcoming"
  | .inPress => "In press"
  | .submitted => "Submitted"
  | .other t => t.capitalize

/-- The kind of a work, in words. -/
def EntryType.describe : EntryType → String
  | .article => "Article"
  | .book => "Book"
  | .inbook => "Part of a book"
  | .collection => "Collection"
  | .incollection => "Contribution to a collection"
  | .proceedings => "Proceedings"
  | .inproceedings => "Conference paper"
  | .phdThesis => "PhD thesis"
  | .mastersThesis => "Master's thesis"
  | .thesis => "Thesis"
  | .techReport => "Technical report"
  | .report => "Report"
  | .manual => "Manual"
  | .online => "Online resource"
  | .software => "Software"
  | .dataset => "Dataset"
  | .patent => "Patent"
  | .unpublished => "Unpublished work"
  | .booklet => "Booklet"
  | .misc => "Work"
  | .other name => name.capitalize

/-- The phrase that introduces contributors in a role, such as {lit}`Compiled by`. -/
def rolePhrase (role : String) : String :=
  match role.toLower with
  | "editor" => "Edited by"
  | "compiler" => "Compiled by"
  | "founder" => "Founded by"
  | "continuator" => "Continued by"
  | "redactor" => "Redacted by"
  | "reviser" => "Revised by"
  | "collaborator" => "In collaboration with"
  | "organizer" => "Organized by"
  | "director" => "Directed by"
  | other => s!"{other.capitalize} by"

/-- The address of an eprint in its archive, for the archives whose addresses are known. -/
def eprintHref? (e : Eprint) : Option String :=
  match e.archive.map (·.toLower) with
  | some "arxiv" => some s!"https://arxiv.org/abs/{e.id}"
  | some "pubmed" => some s!"https://pubmed.ncbi.nlm.nih.gov/{e.id}"
  | some "hdl" => some s!"https://hdl.handle.net/{e.id}"
  | some "jstor" => some s!"https://www.jstor.org/stable/{e.id}"
  | some "googlebooks" => some s!"https://books.google.com/books?id={e.id}"
  | _ => none

/-- The pages of a work, such as {lit}`pp. 97–111`. -/
private def pagesText? (r : Reference) : Option String :=
  if r.pages.isEmpty then
    none
  else
    let label := if r.pages.size > 1 || r.pages.any (·.stop.isSome) then "pp." else "p."
    some s!"{label} {intercalate ", " (r.pages.map (·.text))}"

/-- Checks whether an entry type is a kind of thesis. -/
private def isThesis : EntryType → Bool
  | .phdThesis | .mastersThesis | .thesis => true
  | _ => false

/-- Checks whether a number identifies a kind of work within its issuer, such as a report. -/
private def isNumbered : EntryType → Bool
  | .techReport | .report | .patent => true
  | _ => false

/-- The kind of a thesis, report or patent when the reference doesn't name it. -/
private def defaultKind : EntryType → String
  | .phdThesis => "PhD thesis"
  | .mastersThesis => "Master's thesis"
  | .thesis => "Thesis"
  | .techReport => "Technical report"
  | .patent => "Patent"
  | _ => "Report"

/--
Joins sentences, each with its HTML and the plain text that it ends with. A sentence that ends
with punctuation doesn't get a period of its own.
-/
private def joinSentences (sentences : Array (Html × String)) : Html :=
  .seq <| sentences.mapIdx fun i (h, plain) =>
    let stop := if plain.endsWith '.' || plain.endsWith '?' || plain.endsWith '!' then "" else "."
    (if i == 0 then .empty else .text " ") ++ h ++ .text stop

/--
Renders the text of a bibliography entry: the contributors and year, the title, where the work
appeared, its other contributors, and the details of its publication.

When {name}`links` is false, links in rich text are shown as their text.
-/
def entryHtml
    (go : Doc.Inline g → HtmlT g m Html) (r : Reference) (yearSuffix : String := "") (links := true)
    : HtmlT g m Html := do
  let text (t : RefText.Text) : HtmlT g m (Option Html) := textHtml? go t links
  let joined (parts : Array RefText.Text) : HtmlT g m (Option Html) := do
    let hs := (← parts.mapM text).filterMap id
    pure (if hs.isEmpty then none else some (Citation.joinHtml (.text ": ") hs))
  let lastPlain (parts : Array RefText.Text) : String :=
    ((parts.filter (! RefText.isEmpty ·)).back?.map RefText.plain).getD ""
  let mut out : Array (Html × String) := #[]
  -- The contributors and the year.
  let year := r.yearText ++ yearSuffix
  let creators := r.creators
  let editorsLead := r.author.isEmpty && !creators.isEmpty
  let who : Option Html :=
    if creators.isEmpty then
      none
    else if editorsLead then
      some (namesHtml creators ++ .text (if creators.names.size == 1 then " (ed.)" else " (eds.)"))
    else
      some (namesHtml creators)
  match who with
  | some w => out := out.push (if year.isEmpty then (w, "") else (w ++ .text s!", {year}", year))
  | none =>
    unless year.isEmpty do
      out := out.push (.text year, year)
  -- The title. Works that appear in a larger work have quoted titles, and others italic ones.
  let contained := [EntryType.article, .inbook, .incollection, .inproceedings].contains r.type
  -- The piece that identifies the work: its title, or else its title addon, or else its first piece.
  let mut naming : Option Nat := none
  if let some t ← joined #[r.title, r.subtitle] then
    let t := if contained then html%{“{t}”} else html%{<em>{t}</em>}
    naming := some out.size
    out := out.push (t, lastPlain #[r.title, r.subtitle])
  if let some t ← text r.titleaddon then
    naming := naming <|> some out.size
    out := out.push (t, RefText.plain r.titleaddon)
  -- Where the work appeared.
  if r.type == .article then
    let mut journal : Option Html :=
      (← joined #[r.journal, r.journalsubtitle]).map (html%{<em>{·}</em>})
    let number := r.number <|> r.issue
    let volume :=
      match r.volume, number with
      | some v, some n => some s!"{v}({n})"
      | some v, none => some v
      | none, some n => some s!"no. {n}"
      | none, none => none
    let place := (pagesText? r) <|> (r.eid.map (s!"article {·}"))
    if let some v := volume then
      journal := some ((journal.map (· ++ .text " ")).getD .empty ++ .text v)
    if let some p := place then
      journal := some ((journal.map (· ++ .text ", ")).getD .empty ++ .text p)
    if let some j := journal then out := out.push (j, "")
    if let some t ← text r.issuetitle then out := out.push (t, RefText.plain r.issuetitle)
  if [EntryType.inbook, .incollection, .inproceedings].contains r.type then
    let mut parts : Array Html := #[]
    unless r.bookauthor.isEmpty do
      parts := parts.push (namesHtml r.bookauthor)
    if let some b ← joined #[r.booktitle, r.booksubtitle] then
      parts := parts.push html%{<em>{b}</em>}
    if let some m ← text r.maintitle then parts := parts.push html%{<em>{m}</em>}
    unless parts.isEmpty do
      out := out.push (.text "In " ++ Citation.joinHtml (.text ", ") parts, "")
  if let some e ← text r.eventtitle then
    let venue ← text r.venue
    let extra := (#[venue, r.eventdate.map fun d => (.text (dateText d) : Html)]).filterMap id
    let e :=
      if extra.isEmpty then
        e
      else
        e ++ .text " (" ++ Citation.joinHtml (.text ", ") extra ++ .text ")"
    out := out.push (e, "")
  -- The other contributors.
  let named (phrase : String) (l : NameList) : Option (Html × String) :=
    if l.isEmpty then none else some (.text s!"{phrase} " ++ namesHtml l, "")
  let editorPhrase (role : Option String) := rolePhrase (role.getD "editor")
  out :=
    out ++ (#[
      if editorsLead then none else named (editorPhrase r.editortype) r.editor,
      named (editorPhrase r.editoratype) r.editora,
      named (editorPhrase r.editorbtype) r.editorb,
      named (editorPhrase r.editorctype) r.editorc,
      named "Translated by" r.translator,
      named "With commentary by" r.commentator,
      named "Annotated by" r.annotator,
      named "With an introduction by" r.introduction,
      named "With a foreword by" r.foreword,
      named "With an afterword by" r.afterword,
      r.nameatype.bind fun t => named (rolePhrase t) r.namea,
      r.namebtype.bind fun t => named (rolePhrase t) r.nameb,
      r.namectype.bind fun t => named (rolePhrase t) r.namec
    ]).filterMap id
  -- The edition, volume and series.
  if let some e := r.edition then out := out.push (.text (editionText e), "")
  if r.type != .article then
    match r.volume, r.volumes with
    | some v, some n => out := out.push (.text s!"Volume {v} of {n}", "")
    | some v, none => out := out.push (.text s!"Volume {v}", "")
    | none, some n => out := out.push (.text s!"{n} volumes", "")
    | none, none => pure ()
  let numbered := isNumbered r.type
  if let some s ← text r.series then
    let number := if r.type == .article || numbered then none else r.number
    out := out.push (s ++ (number.map fun n => (.text s!" {n}" : Html)).getD .empty, "")
  -- The kind of a thesis, report or patent, with its number.
  if isThesis r.type || numbered then
    let kind := (← text r.type').getD (.text (defaultKind r.type))
    let number : Html :=
      if numbered then (r.number.map fun n => (.text s!" {n}" : Html)).getD .empty else .empty
    out := out.push (kind ++ number, "")
  else if let some t ← text r.type' then
    out := out.push (t, RefText.plain r.type')
  if let some v ← text r.version then
    out := out.push (.text "Version " ++ v, RefText.plain r.version)
  if let some h ← text r.howpublished then out := out.push (h, RefText.plain r.howpublished)
  unless r.holder.isEmpty do
    out := out.push (.text "Assigned to " ++ namesHtml r.holder, "")
  -- The issuer and the place of publication.
  let issuers :=
    if isThesis r.type || numbered then
      #[r.institution, r.organization, r.publisher]
    else
      #[r.publisher, r.organization, r.institution]
  let issuerList := (issuers.find? (!·.isEmpty)).getD #[]
  let issuer ← listHtml? go issuerList links
  let place ← listHtml? go r.location links
  match place, issuer with
  | some p, some i => out := out.push (p ++ .text ": " ++ i, lastPlain issuerList)
  | some p, none => out := out.push (p, lastPlain r.location)
  | none, some i => out := out.push (i, lastPlain issuerList)
  | none, none => pure ()
  -- The part of a larger work, and the extent.
  if let some c := r.chapter then out := out.push (.text s!"Chapter {c}", "")
  if r.type != .article then
    if let some p := pagesText? r then out := out.push (.text p, p)
    if let some e := r.eid then out := out.push (.text s!"Article {e}", "")
    if let some p := r.pagetotal then out := out.push (.text s!"{p} pages", "")
  if r.date.isSome then
    if let some p := r.pubstate then out := out.push (.text p.text, p.text)
  if let some n ← text r.note then out := out.push (n, RefText.plain r.note)
  if let some a ← text r.addendum then out := out.push (a, RefText.plain r.addendum)
  if let some i := naming <|> (if out.isEmpty then none else some 0) then
    out :=
      out.modify i fun (h, plain) =>
        (.element "span" #[("class", "reference-name opens-details")] h, plain)
  return joinSentences out

/--
The complete details of a work, as labeled values. They name everything that identifies the work,
and end with its identifiers and addresses as links.
-/
def details (go : Doc.Inline g → HtmlT g m Html) (r : Reference)
    : HtmlT g m (Array (String × Html)) := do
  let text (t : RefText.Text) : HtmlT g m (Option Html) := textHtml? go t
  let joined (sep : String) (parts : Array RefText.Text) : HtmlT g m (Option Html) := do
    let hs := (← parts.mapM text).filterMap id
    pure (if hs.isEmpty then none else some (Citation.joinHtml (.text sep) hs))
  let names (one many : String) (l : NameList) : Option (String × Html) :=
    if l.isEmpty then
      none
    else
      some (if l.names.size == 1 && !l.others then one else many, namesHtml l)
  let role (r? : Option String) (one many : String) : String × String :=
    match r? with
    | some r => (r.capitalize, s!"{r.capitalize}s")
    | none => (one, many)
  let typed (r? : Option String) (l : NameList) : Option (String × Html) :=
    let (one, many) := role r? "Editor" "Editors"
    names one many l
  let mut rows : Array (String × Html) := #[]
  rows := rows.push ("Type", (← text r.type').getD (.text r.type.describe))
  rows :=
    rows ++ (#[
      names "Author" "Authors" r.author,
      typed r.editortype r.editor,
      typed r.editoratype r.editora,
      typed r.editorbtype r.editorb,
      typed r.editorctype r.editorc,
      names "Translator" "Translators" r.translator,
      names "Commentator" "Commentators" r.commentator,
      names "Annotator" "Annotators" r.annotator,
      names "Introduction" "Introduction" r.introduction,
      names "Foreword" "Foreword" r.foreword,
      names "Afterword" "Afterword" r.afterword,
      r.nameatype.bind fun t => names t.capitalize t.capitalize r.namea,
      r.namebtype.bind fun t => names t.capitalize t.capitalize r.nameb,
      r.namectype.bind fun t => names t.capitalize t.capitalize r.namec
    ]).filterMap id
  let title ← joined ": " #[r.title, r.subtitle]
  let addon ← text r.titleaddon
  if let some t := title then
    rows := rows.push ("Title", t ++ (addon.map (.text ". " ++ ·)).getD .empty)
  let textRows : Array (String × Option Html) := #[
    ("Journal", ← joined ": " #[r.journal, r.journalsubtitle]),
    ("Issue", ← text r.issuetitle),
    ("In", ← joined ": " #[r.booktitle, r.booksubtitle]),
    ("Main title", ← text r.maintitle)
  ]
  rows := rows ++ textRows.filterMap fun (label, h?) => h?.map (label, ·)
  if let some b := names "Book author" "Book authors" r.bookauthor then rows := rows.push b
  let eventRows : Array (String × Option Html) := #[
    ("Event", ← text r.eventtitle),
    ("Venue", ← text r.venue),
    ("Event date", r.eventdate.map fun d => (.text (dateText d) : Html)),
    ("Series", ← text r.series)
  ]
  rows := rows ++ eventRows.filterMap fun (label, h?) => h?.map (label, ·)
  let plainRows : Array (String × Option String) := #[
    ("Volume", r.volume),
    ("Volumes", r.volumes),
    ("Number", r.number),
    ("Issue number", r.issue),
    ("Part", r.part),
    ("Chapter", r.chapter),
    (
      "Pages",
      if r.pages.isEmpty then
        none
      else
        some (intercalate ", " (r.pages.map (·.text)))
    ),
    ("Article number", r.eid),
    ("Page count", r.pagetotal),
    ("Edition", r.edition.map editionText)
  ]
  rows := rows ++ plainRows.filterMap fun (label, s?) => s?.map (label, .text ·)
  if let some v ← text r.version then rows := rows.push ("Version", v)
  let listRow (one many : String) (ts : Array RefText.Text)
      : HtmlT g m (Option (String × Html)) := do
    pure <| (← listHtml? go ts).map (if ts.size == 1 then one else many, ·)
  rows :=
    rows ++ (#[
      ← listRow "Publisher" "Publishers" r.publisher,
      ← listRow "Institution" "Institutions" r.institution,
      ← listRow "Organization" "Organizations" r.organization,
      ← listRow "Location" "Locations" r.location
    ]).filterMap id
  if let some h := names "Holder" "Holders" r.holder then rows := rows.push h
  let dateRows : Array (String × Option String) := #[
    ("Date", r.date.map dateText),
    ("Original date", r.origdate.map dateText),
    ("Status", r.pubstate.map (·.text))
  ]
  rows := rows ++ dateRows.filterMap fun (label, s?) => s?.map (label, .text ·)
  let noteRows : Array (String × Option Html) := #[
    ("Published", ← text r.howpublished),
    ("Note", ← text r.note),
    ("Addendum", ← text r.addendum)
  ]
  rows := rows ++ noteRows.filterMap fun (label, h?) => h?.map (label, ·)
  -- The identifiers and addresses.
  if let some doi := r.doi then
    rows := rows.push ("DOI", html%{<a href={s!"https://doi.org/{doi}"}>{doi}</a>})
  if let some e := r.eprint then
    let shown : String :=
      match e.primaryClass with
      | some c => s!"{e.id} [{c}]"
      | none => e.id
    let value : Html :=
      match eprintHref? e with
      | some href => html%{<a href={href}>{shown}</a>}
      | none => .text shown
    rows := rows.push (e.archive.getD "Eprint", value)
  if let some isbn := r.isbn then rows := rows.push ("ISBN", .text isbn)
  if let some issn := r.issn then rows := rows.push ("ISSN", .text issn)
  if let some url := r.url then rows := rows.push ("URL", html%{<a href={url}>{url}</a>})
  if let some d := r.urldate then rows := rows.push ("Accessed", .text (dateText d))
  return rows

/--
Renders the full bibliography entry of a work.

With {name}`popoverId?`, the entry is a button that opens a popover with the work's complete
details, whose identifier is the given one. The {name}`yearSuffix` follows the year. Text, code
and math are rendered by {name}`go`, so the genre decides how math looks.
-/
def toHtml
    (go : Doc.Inline g → HtmlT g m Html) (r : Reference)
    (yearSuffix : String := "") (popoverId? : Option String := none)
    : HtmlT g m Html := do
  match popoverId? with
  | none => return html%{<span class="citation">{← entryHtml go r yearSuffix}</span>}
  | some id =>
    -- A button can't contain links, so the entry's text has none. The details have the links.
    let entry ← entryHtml go r yearSuffix (links := false)
    let rows ← details go r
    let anchor := s!"--{id}"
    let button : Html :=
      .element "button"
        #[
          ("type", "button"), ("class", "reference-entry"),
          ("popovertarget", id), ("style", s!"anchor-name: {anchor}")
        ]
        entry
    let values :=
      rows.map fun (label, value) =>
        html%{<span class="label">{label}</span><span class="value">{value}</span>}
    let popover : Html :=
      .element "span"
        #[
          ("id", id), ("class", "reference-details"),
          ("popover", "auto"), ("style", s!"position-anchor: {anchor}")
        ]
        (.seq values)
    return html%{<span class="citation">{button}{popover}</span>}

end

end Reference
