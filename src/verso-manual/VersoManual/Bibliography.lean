/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Lean.Data.Json
public import Lean.Elab.InfoTree.Types

public import Verso.Output.Html
public import Verso.Output.TeX
public import MultiVerso.Path
public import MultiVerso.Slug
public import VersoManual.Basic
public import VersoManual.Marginalia
public meta import Verso.Doc.Elab.Monad
public import VersoStem.BibTeX
public import VersoStem.Citation

public section

set_option linter.deprecated false

open Lean Elab
open Verso Doc Elab Html
open Verso.Multi
open Verso.Output Html
open Verso.Genre Manual
open Verso.Stem
open Verso.ArgParse


namespace Verso.Genre.Manual.Bibliography

inductive Style where
  | textual
  | parenthetical
  | here
deriving ToJson, FromJson, Repr

inductive Month where
  | january | february | march | april
  | may | june | july | august
  | september | october | november | december
deriving ToJson, FromJson, DecidableEq, Ord, Repr

@[deprecated "Write a `Verso.Stem.Reference` and cite it with the citation roles" (since := "2026-12-21")]
structure InProceedings where
  title : Doc.Inline Manual
  authors : Array (Doc.Inline Manual)
  year : Int
  booktitle : Doc.Inline Manual
  editors : Option (Array (Doc.Inline Manual)) := none
  series : Option (Doc.Inline Manual) := none
  url : Option String := none
deriving ToJson, FromJson, BEq, Hashable, Ord

@[deprecated "Write a `Verso.Stem.Reference` and cite it with the citation roles" (since := "2026-12-21")]
structure Thesis where
  title : Doc.Inline Manual
  author : Doc.Inline Manual
  year : Int
  university : Doc.Inline Manual
  degree : Doc.Inline Manual
  url : Option String := none
deriving ToJson, FromJson, BEq, Hashable, Ord

@[deprecated "Write a `Verso.Stem.Reference` and cite it with the citation roles" (since := "2026-12-21")]
structure ArXiv where
  title : Doc.Inline Manual
  authors : Array (Doc.Inline Manual)
  year : Int
  id : String
deriving ToJson, FromJson, BEq, Hashable, Ord

section
attribute [local instance] lexOrd

@[deprecated "Write a `Verso.Stem.Reference` and cite it with the citation roles" (since := "2026-12-21")]
structure Article where
  title : Doc.Inline Manual
  authors : Array (Doc.Inline Manual)
  journal : Doc.Inline Manual
  year : Int
  month : Option (Doc.Inline Manual)
  volume : Doc.Inline Manual
  number : Doc.Inline Manual
  pages : Option (Nat × Nat) := none
  url : Option String := none
deriving ToJson, FromJson, BEq, Hashable, Ord
end

@[deprecated "Write a `Verso.Stem.Reference` and cite it with the citation roles" (since := "2026-12-21")]
inductive Citable where
  | inProceedings : InProceedings → Citable
  | thesis : Thesis → Citable
  | arXiv : ArXiv → Citable
  | article : Article → Citable
deriving ToJson, FromJson, BEq, Hashable, Ord

instance : Coe InProceedings Citable where
  coe := .inProceedings

instance : Coe Thesis Citable where
  coe := .thesis

instance : Coe ArXiv Citable where
  coe := .arXiv

instance : Coe Article Citable where
  coe := .article

def Citable.authors : Citable → Array (Doc.Inline Manual)
  | .inProceedings p | .arXiv p | .article p => p.authors
  | .thesis p => #[p.author]

def Citable.title : Citable → Doc.Inline Manual
  | .inProceedings p | .arXiv p | .thesis p | .article p => p.title

def Citable.year : Citable → Int
  | .inProceedings p | .arXiv p | .thesis p | .article p => p.year

def Citable.url : Citable → Option String
  | .inProceedings p => p.url
  | .thesis p => p.url
  | .arXiv p => some s!"https://arxiv.org/abs/{p.id}"
  | .article p => p.url

private def slugString : Doc.Inline Manual → String
  | .text s | .code s | .math _ s => s
  | .bold i | .emph i | .concat i | .other _ i | .link i _ =>
    i.attach.map (fun ⟨x, _⟩ => slugString x) |>.foldr (init := "") (· ++ ·)
  | .linebreak .. | .image .. | .footnote .. => ""


def Citable.tag (c : Citable) : Slug :=
  c.authors.map (slugString) |>.foldr (init := s!"-{c.year}") (· ++ ·) |> .ofString

private def Citable.idHint (c : Citable) : String := s!"--citation-{c.tag}"

def Citable.sortKey (c : Citable) := c.authors.map slugString |>.foldr (init := s!" {c.year}") (· ++ ", " ++ ·)

/--
Returns a human-readable formatted list of authors in HTML, panics if the array is empty.
-/
private def andList (xs : Array Html) : Html :=
  if h : xs.size = 0 then panic! "tried to construct empty list of authors"
  else if h : xs.size = 1 then xs[0]
  else if h : xs.size = 2 then xs[0] ++ " and " ++ xs[1]
  else
    open Html in
    (xs.extract 0 (xs.size - 1)).foldr (init := html%{ and {xs.back}}) (· ++ ", " ++ ·)

/--
Returns a human-readable formatted list of authors in TeX, panics if the array is empty.
-/
private def andListTeX (xs : Array TeX) : TeX :=
  if h : xs.size = 0 then panic! "tried to construct empty list of authors"
  else if h : xs.size = 1 then xs[0]
  else if h : xs.size = 2 then xs[0] ++ " and " ++ xs[1]
  else
    open TeX in
    (xs.extract 0 (xs.size - 1)).foldr (init := \TeX{" and " \Lean{xs.back} }) (· ++ ", " ++ ·)

partial def Bibliography.lastName (inl : Doc.Inline Manual) : Doc.Inline Manual :=
  let ws := words inl
  if _ : ws.size = 0 then inl
  else if _ : ws.size = 1 then ws[0]
  else Id.run do
    let mut lst := #[ws.back!]
    let mut rest := ws.pop
    while rest.back?.isSome do
      let w := rest.back!
      rest := rest.pop
      if parts.contains w then
        lst := lst.push (.text " ") -- Non-breaking space is important so as to not split names
        lst := lst.push w
        continue
      else
        break
    return .concat lst.reverse

where
  parts : List (Doc.Inline Manual) := ["de", "van", "la"].map .text

  words : Doc.Inline Manual → Array (Doc.Inline Manual)
  | .text str => str.splitOn " " |>.filter (· ≠ "") |>.toArray |>.map (.text)
  | .concat xs => xs.map words |>.foldl (init := #[]) (· ++ ·)
  | .linebreak .. => #[]
  | other => #[other]

def Citable.bibHtml [Monad m]
    (go : Doc.Inline Genre.Manual → HtmlT Manual m Html) (c : Citable) : HtmlT Manual m Html :=   wrap <$> open Html in do
  match c with
  | .inProceedings p =>
    let authors ← andList <$> p.authors.mapM go
    return html%{{authors}, {toString p.year}. { link html%{“{← go p.title}”} }. In <em>{← go p.booktitle}.</em>{(← p.series.mapM go).map (html%{ ({·})}) |>.getD .empty}}
  | .article p =>
    let authors ← andList <$> p.authors.mapM go
    let journalDot := if (slugString p.journal).endsWith "." then "" else "."
    let numberInl ← go p.number
    let numberHtml : Html := if (slugString p.number).isEmpty then .empty
                              else html%{({numberInl})}
    let pagesHtml : Html := p.pages.map (fun (x, y) => html%{, pp. {toString x}–{toString y}})
                             |>.getD .empty
    return html%{{authors} ({(← p.month.mapM go).map (· ++ .text " ") |>.getD .empty}{toString p.year}). { link html%{“{← go p.title}”} }. <em>{← go p.journal}{journalDot}</em> <strong>{← go p.volume}</strong>{numberHtml}{pagesHtml}.}
  | .thesis p =>
    return html%{{← go p.author}{s!", {p.year}. "}<em>{link (← go p.title)}</em>. {← go p.degree}, {← go p.university}}
  | .arXiv p =>
    let authors ← andList <$> p.authors.mapM go
    return html%{{authors}{s!", {p.year}. "}{ link html%{“{← go p.title}”} }. arXiv:{p.id}}
where
  wrap (content : Html) : Html := html%{<span class="citation">{content}</span>}
  link (title : Html) : Html :=
    match c.url with
    | none => title
    | some u => html%{<a href={u}>{title}</a>}

open Verso.Doc.TeX in
open Verso.Output.TeX in
def Citable.bibTeX (go : Doc.Inline Genre.Manual → TeXT Manual (BuildLogT IO) TeX) (c : Citable) : TeXT Manual (BuildLogT IO) TeX :=   wrap <$> open TeX in do
  match c with
  | .inProceedings p =>
    let authors ← andListTeX <$> p.authors.mapM go
    return \TeX{
       \Lean{authors}  ", "
       \Lean{toString p.year} ". "
       \Lean{ link \TeX{ "``" \Lean{← go p.title} "''" } } ". In "
       \emph{ \Lean{ ← go p.booktitle } "." }
       \Lean{ (← p.series.mapM go).map (fun x => \TeX{" (" \Lean{x} ") "}) |>.getD .empty  }
     }
  | .article p =>
    let authors ← andListTeX <$> p.authors.mapM go
    let journalDot := if (slugString p.journal).endsWith "." then "" else "."
    let numberInl ← go p.number
    let numberTeX : TeX := if (slugString p.number).isEmpty then .empty
                            else \TeX{"(" \Lean{numberInl} ")"}
    let pagesTeX : TeX := p.pages.map (fun (x, y) => \TeX{", pp." ~ \Lean{toString x} "--" \Lean{toString y} })
                           |>.getD .empty
    return \TeX{
       \Lean{authors}  " ("
       \Lean{ (← p.month.mapM go).map (fun x => \TeX{\Lean{x} " "}) |>.getD .empty  }
       \Lean{toString p.year} "). "
       \Lean{ link \TeX{ "``" \Lean{← go p.title} "''" } } ". "
       \emph{ \Lean{ ← go p.journal } \Lean{journalDot} }
       ~ \textbf{ \Lean{ ← go p.volume } }
       \Lean{numberTeX}
       \Lean{pagesTeX}
       "."
     }
  | .thesis p =>
    return \TeX{
       \Lean{← go p.author}  ", "
       \Lean{toString p.year} ". "
       \emph{ \Lean{ ← go p.title } } ". "
       \Lean{← go p.degree} ", "
       \Lean{← go p.university}
     }
  | .arXiv p =>
    let authors ← andListTeX <$> p.authors.mapM go
    return \TeX{
       \Lean{authors}  ", "
       \Lean{toString p.year} ". "
       \Lean{ link \TeX{ "``" \Lean{← go p.title} "''" } } ". arXiv:"
       \Lean{p.id}
     }
where
  wrap (content : TeX) : TeX := content
  link (title : TeX) : TeX :=
    match c.url with
    | none => title
    | some u => makeLink u title

@[deprecated "Cite with the `citet`, `citep` and `citehere` roles" (since := "2026-12-21")]
def Citable.inlineHtml [Monad m]
    (go : Doc.Inline Genre.Manual → HtmlT Manual m Html)
    (baseId : String)
    (ps : List Citable)
    (fmt : Style) :
    HtmlT Manual m Html := open Html in do
  match fmt with
  | .textual =>
    let out : Array Html ← ps.toArray.mapIdxM fun i p => do
      let m ← p.bibHtml go
      pure <| html%{{← authorHtml p}{s!" ({p.year})"}} ++ Marginalia.html m s!"{baseId}-{i}"
    pure <| andList out
  | .parenthetical =>
    let out : Array Html ← ps.toArray.mapIdxM fun i p => do
      let m ← p.bibHtml go
      pure <| html%{ ({← authorHtml p}{s!", {p.year})"}} ++ Marginalia.html m s!"{baseId}-{i}"
    pure <| andList out
  | .here => do
    pure <| andList (← ps.toArray.mapM (·.bibHtml go))
where
  authorHtml p := open Html in do
    if p.authors.size = 0 then
      pure .empty
    else if h : p.authors.size = 1 then
      go <| Bibliography.lastName p.authors[0]
    else if h : p.authors.size > 3 then
      (· ++ html%{ <em>et al.</em>}) <$> go (Bibliography.lastName p.authors[0])
    else andList <$> p.authors.mapM (go ∘ Bibliography.lastName)

open Verso.Doc.TeX in
@[deprecated "Cite with the `citet`, `citep` and `citehere` roles" (since := "2026-12-21")]
def Citable.inlineTeX
    (go : Doc.Inline Genre.Manual → TeXT Manual (BuildLogT IO) Output.TeX)
    (ps : List Citable)
    (fmt : Style) :
    TeXT Manual (BuildLogT IO) TeX := open TeX in do
  match fmt with
  | .textual =>
    let out : Array TeX ← ps.toArray.mapM fun p => do
      let m ← p.bibTeX go
      pure <| \TeX{
        \Lean{ ← authorTeX p} " "
        \Lean{toString p.year}
        \Lean{Marginalia.TeX m}
      }
    pure <| andListTeX out
  | .parenthetical =>
    let out : Array TeX ← ps.toArray.mapM fun p => do
      let m ← p.bibTeX go
      pure <| \TeX{
        "(" \Lean{ ← authorTeX p} ", "
        \Lean{toString p.year} ") "
        \Lean{Marginalia.TeX m}
      }
    pure <| andListTeX out
  | .here => do
    pure <| andListTeX (← ps.toArray.mapM (·.bibTeX go))
where
  authorTeX p := open TeX in do
    if p.authors.size = 0 then
      pure .empty
    else if h : p.authors.size = 1 then
      go <| Bibliography.lastName p.authors[0]
    else if h : p.authors.size > 3 then
      (· ++ \TeX{" " \emph{"et al."} }) <$> go (Bibliography.lastName p.authors[0])
    else andListTeX <$> p.authors.mapM (go ∘ Bibliography.lastName)

@[implicit_reducible]
private def arrayOrd (ord : Ord α) : Ord (Array α) := inferInstance

private partial def cmpCite : Json → Json → Ordering
  | .null, .null => .eq
  | .null, _ => .lt
  | _, .null => .gt
  | .str s1, .str s2 => Ord.compare s1 s2
  | .str _, _ => .lt
  | _, .str _ => .gt
  | .num n1, .num n2 => Ord.compare n1 n2
  | .num _, _ => .lt
  | _, .num _ => .gt
  | .bool b1, .bool b2 => Ord.compare b1 b2
  | .bool _, _ => .lt
  | _, .bool _ => .gt
  | .arr a1, .arr a2 =>
    arrayOrd ⟨cmpCite⟩ |>.compare a1 a2
  | .arr _, _ => .lt
  | _, .arr _ => .gt
  | .obj o1, .obj o2 =>
    let inst1 : Ord String := inferInstance
    let inst2 : Ord Json := ⟨cmpCite⟩
    let inst : Ord (String × Json) := Ord.lex inst1 inst2
    let a1 := o1.toArray.map (fun x => (x.1, x.2)) |>.qsort (inst.compare · · == .lt)
    let a2 := o2.toArray.map (fun x => (x.1, x.2)) |>.qsort (inst.compare · · == .lt)
    (arrayOrd inst).compare a1 a2


inline_extension Inline.cite (citations : List Citable) (style : Style := .parenthetical) where
   -- The nested bit here _should_ be a no-op, but it's to avoid deserialization overhead during the traverse pass
  data := ToJson.toJson (ToJson.toJson citations, style)
  traverse id data _ := do
    match FromJson.fromJson? data with
    | .error e => reportError s!"Failed to deserialize citation: {e}"; return none
    | .ok (v : Json × Style) =>
      let cited : Option (Except String (Array Json)) := (← get).get? `Manual.Bibliography
      match cited with
      | .none =>
        modify (·.set `Manual.Bibliography (Json.arr #[v.1]))
      | .some (.error e) => reportError e
      | .some (.ok citedSet) =>
        if citedSet.binSearchContains v.1 (cmpCite · · == .lt) then pure ()
        else modify (·.set `Manual.Bibliography <| citedSet.binInsert (cmpCite · · == .lt) v.1)
      if (← get).externalTags[id]?.isNone then
        let path ← (·.path) <$> read
        match FromJson.fromJson? v.1 with
        | .error e => reportError s!"Failed to deserialize citation: {e}"
        | .ok (first :: _ : List Citable) =>
          let _ ← externalTag id path first.idHint
        | .ok ([] : List Citable) =>
          let _ ← externalTag id path "--citation"
      pure none -- TODO disambiguate years
  toTeX :=
    open Verso.Output.TeX in
    some <| fun go _ data _content => do -- TODO repurpose "content" for e.g. "page 5"
      match FromJson.fromJson? data with
      | .error e => reportError s!"Failed to deserialize citation/style: {e}"; return .empty
      | .ok (v : Json × Style) =>
        match FromJson.fromJson? v.1 with
        | .error e => reportError s!"Failed to deserialize citation: {e}"; return .empty
        | .ok (v' : List Citable) =>
          Citable.inlineTeX go v' v.2
  extraCss := [Marginalia.css]
  extraJs := [Marginalia.js]
  toHtml :=
    open Verso.Output.Html Doc.Html.HtmlT in
    some <| fun go id data _content => do -- TODO repurpose "content" for e.g. "page 5"
      match FromJson.fromJson? data with
      | .error e => reportError s!"Failed to deserialize citation/style: {e}"; return .empty
      | .ok (v : Json × Style) =>
        match FromJson.fromJson? v.1 with
        | .error e => reportError s!"Failed to deserialize citation: {e}"; return .empty
        | .ok (v' : List Citable) => do
          let some link := (← state).externalTags[id]?
            | panic! s!"Untagged citation with data {data}"
          Citable.inlineHtml go link.htmlId.toString v' v.2

attribute [deprecated "Cite with the `citet`, `citep` and `citehere` roles" (since := "2026-12-21")] Inline.cite


/--
Converts a {name}`Citable`'s field to reference text.

Footnotes and images are dropped and other elements are replaced by their contents. Each of these
losses produces a message that explains it.
-/
private partial def citableText (field : String) (inl : Doc.Inline Manual) :
    RefText.Text × Array String :=
  match inl with
  | .text s => (.text s, #[])
  | .code s => (.code s, #[])
  | .math m s => (.math m s, #[])
  | .emph xs => let (xs, ps) := many xs; (.emph xs, ps)
  | .bold xs => let (xs, ps) := many xs; (.bold xs, ps)
  | .concat xs => let (xs, ps) := many xs; (.concat xs, ps)
  | .link xs url => let (xs, ps) := many xs; (.link xs url, ps)
  | .linebreak s => (.text s, #[])
  | .footnote .. => (.empty, #[s!"the field `{field}` contains a footnote"])
  | .image .. => (.empty, #[s!"the field `{field}` contains an image"])
  | .other i xs =>
    let (xs, ps) := many xs
    (.concat xs, ps.push s!"the field `{field}` contains the element `{i.name}`")
where
  many (xs : Array (Doc.Inline Manual)) : Array RefText.Text × Array String :=
    xs.foldl (init := (#[], #[])) fun (out, ps) x =>
      let (x, ps') := citableText field x
      (out.push x, ps ++ ps')

/--
Converts a {name}`Citable`'s field to plain text.

The messages explain the content that the conversion lost.
-/
private def citablePlain (field : String) (inl : Doc.Inline Manual) : String × Array String :=
  let (content, problems) := citableText field inl
  (RefText.plain content, problems)

/--
The number of a month, given as a number, an English name, or a three-letter abbreviation, in any
case.
-/
private def monthNumber? (s : String) : Option Nat :=
  let s := s.trimAscii.copy.toLower
  match s with
  | "january" | "jan" => some 1
  | "february" | "feb" => some 2
  | "march" | "mar" => some 3
  | "april" | "apr" => some 4
  | "may" => some 5
  | "june" | "jun" => some 6
  | "july" | "jul" => some 7
  | "august" | "aug" => some 8
  | "september" | "sep" => some 9
  | "october" | "oct" => some 10
  | "november" | "nov" => some 11
  | "december" | "dec" => some 12
  | _ => s.toNat?

/--
Splits the text of a {name}`Citable`'s author into the parts of a name.

The family name is the last word, as in {name}`Bibliography.lastName`. The words {lit}`de`,
{lit}`van` and {lit}`la` in front of it are a particle that stays with it, and the words before
them are the given names.
-/
private def citableNameParts (display : String) : Author.Name.Parts :=
  let words := ((display.split ' ').filter (!·.isEmpty)).toArray.map (·.copy)
  match words.back? with
  | none => {}
  | some family =>
    let before := words.pop
    let particleCount := (before.reverse.takeWhile (#["de", "van", "la"].contains ·)).size
    let given := Verso.Strings.intercalate " " (before.extract 0 (before.size - particleCount))
    let particle :=
      Verso.Strings.intercalate " " (before.extract (before.size - particleCount) before.size)
    {
      family := some family
      given := if given.isEmpty then none else some given
      nonDroppingParticle := if particle.isEmpty then none else some particle
    }

/-- Converts a {name}`Citable` to a {name}`Stem.Reference` and the problems of the conversion. -/
def Citable.toReferenceAndProblems (c : Citable) : Stem.Reference × Array String := Id.run do
  let mut problems := #[]
  let text (field : String) (inl : Doc.Inline Manual) : RefText.Text × Array String :=
    let (t, ps) := citableText field inl
    (RefText.normalize t, ps)
  -- A name's display text is the text as written, and its parts are guessed from that text.
  let names (field : String) (inls : Array (Doc.Inline Manual))
      : Stem.Reference.NameList × Array String :=
    inls.foldl (init := ({}, #[])) fun (list, ps) inl =>
      let (display, ps') := citablePlain field inl
      let name : Author.Name := { display, parts := some (citableNameParts display) }
      ({ list with names := list.names.push name }, ps ++ ps')
  let (title, ps) := text "title" c.title
  problems := problems ++ ps
  let (author, ps) := names "author" c.authors
  problems := problems ++ ps
  let base : Stem.Reference := {
    title
    author
    date := some { start := { year := c.year } }
    url := c.url
  }
  match c with
  | .inProceedings p =>
    let (booktitle, ps) := text "booktitle" p.booktitle
    problems := problems ++ ps
    let (series, ps) := (p.series.map (text "series")).getD (.empty, #[])
    problems := problems ++ ps
    let (editor, ps) := (p.editors.map (names "editor")).getD ({}, #[])
    problems := problems ++ ps
    return (
      { base with type := .inproceedings, booktitle := booktitle, series := series, editor },
      problems
    )
  | .thesis p =>
    let (institution, ps) := text "university" p.university
    problems := problems ++ ps
    let (degree, ps) := text "degree" p.degree
    problems := problems ++ ps
    return ({ base with type := .thesis, institution := #[institution], type' := degree }, problems)
  | .arXiv p =>
    return (
      {
        base with
        type := .online
        url := none
        eprint := some { id := p.id, archive := some "arXiv" }
      },
      problems
    )
  | .article p =>
    let (journal, ps) := text "journal" p.journal
    problems := problems ++ ps
    let (month, ps) := (p.month.map (citablePlain "month")).getD ("", #[])
    problems := problems ++ ps
    let month := monthNumber? month
    let (volume, ps) := citablePlain "volume" p.volume
    problems := problems ++ ps
    let (number, ps) := citablePlain "number" p.number
    problems := problems ++ ps
    let pages :=
      (p.pages.map fun (a, b) => #[{ start := toString a, stop := some (toString b) }]) |>.getD #[]
    return (
      {
        base with
        type := .article
        journal := journal
        pages := pages
        volume := if volume.isEmpty then none else some volume
        number := if number.isEmpty then none else some number
        date := some { start := { year := c.year, month } }
      },
      problems
    )

instance : Stem.Citation.ToReference Citable where
  toReference c := c.toReferenceAndProblems.1
  problems c := c.toReferenceAndProblems.2

instance : Stem.Citation.ToReference InProceedings where
  toReference c := (Citable.inProceedings c).toReferenceAndProblems.1
  problems c := (Citable.inProceedings c).toReferenceAndProblems.2

instance : Stem.Citation.ToReference Thesis where
  toReference c := (Citable.thesis c).toReferenceAndProblems.1
  problems c := (Citable.thesis c).toReferenceAndProblems.2

instance : Stem.Citation.ToReference ArXiv where
  toReference c := (Citable.arXiv c).toReferenceAndProblems.1
  problems c := (Citable.arXiv c).toReferenceAndProblems.2

instance : Stem.Citation.ToReference Article where
  toReference c := (Citable.article c).toReferenceAndProblems.1
  problems c := (Citable.article c).toReferenceAndProblems.2

/--
How the manual genre renders citations.

The manual's preamble redefines {lit}`\href` to make footnotes, so citations and the bibliography
get the original {lit}`\href` back. In HTML, each in-text citation shows the full entries in margin
notes.
-/
def renderer : Stem.Citation.Renderer where
  tex? := some { Stem.Citation.TeXRenderer.biblatex with
    preamble := Stem.Citation.TeXRenderer.biblatex.preamble ++
      ["\\AtEveryCite{\\let\\href\\oldhref}", "\\AtBeginBibliography{\\let\\href\\oldhref}"] }
  html? := some { marginNotes := true }

/-- Citations in manuals use the manual's renderer. -/
@[inline_extension Stem.Inline.cite (genre := Manual)]
def citeDescr : InlineDescr := Stem.Citation.citeDescr renderer

/-- Bibliographies in manuals use the manual's renderer. -/
@[block_extension Stem.Block.bibliography (genre := Manual)]
def bibliographyDescr : BlockDescr := Stem.Citation.bibliographyDescr renderer

end Bibliography

export Verso.Genre.Manual.Bibliography (InProceedings Thesis ArXiv Article)

export Verso.Stem (citep citet citehere)
