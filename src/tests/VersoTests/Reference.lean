/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.BibTeX
public import VersoStem.Reference
import Verso.Doc.Concrete.InlineString
import Errata

open Verso.Stem Verso.Stem.BibTeX Verso.Stem.Reference Errata

/-!
Tests the reference model, reading BibTeX entries as references, and writing references back.
-/

/-- The fixture, relative to the root of the repository. -/
def trickyBibFile : System.FilePath := "src" / "tests" / "bibtex" / "tricky.bib"

/-- Reads one database file and its entries as references. -/
def importFile (name contents : String) : Array ImportedEntry :=
  (Database.ofFiles #[(name, contents)]).1.references

/-- The imported entry with a key. -/
def entryOf (entries : Array ImportedEntry) (key : String) : Option ImportedEntry :=
  entries.find? (·.key == key)

/-- The display forms of the authors of a reference. -/
def authorNames (r : Reference) : Array String := r.author.names.map (·.display)

/-- Entries of the tricky fixture read as references. -/
@[test]
def referenceImport : Test := do
  let (db, _) ← Database.load #[trickyBibFile]
  let entries := db.references

  let some knuth := entryOf entries "Knuth:1984" | fail "Knuth:1984 not found"
  assertBEq #[] knuth.errors
  assertBEq EntryType.article knuth.reference.type
  assertBEq #["Donald E. Knuth"] (authorNames knuth.reference)
  assertBEq (some "Knuth") (knuth.reference.author.names[0]?.bind (·.parts) |>.bind (·.family))
  assertBEq (RefText.text "Literate Programming") knuth.reference.title
  assertBEq (RefText.text "The Computer Journal") knuth.reference.journal
  assertBEq (some { start := { year := 1984, month := some 5 } }) knuth.reference.date
  assertBEq #[{ start := "97", stop := some "111" }] knuth.reference.pages

  let some book := entryOf entries "paren-key}x" | fail "paren-key}x not found"
  assertBEq #[] book.errors
  let some deLa := book.reference.author.names[0]?.bind (·.parts) | fail "no author parts"
  assertBEq (some "de la") deLa.nonDroppingParticle
  assertBEq (some "Vallée Poussin") deLa.family
  assertBEq (some "Charles Louis Xavier Joseph") deLa.given
  assertBEq #[RefText.text "Second Press"] book.reference.publisher
  assertBEq
    (.concat #[.text "A “quoted” title with ", .other .nocase #[.text "\""], .text "braced",
      .other .nocase #[.text "\""], .text " quotes"])
    book.reference.title

  -- The month of the proceedings isn't a month, so the entry and the one that inherits from it
  -- have errors.
  let some parent := entryOf entries "Parent" | fail "Parent not found"
  assertBEq 1 parent.errors.size
  assertTrue (parent.errors.all (·.startsWith "The field `month`"))

  let some accents := entryOf entries "accents" | fail "accents not found"
  assertBEq #[] accents.errors
  assertBEq #["François Viète", "Paul Erdős", "Kurt Gödel", "Øystein Ore", "Józef Straße",
    "Karel Čapek"] (authorNames accents.reference)
  assertBEq
    (.concat #[.text "Étude sur l’œuvre: naïve ", .emph #[.text "and"], .text " ",
      .emph #[.text "emphasized"], .text ", ", .math .inline "\\alpha \\le \\beta"])
    accents.reference.title
  assertBEq (.link #[.code "https://example.org/~user"] "https://example.org/~user")
    accents.reference.howpublished

  let some unicode := entryOf entries "unicode" | fail "unicode not found"
  let particles := unicode.reference.author.names.map fun n =>
    n.parts.bind (·.nonDroppingParticle)
  assertBEq #[none, some "της", some "de"] particles

/-- TeX that isn't understood is an error, except in fields that the model doesn't name. -/
@[test]
def referenceStrictness : Test := do
  let entries := importFile "strict.bib" r#"
@preamble{ "\newcommand{\Pkg}[1]{\textsf{#1}} \providecommand{\url}[1]{\texttt{#1}}" }
@misc{unknown, title = {Uses \frobnicate{x}}, year = 2001}
@misc{macro, title = {The \Pkg{Verso} system}, url = {\url{https://x.org/a_b}}, year = 2002}
@misc{gnarly, title = {Fine}, abstract = {Uses \weird{x}}, year = 2003}
@misc{forthcoming, author = {A. Writer}, title = {Soon}, year = {to appear}}
@misc{logo, title = {The {\LaTeX} and \TeX{} book}, year = 2004}
"#
  let some unknown := entryOf entries "unknown" | fail "unknown not found"
  assertBEq #["The field `title`: the TeX command `\\frobnicate` isn't known"] unknown.errors
  -- The entry keeps the part of the field that was understood, and the error has its position.
  assertBEq "Uses x" (RefText.plain unknown.reference.title)
  let expected : ImportError := {
    file := "strict.bib", line := 3, column := 15, key := "unknown", field := "title",
    message := "the TeX command `\\frobnicate` isn't known" }
  assertBEq #[expected] unknown.reference.importErrors
  -- A field that couldn't be read completely is exported as the part that was understood.
  assertContains "title = {Uses {x}}" (unknown.reference.toBibTeX "unknown")
  let some m := entryOf entries "macro" | fail "macro not found"
  assertBEq #[] m.errors
  assertBEq (RefText.text "The Verso system") m.reference.title
  assertBEq (some "https://x.org/a_b") m.reference.url
  let some g := entryOf entries "gnarly" | fail "gnarly not found"
  assertBEq #[] g.errors
  assertBEq #[("abstract", "Uses x")] (g.reference.fields.map fun (n, t) => (n, RefText.plain t))
  assertTrue (g.warnings.any (·.startsWith "The field `abstract` keeps only the part that is understood"))
  let some f := entryOf entries "forthcoming" | fail "forthcoming not found"
  assertBEq (some .forthcoming) f.reference.pubstate
  assertBEq none f.reference.date
  assertBEq #[] f.warnings
  let some logo := entryOf entries "logo" | fail "logo not found"
  assertBEq
    (.concat #[.text "The ", .other .nocase #[.text "LaTeX"], .text " and ",
      .other .nocase #[.text "TeX"], .text " book"])
    (RefText.normalize logo.reference.title)

/-- Writing a reference as BibTeX and reading it again gives the same reference. -/
@[test]
def referenceRoundTrip : Test := do
  let (db, _) ← Database.load #[trickyBibFile]
  for entry in db.references do
    unless entry.errors.isEmpty do continue
    let variants : List (ExportOptions × String) :=
      [({ dialect := .biblatex }, "biblatex"), ({ dialect := .bibtex, ascii := true }, "BibTeX with ASCII")]
    for (options, what) in variants do
      let source := entry.reference.toBibTeX entry.key options
      let some again := entryOf (importFile "written.bib" source) entry.key
        | fail s!"{entry.key} wasn't read back from {what}" (detail? := some source)
      unless again.reference == entry.reference do
        fail s!"{entry.key} changed in a round trip through {what}"
          (detail? := some s!"{source}\n{repr entry.reference}\n{repr again.reference}")

/-- A person's name with the given parts. -/
def personName (particle givenName : Option String) (family : String) : Author.Name where
  display := " ".intercalate ([givenName, particle, some family].filterMap id)
  parts := some { family := some family, given := givenName, nonDroppingParticle := particle }

/--
Names keep their parts in a round trip through BibTeX: a particle that starts in upper case stays a
particle, and a single name with accents stays a person's name.
-/
@[test]
def referenceNameRoundTrip : Test := do
  let names := [
    personName (some "Van") (some "Ján") "ďurovič", personName (some "Van") none "ďurovič",
    personName (some "Van") (some "Jan") "Durovic", personName (some "Van") none "Durovic",
    personName (some "Van der") none "Berg", personName (some "van") none "ďurovič",
    personName none (some "Ján") "ďurovič", personName none none "ďurovič",
    personName none none "durovic"
  ]
  for name in names do
    for ascii in [false, true] do
      let source := ({ type := .misc, author := #[name] : Reference }).toBibTeX "name" { ascii }
      let some again := entryOf (importFile "written.bib" source) "name"
        | fail s!"{name.display} wasn't read back" (detail? := some source)
      unless again.reference.author.names == #[name] do
        fail s!"{name.display} changed in a round trip with ascii := {ascii}"
          (detail? := some s!"{source}\n{repr again.reference.author.names}")

/-- A reference that is written in Lean. -/
def leanReference : Reference where
  type := .article
  author := "Knuth, Donald E. and Leslie Lamport"
  title := inlines!"Literate *programming*"
  date := 1984
  pages := "97--111"

/-- References written in Lean read their names with BibTeX's rules and are checked by type. -/
@[test]
def referenceInLean : Test := do
  assertBEq #["Donald E. Knuth", "Leslie Lamport"] (authorNames leanReference)
  assertBEq #["journal"] leanReference.missingFields
  assertBEq #[{ start := "97", stop := some "111" }] leanReference.pages
  assertBEq (.concat #[.text "Literate ", .bold #[.text "programming"]])
    (RefText.normalize leanReference.title)
  assertBEq #["The field `title` contains an image"]
    ({ leanReference with title := .image "x" "x.png" }).textProblems

/--
A paper without a title doesn't take the title of the proceedings that it cites as its parent, and
an error in the parent's title is reported at the parent's field.
-/
@[test]
def crossrefTitles : Test := do
  let entries := importFile "crossref.bib" "
@inproceedings{untitled, author = {A. Writer}, crossref = {conf}}
@proceedings{conf, title = {Proceedings of \\bad{X}}, year = 2020}
"
  let some untitled := entryOf entries "untitled" | fail "untitled not found"
  assertBEq "" (RefText.plain untitled.reference.title)
  assertBEq "Proceedings of X" (RefText.plain untitled.reference.booktitle)
  assertTrue (untitled.warnings.contains "The entry lacks its title")
    s!"the warnings are {untitled.warnings}"
  assertBEq #[("booktitle", 3, 19)]
    (untitled.reference.importErrors.map fun e => (e.field, e.line, e.column))

/--
A field that can't be read completely keeps its braces and escaped characters, so the part that is
understood keeps its text and its grouping.
-/
@[test]
def partialFieldsKeepStructure : Test := do
  let entries := importFile "partial.bib" "
@misc{partial, title = {\\bad{Costs} \\$10 per month},
  author = {{Research and Development} and Doe, \\bad{John}}, year = 2020}
"
  let some e := entryOf entries "partial" | fail "partial not found"
  assertBEq "Costs $10 per month" (RefText.plain e.reference.title)
  assertBEq #["Research and Development", "John Doe"] (authorNames e.reference)

/-- A day must be a day of a month. -/
@[test]
def dayBounds : Test := do
  let entries := importFile "day.bib" "@misc{day, title = {T}, year = 2025, month = may, day = 72}"
  let some e := entryOf entries "day" | fail "day not found"
  assertBEq #["The field `day`: `72` isn't a day of a month"] e.errors

/-- A database with identifiers, private fields and a crossref, as reference managers write them. -/
def managedBib : String := "
@inproceedings{paper, title = {A Paper}, author = {Jane Smith}, crossref = {conference},
  doi = {10.1234/abc--def\\_g}, file = {/Users/Jane/paper.pdf}, annote = {private notes},
  owner = {jane}, keywords = {to-read}, note = {A note}}
@proceedings{conference, title = {Conference Proceedings}, subtitle = {The Sequel}, year = 2025}
@inbook{chapter, title = {A Chapter}, crossref = {book}, booktitle = {Own Title}}
@book{book, title = {The Book}, author = {Ann Author}, publisher = {P}, year = 2020}
"

/--
DOIs are read literally, crossref children get their parent's title as their book title, and the
fields that belong to the author's own tools are left out.
-/
@[test]
def referenceManagerFields : Test := do
  let entries := importFile "managed.bib" managedBib
  let some paper := entryOf entries "paper" | fail "paper not found"
  assertBEq #[] paper.errors
  assertBEq #[] paper.warnings
  assertBEq (some "10.1234/abc--def_g") paper.reference.doi
  assertBEq "Conference Proceedings" (RefText.plain paper.reference.booktitle)
  -- The parent's subtitle belongs to the book's title, not to the paper's.
  assertBEq "The Sequel" (RefText.plain paper.reference.booksubtitle)
  assertBEq "" (RefText.plain paper.reference.subtitle)
  let some chapter := entryOf entries "chapter" | fail "chapter not found"
  assertBEq "Own Title" (RefText.plain chapter.reference.booktitle)
  assertBEq #["Ann Author"] (chapter.reference.bookauthor.names.map (·.display))
  let written := paper.reference.toBibTeX "paper"
  for field in ["file", "annote", "owner", "keywords"] do
    assertNotContains s!"{field} = " written
  assertContains "note = {A note}" written
  assertContains "doi = {10.1234/abc--def_g}" written

/-- Sort keys ignore letter case and accents. -/
@[test]
def referenceSortFolding : Test := do
  assertBEq "orsted" (Unicode.foldForSort "Ørsted")
  assertBEq "erdi" (Unicode.foldForSort "Érdi")
  assertBEq "strasse" (Unicode.foldForSort "Straße")
  assertBEq "ελλαδα" (Unicode.foldForSort "ΕΛΛΑΔΑ")
