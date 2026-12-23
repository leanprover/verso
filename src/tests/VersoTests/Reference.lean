/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.BibTeX
public import VersoStem.Reference
import VersoStem.Citation.Cite
import Verso.Doc.Concrete.InlineString
import Errata

open Verso.Stem Verso.Stem.BibTeX Verso.Stem.Reference Errata

/-! Tests the reference model, reading BibTeX entries as references, and writing references back. -/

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

  let some knuth := entryOf entries "Knuth:1984"
    | fail "Knuth:1984 not found"
  assertBEq #[] knuth.errors
  assertBEq EntryType.article knuth.reference.type
  assertBEq #["Donald E. Knuth"] (authorNames knuth.reference)
  assertBEq (some "Knuth") (knuth.reference.author.names[0]?.bind (·.parts) |>.bind (·.family))
  assertBEq (RefText.text "Literate Programming") knuth.reference.title
  assertBEq (RefText.text "The Computer Journal") knuth.reference.journal
  assertBEq (some { start := { year := 1984, month := some 5 } }) knuth.reference.date
  assertBEq #[{ start := "97", stop := some "111" }] knuth.reference.pages

  let some book := entryOf entries "paren-key}x"
    | fail "paren-key}x not found"
  assertBEq #[] book.errors
  let some deLa := book.reference.author.names[0]?.bind (·.parts)
    | fail "no author parts"
  assertBEq (some "de la") deLa.nonDroppingParticle
  assertBEq (some "Vallée Poussin") deLa.family
  assertBEq (some "Charles Louis Xavier Joseph") deLa.given
  assertBEq #[RefText.text "Second Press"] book.reference.publisher
  assertBEq
    (.concat #[
      .text "A “quoted” title with ", .other .nocase #[.text "\""], .text "braced",
      .other .nocase #[.text "\""], .text " quotes"
    ])
    book.reference.title

  -- The month of the proceedings isn't a month, and its publisher uses an undefined macro, so the
  -- entry and the one that inherits from it have errors.
  let some parent := entryOf entries "Parent"
    | fail "Parent not found"
  assertBEq 2 parent.errors.size
  assertTrue (parent.errors.any (·.startsWith "The field `month`"))
  assertTrue (parent.errors.any (·.startsWith "The field `publisher`"))

  let some accents := entryOf entries "accents"
    | fail "accents not found"
  assertBEq #[] accents.errors
  assertBEq
    #[
      "François Viète", "Paul Erdős", "Kurt Gödel", "Øystein Ore", "Józef Straße",
      "Karel Čapek"
    ]
    (authorNames accents.reference)
  assertBEq
    (.concat #[
      .text "Étude sur l’œuvre: naïve ", .emph #[.text "and"], .text " ",
      .emph #[.text "emphasized"], .text ", ", .math .inline "\\alpha \\le \\beta"
    ])
    accents.reference.title
  assertBEq (.link #[.code "https://example.org/~user"] "https://example.org/~user")
    accents.reference.howpublished

  let some unicode := entryOf entries "unicode"
    | fail "unicode not found"
  let particles := unicode.reference.author.names.map fun n => n.parts.bind (·.nonDroppingParticle)
  assertBEq #[none, some "της", some "de"] particles

/-- TeX that isn't understood is an error, except in fields that the model doesn't name. -/
@[test]
def referenceStrictness : Test := do
  let entries :=
    importFile "strict.bib"
      r#"
@preamble{ "\newcommand{\Pkg}[1]{\textsf{#1}} \providecommand{\url}[1]{\texttt{#1}}" }
@misc{unknown, title = {Uses \frobnicate{x}}, year = 2001}
@misc{macro, title = {The \Pkg{Verso} system}, url = {\url{https://x.org/a_b}}, year = 2002}
@misc{gnarly, title = {Fine}, abstract = {Uses \weird{x}}, year = 2003}
@misc{forthcoming, author = {A. Writer}, title = {Soon}, year = {to appear}}
@misc{logo, title = {The {\LaTeX} and \TeX{} book}, year = 2004}
"#
  let some unknown := entryOf entries "unknown"
    | fail "unknown not found"
  assertBEq #["The field `title`: the TeX command `\\frobnicate` isn't known"] unknown.errors
  -- The entry keeps the part of the field that was understood, and the error has its position.
  assertBEq "Uses x" (RefText.plain unknown.reference.title)
  let expected : ImportError := {
    file := "strict.bib"
    line := 3
    column := 15
    key := "unknown"
    field := "title"
    message := "the TeX command `\\frobnicate` isn't known"
  }
  assertBEq #[expected] unknown.reference.importErrors
  -- A field that couldn't be read completely is exported as the part that was understood.
  assertContains "title = {Uses {x}}" (unknown.reference.toBibTeX "unknown")
  let some m := entryOf entries "macro"
    | fail "macro not found"
  assertBEq #[] m.errors
  assertBEq (RefText.text "The Verso system") m.reference.title
  assertBEq (some "https://x.org/a_b") m.reference.url
  let some g := entryOf entries "gnarly"
    | fail "gnarly not found"
  assertBEq #[] g.errors
  assertBEq #[("abstract", "Uses x")] (g.reference.fields.map fun (n, t) => (n, RefText.plain t))
  assertTrue (g.warnings.any (·.startsWith
    "The field `abstract` keeps only the part that is understood"))
  let some f := entryOf entries "forthcoming"
    | fail "forthcoming not found"
  assertBEq (some .forthcoming) f.reference.pubstate
  assertBEq none f.reference.date
  assertBEq #[] f.warnings
  let some logo := entryOf entries "logo"
    | fail "logo not found"
  assertBEq
    (.concat #[
      .text "The ", .other .nocase #[.text "LaTeX"], .text " and ",
      .other .nocase #[.text "TeX"], .text " book"
    ])
    (RefText.normalize logo.reference.title)

/-- Writing a reference as BibTeX and reading it again gives the same reference. -/
@[test]
def referenceRoundTrip : Test := do
  let (db, _) ← Database.load #[trickyBibFile]
  for entry in db.references do
    unless entry.errors.isEmpty do
      continue
    let variants : Array (ExportOptions × String) := #[
      ({ dialect := .biblatex }, "biblatex"),
      ({ dialect := .bibtex, ascii := true }, "BibTeX with ASCII")
    ]
    for (options, what) in variants do
      let source := entry.reference.toBibTeX entry.key options
      let some again := entryOf (importFile "written.bib" source) entry.key
        | fail s!"{entry.key} wasn't read back from {what}" (detail? := some source)
      unless again.reference == entry.reference do
        fail s!"{entry.key} changed in a round trip through {what}"
          (detail? :=
            some s!"{source}\
              \n{repr entry.reference}\
              \n{repr again.reference}")

/-- A person's name with the given parts. -/
def personName (particle givenName : Option String) (family : String) : Author.Name where
  display :=
    let lastName := (particle.map (Author.Name.joinParticle · family)).getD family
    (givenName.map (· ++ " " ++ lastName)).getD lastName
  parts := some { family := some family, given := givenName, nonDroppingParticle := particle }

/--
Names keep their parts in a round trip through BibTeX: a particle that starts in upper case stays a
particle, a particle that ends in an apostrophe stays a particle, a single name with accents stays a
person's name, a family name of several words stays one family name, a family name with a hyphen
stays one family name with or without a given name, a letter with several accents keeps them, and
an apostrophe that isn't after a particle stays in the family name. A given name with the word
{lit}`and` stays one given name, and a suffix without a given name stays a suffix.
-/
@[test]
def referenceNameRoundTrip : Test := do
  let names := #[
    personName (some "Van") (some "Ján") "ďurovič", personName (some "Van") none "ďurovič",
    personName (some "Van") (some "Jan") "Durovic", personName (some "Van") none "Durovic",
    personName (some "Van der") none "Berg", personName (some "van") none "ďurovič",
    personName none (some "Ján") "ďurovič", personName none none "ďurovič",
    personName none none "durovic",
    personName (some "D’") (some "Jean") "Alembert",
    personName (some "d’") (some "Jean") "Alembert",
    personName (some "D’") none "Alembert", personName none (some "Charles") "Vallée Poussin",
    personName none (some "Ǻsa") "Ệrdős", personName none (some "Flann") "O’Brien",
    personName none (some "B.") "al-Hassan", personName none none "Smith-Jones",
    personName none (some "Ana") "de la Cruz",
    personName none (some "Hans and Max") "Meyer",
    personName none (some "Gerard") "’t Hooft", personName none (some "Q") "Barnes And Noble",
    {
      personName none none "Doe" with
      parts :=
        (personName none none "Doe").parts.map ({ · with suffix := some (.afterComma "Jr.") })
      display := "Doe, Jr."
    }
  ]
  for name in names do
    for ascii in #[false, true] do
      let source := ({ type := .misc, author := #[name] : Reference }).toBibTeX "name" { ascii }
      let some again := entryOf (importFile "written.bib" source) "name"
        | fail s!"{name.display} wasn't read back" (detail? := some source)
      unless again.reference.author.names == #[name] do
        fail s!"{name.display} changed in a round trip with ascii := {ascii}"
          (detail? :=
            some s!"{source}\
              \n{repr again.reference.author.names}")

/-- The value of the author field of a reference with one author, written as BibTeX. -/
def authorField (name : Author.Name) (ascii : Bool) : Option String :=
  let source := ({ type := .misc, author := #[name] : Reference }).toBibTeX "name" { ascii }
  (source.split '\n').toArray.findSome? fun line =>
    (line.trimAscii.dropPrefix? "author = ").map (·.copy)

/--
In ASCII, a letter with several accents is written with nested accent commands. A particle that ends
in an apostrophe is joined to the family name, and a capital in it is written with
{lit}`\uppercase`.
-/
@[test]
def exportedNames : Test := do
  assertBEq (some "{{\\^{\\d{E}}}rd{\\H{o}}s, {\\'{\\r{A}}}sa}")
    (authorField (personName none (some "Ǻsa") "Ệrdős") true)
  assertBEq (some "{d'Alembert, Jean}")
    (authorField (personName (some "d’") (some "Jean") "Alembert") true)
  assertBEq (some "{{\\uppercase{d}}’Alembert, Jean}")
    (authorField (personName (some "D’") (some "Jean") "Alembert") false)

/--
A family name that starts with a particle that ends in an apostrophe is split into the particle and
the family name, when the particle is a von token by BibTeX's rules.
-/
@[test]
def apostropheParticles : Test := do
  let source :=
    "@misc{a, author = {d'Alembert, Jean and {\\uppercase{d}}'Alembert, Jean and \
      O'Brien, Flann and Jean d'Alembert}}"
  let some entry := entryOf (importFile "names.bib" source) "a"
    | fail "the entry wasn't read"
  let names := entry.reference.author.names
  assertBEq #["Jean d’Alembert", "Jean D’Alembert", "Flann O’Brien", "Jean d’Alembert"]
    (names.map (·.display))
  assertBEq
    #[
      (some "d’", some "Alembert"), (some "D’", some "Alembert"), (none, some "O’Brien"),
      (some "d’", some "Alembert")
    ]
    (names.map fun n => ((n.parts.bind (·.nonDroppingParticle)), n.parts.bind (·.family)))

/--
A particle that is joined to the family name by a hyphen is part of the family name, and the
particle words in front of it remain a particle.
-/
@[test]
def hyphenatedParticles : Test := do
  let source :=
    "@misc{a, author = {B. al-Hassan and Fatima al-Zahra and Lucia de-la-Cruz and \
      Ana de la-Cruz and al-Hassan, B.}}"
  let some entry := entryOf (importFile "names.bib" source) "a"
    | fail "the entry wasn't read"
  let names := entry.reference.author.names
  assertBEq
    #["B. al-Hassan", "Fatima al-Zahra", "Lucia de-la-Cruz", "Ana de la-Cruz", "B. al-Hassan"]
    (names.map (·.display))
  assertBEq
    #[
      (none, some "al-Hassan"), (none, some "al-Zahra"), (none, some "de-la-Cruz"),
      (some "de", some "la-Cruz"), (none, some "al-Hassan")
    ]
    (names.map fun n => ((n.parts.bind (·.nonDroppingParticle)), n.parts.bind (·.family)))

/-- Names written in Lean as several strings keep {lit}`and others` from any of them. -/
@[test]
def nameListCoercions : Test := do
  let fromArray : Reference.NameList := #["A. Writer", "B. Author and others"]
  let fromList : Reference.NameList := ["A. Writer and others", "B. Author"]
  for list in #[fromArray, fromList] do
    assertBEq #["A. Writer", "B. Author"] (list.names.map (·.display))
    assertTrue list.others "“and others” was lost"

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
  let entries :=
    importFile "crossref.bib"
      "\n@inproceedings{untitled, author = {A. Writer}, crossref = {conf}}\
        \n@proceedings{conf, title = {Proceedings of \\bad{X}}, year = 2020}\n"
  let some untitled := entryOf entries "untitled"
    | fail "untitled not found"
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
  let entries :=
    importFile "partial.bib"
      "\n@misc{partial, title = {\\bad{Costs} \\$10 per month},\
        \n  author = {{Research and Development} and Doe, \\bad{John}}, year = 2020}\n"
  let some e := entryOf entries "partial"
    | fail "partial not found"
  assertBEq "Costs $10 per month" (RefText.plain e.reference.title)
  assertBEq #["Research and Development", "John Doe"] (authorNames e.reference)

/-- A field that can't be read completely keeps its math, including the commands in it. -/
@[test]
def partialFieldsKeepMath : Test := do
  let entries :=
    importFile "partial.bib"
      "\n@misc{inline, title = {\\bad{x} and $\\alpha$}}\
        \n@misc{display, title = {\\bad{x} and \\[\\beta\\]}}\n"
  for (key, math) in #[("inline", "\\alpha"), ("display", "\\beta")] do
    let some e := entryOf entries key
      | fail s!"{key} not found"
    assertBEq 1 e.errors.size
    assertBEq s!"x and {math}" (RefText.plain e.reference.title)

/--
An entry's own fields take precedence over the fields that it inherits from its {lit}`crossref`
parent, also when the parent gives them under other names.
-/
@[test]
def ownFieldsBeforeInherited : Test := do
  let entries :=
    importFile "crossref.bib"
      "\n@inproceedings{child, author = {A. Writer}, title = {Part}, address = {Berlin},\
        \n  year = 2024, eprint = {1234}, archiveprefix = {\\bad{arXiv}}, crossref = {conf}}\
        \n@proceedings{conf, title = {Whole}, location = {Rome}, date = {2020-03},\
        \n  eprinttype = {HAL}}\n"
  let some child := entryOf entries "child"
    | fail "child not found"
  assertBEq #["Berlin"] (child.reference.location.map RefText.plain)
  assertBEq (some { year := 2024 }) (child.reference.date.map (·.start))
  -- The error is reported for the field that the entry has, at its position.
  assertBEq #[("archiveprefix", 3, 32)]
    (child.reference.importErrors.map fun e => (e.field, e.line, e.column))

/--
An inherited field isn't read when the entry gives the same field under another name, so its
problems aren't the entry's.
-/
@[test]
def overriddenInheritedFields : Test := do
  let entries :=
    importFile "crossref.bib"
      "\n@inproceedings{child, title = {Part}, location = {Paris}, date = {2024-05},\
        \n  crossref = {conf}}\
        \n@proceedings{conf, title = {Whole}, address = {\\bad{Rome}}, year = {soon},\
        \n  month = {smarch}}\n"
  let some child := entryOf entries "child"
    | fail "child not found"
  assertBEq #[] child.errors
  assertBEq #["Paris"] (child.reference.location.map RefText.plain)
  assertBEq (some { year := 2024, month := some 5 }) (child.reference.date.map (·.start))

/-- A macro that expands to a command doesn't join the command to the letters after it. -/
@[test]
def macroExpansionKeepsCommands : Test := do
  let entries :=
    importFile "macros.bib"
      r#"
@preamble{ "\newcommand{\logo}{\TeX}" }
@misc{logo, title = {The \logo book and \logo}}
"#
  let some logo := entryOf entries "logo"
    | fail "logo not found"
  assertBEq #[] logo.errors
  assertBEq "The TeXbook and TeX" (RefText.plain logo.reference.title)

/--
A macro argument that follows a command in the macro's body doesn't join the command to the
argument's letters.
-/
@[test]
def macroArgumentsKeepCommands : Test := do
  let entries :=
    importFile "macros.bib"
      r#"
@preamble{ "\newcommand{\tx}[1]{\TeX#1}" }
@misc{tx, title = {The \tx{book}}}
"#
  let some tx := entryOf entries "tx"
    | fail "tx not found"
  assertBEq #[] tx.errors
  assertBEq "The TeXbook" (RefText.plain tx.reference.title)

/-- An accent command in a macro's body takes the macro's argument as its own. -/
@[test]
def macroArgumentsOfCommands : Test := do
  let entries :=
    importFile "accent.bib"
      r#"
@preamble{ "\newcommand{\caron}[1]{\v#1}" }
@misc{c, title = {\caron{c}esky}}
"#
  let some c := entryOf entries "c"
    | fail "c not found"
  assertBEq #[] c.errors
  assertBEq "česky" (RefText.plain c.reference.title)

/-- A macro that copies its argument into itself stops with an error. -/
@[test]
def macroExpansionBounded : Test := do
  let entries :=
    importFile "grow.bib"
      r#"
@preamble{ "\newcommand{\grow}[1]{\grow{#1#1}}" }
@misc{g, title = {\grow{x}}, author = {A. Writer}}
"#
  let some g := entryOf entries "g"
    | fail "g not found"
  assertTrue (g.errors.any (·.contains "copies too much text")) s!"the errors are {repr g.errors}"

/-- A field that uses an undefined string macro is an import error. -/
@[test]
def undefinedMacroIsImportError : Test := do
  let entries :=
    importFile "undefined.bib"
      r#"
@misc{u, title = {Computing in } # language # { today}, author = {A. Writer}}
"#
  let some u := entryOf entries "u"
    | fail "u not found"
  assertBEq 1 u.errors.size
  assertTrue (u.errors.all (·.contains "`language`")) s!"the errors are {u.errors}"
  assertBEq "Computing in today" (RefText.plain u.reference.title)

/-- A field that uses a string macro whose definition uses an undefined macro is an import error. -/
@[test]
def undefinedMacroInDefinition : Test := do
  let entries :=
    importFile "definition.bib"
      r#"
@string{jn = missing # { Journal}}
@article{k, journal = jn, title = {Title}, author = {A. Writer}}
"#
  let some k := entryOf entries "k"
    | fail "k not found"
  assertBEq 1 k.errors.size
  assertTrue (k.errors.all (·.contains "`missing`")) s!"the errors are {k.errors}"

/--
A book title that comes from a parent's title that uses an undefined macro is an import error of the
child.
-/
@[test]
def undefinedMacroInParentTitle : Test := do
  let entries :=
    importFile "parent.bib"
      r#"
@inproceedings{ch, title = {Article}, author = {A. Writer}, crossref = {p}}
@proceedings{p, title = missing # { Proceedings}}
"#
  let some ch := entryOf entries "ch"
    | fail "ch not found"
  assertBEq 1 ch.errors.size
  assertTrue (ch.errors.all (·.contains "`missing`")) s!"the errors are {ch.errors}"

/-- A database that is written as JSON and read back still reports its undefined macros. -/
@[test]
def undefinedMacrosSurviveJson : Test := do
  let db := (Database.ofFiles #[("json.bib", "@misc{k, title = missing # { World}}")]).1
  let .ok db' := (Lean.FromJson.fromJson? (Lean.ToJson.toJson db) : Except String Database)
    | fail "the database doesn't read back"
  assertBEq (db.references.map (·.errors)) (db'.references.map (·.errors))
  assertBEq 1 (db'.references[0]?.map (·.errors.size) |>.getD 0)

/-- An accent without a letter is the accent that TeX prints by itself. -/
@[test]
def accentWithoutLetter : Test := do
  let entries :=
    importFile "accent.bib" r#"@misc{u, howpublished = {http://example.edu/\~{}knuth}}"#
  let some u := entryOf entries "u"
    | fail "u not found"
  assertBEq "http://example.edu/~knuth" (RefText.plain u.reference.howpublished)

/-- Classic BibTeX gets a month as the macro of its name, which styles print as the name. -/
@[test]
def monthAsMacro : Test := do
  let r : Reference := {
    type := .misc
    title := .text "T"
    date := some { start := ⟨2020, some 3, none⟩ }
  }
  assertContains "month = mar\n" (r.toBibTeX "m" { dialect := .bibtex })
  let entries := importFile "month.bib" (r.toBibTeX "m" { dialect := .bibtex })
  let some m := entryOf entries "m"
    | fail "m not found"
  assertBEq (some 3) (m.reference.date.bind (·.start.month))

/-- Works are ordered by year as a number. -/
@[test]
def yearsSortAsNumbers : Test := do
  let work (year : Int) : Reference := {
    type := .misc
    author := "Smith, A."
    title := .text "T"
    date := some { start := ⟨year, none, none⟩ }
  }
  assertTrue ((work 999).sortKey < (work 2000).sortKey) "999 sorts after 2000"

/-- A name with both kinds of particle keeps both in BibTeX. -/
@[test]
def bothParticlesExported : Test := do
  let name : Author.Name := {
    display := "Jean de La Fontaine"
    parts :=
      some {
        given := "Jean"
        droppingParticle := "de"
        nonDroppingParticle := "La"
        family := "Fontaine"
      }
  }
  let entries :=
    importFile "particles.bib"
      (({ type := .misc, author := #[name] : Reference }).toBibTeX "name" {})
  let some e := entryOf entries "name"
    | fail "name not found"
  assertBEq #["Jean de La Fontaine"] (authorNames e.reference)

/-- The address of a link is literal text, and the visible text of {lit}`\href` is rich text. -/
@[test]
def linkAddresses : Test := do
  let entries :=
    importFile "links.bib"
      r#"
@misc{url, note = {\url{https://site.test/a$b} for information}}
@misc{href, note = {\href{https://site.test/a$b%20c}{\emph{Site}} for information}}
"#
  let some url := entryOf entries "url"
    | fail "url not found"
  assertBEq #[] url.errors
  assertBEq
    (.concat
      #[.link #[.code "https://site.test/a$b"] "https://site.test/a$b", .text " for information"])
    (RefText.normalize url.reference.note)
  let some href := entryOf entries "href"
    | fail "href not found"
  assertBEq #[] href.errors
  assertBEq
    (.concat
      #[.link #[.emph #[.text "Site"]] "https://site.test/a$b%20c", .text " for information"])
    (RefText.normalize href.reference.note)

/-- A literal brace round-trips through BibTeX without unbalancing the field. -/
@[test]
def literalBraces : Test := do
  for title in #["Cost {", "Cost }", "{Cost}"] do
    let source := ({ type := .misc, title := .text title : Reference }).toBibTeX "brace" {}
    let some again := entryOf (importFile "braces.bib" source) "brace"
      | fail s!"“{title}” wasn't read back" (detail? := some source)
    assertBEq #[] again.errors
    assertBEq title (RefText.plain again.reference.title)

/-- Math must be closed, and displayed math stays displayed. -/
@[test]
def mathDelimiters : Test := do
  let entries :=
    importFile "math.bib"
      "\n@misc{inlineOpen, title = {Then \\(x}}\
        \n@misc{displayOpen, title = {Then $$x}}\
        \n@misc{dollarOpen, title = {Then $x}}\
        \n@misc{display, title = {Then \\[x\\] and $$y$$}}\n"
  for (key, opening) in #[("inlineOpen", "\\("), ("displayOpen", "$$"), ("dollarOpen", "$")] do
    let some e := entryOf entries key
      | fail s!"{key} not found"
    assertBEq #[s!"The field `title`: the math that starts with `{opening}` isn't closed"] e.errors
  let some display := entryOf entries "display"
    | fail "display not found"
  assertBEq #[] display.errors
  assertBEq (.concat #[.text "Then ", .math .display "x", .text " and ", .math .display "y"])
    (RefText.normalize display.reference.title)

/-- A day must be a day of a month. -/
@[test]
def dayBounds : Test := do
  let entries :=
    importFile "day.bib"
      "\n@misc{day, title = {T}, year = 2025, month = may, day = 72}\
        \n@misc{feb30, title = {T}, year = 2025, month = feb, day = 30}\
        \n@misc{leap, title = {T}, year = 2024, month = feb, day = 29}\
        \n@misc{iso, title = {T}, date = {2025-02-31}}\n"
  for (key, error)
      in #[
        ("day", "The field `day`: `72` isn't a day of month 5 of 2025"),
        ("feb30", "The field `day`: `30` isn't a day of month 2 of 2025")
      ] do
    let some e := entryOf entries key
      | fail s!"{key} not found"
    assertBEq #[error] e.errors
  let some leap := entryOf entries "leap"
    | fail "leap not found"
  assertBEq #[] leap.errors
  assertBEq (some { year := 2024, month := some 2, day := some 29 })
    (leap.reference.date.map (·.start))
  let some iso := entryOf entries "iso"
    | fail "iso not found"
  assertBEq 1 iso.errors.size
  assertBEq none iso.reference.date

/-- A day without a month is reported, as BibTeX's styles ignore it. -/
@[test]
def dayWithoutMonth : Test := do
  let source := "@misc{day, author = {A. Writer}, title = {T}, year = 2025, day = 10}"
  let some e := entryOf (importFile "day.bib" source) "day"
    | fail "day not found"
  assertBEq #[] e.errors
  assertBEq #["The field `day` is ignored, because the entry has no month"] e.warnings
  assertBEq (some { year := 2025 }) (e.reference.date.map (·.start))

/-- A publication state that isn't one of biblatex's keeps its text, and its text is escaped. -/
@[test]
def otherPubState : Test := do
  let source := "@misc{p, title = {T}, pubstate = {Reviewed \\& Accepted}}"
  let some e := entryOf (importFile "pubstate.bib" source) "p"
    | fail "p not found"
  assertBEq (some (.other "Reviewed & Accepted")) e.reference.pubstate
  assertContains "pubstate = {Reviewed \\& Accepted}" (e.reference.toBibTeX "p" {})
  assertContains "year = {Reviewed \\& Accepted}" (e.reference.toBibTeX "p" { dialect := .bibtex })

/-- A database with identifiers, private fields and a crossref, as reference managers write them. -/
def managedBib : String :=
  "\n@inproceedings{paper, title = {A Paper}, author = {Jane Smith}, crossref = {conference},\
    \n  doi = {10.1234/abc--def\\_g}, file = {/Users/Jane/paper.pdf}, annote = {private notes},\
    \n  owner = {jane}, keywords = {to-read}, note = {A note}}\
    \n@proceedings{conference, title = {Conference Proceedings}, subtitle = {The Sequel}, year = \
    2025}\
    \n@inbook{chapter, title = {A Chapter}, crossref = {book}, booktitle = {Own Title}}\
    \n@book{book, title = {The Book}, author = {Ann Author}, publisher = {P}, year = 2020}\n"

/--
DOIs are read literally, crossref children get their parent's title as their book title, and the
fields that belong to the author's own tools are left out.
-/
@[test]
def referenceManagerFields : Test := do
  let entries := importFile "managed.bib" managedBib
  let some paper := entryOf entries "paper"
    | fail "paper not found"
  assertBEq #[] paper.errors
  assertBEq #[] paper.warnings
  assertBEq (some "10.1234/abc--def_g") paper.reference.doi
  assertBEq "Conference Proceedings" (RefText.plain paper.reference.booktitle)
  -- The parent's subtitle belongs to the book's title, not to the paper's.
  assertBEq "The Sequel" (RefText.plain paper.reference.booksubtitle)
  assertBEq "" (RefText.plain paper.reference.subtitle)
  let some chapter := entryOf entries "chapter"
    | fail "chapter not found"
  assertBEq "Own Title" (RefText.plain chapter.reference.booktitle)
  assertBEq #["Ann Author"] (chapter.reference.bookauthor.names.map (·.display))
  let written := paper.reference.toBibTeX "paper"
  for field in #["file", "annote", "owner", "keywords"] do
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

/-- ISO 8601 dates write a year with at least four digits. -/
@[test]
def isoYearDigits : Test := do
  assertBEq "0098-01-01" ({ year := 98, month := some 1, day := some 1 } : DatePart).iso
  assertBEq "2024" ({ year := 2024 } : DatePart).iso

/-- Citation data keeps every name, including those whose text Lean can't read back. -/
@[test]
def citedNamesSurviveJson : Test := do
  for name in [`«#», `a.«b c», .num `x 3, `Verso.Stem.Reference] do
    assertBEq (some name) (Citation.nameFromJson? (Citation.nameToJson name)).toOption
