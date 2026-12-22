/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.BibTeX
import Errata
import VersoUtil.Strings

open Verso.Strings (intercalate)

open Verso.Stem.BibTeX Errata
open Lean (toJson fromJson?)

/-! Tests the BibTeX parser on a file that collects the tricky parts of the format. -/

/-- The fixture, relative to the root of the repository. -/
def trickyBib : System.FilePath := "src" / "tests" / "bibtex" / "tricky.bib"

/-- Returns the value of a field of an entry of a database. -/
def fieldOf (db : Database) (key field : String) : Option String :=
  db.find? key >>= (·.field? field)

/-- The fixture loads into the expected entries, values, names, text and messages. -/
@[test]
def bibtexTricky : Test := do
  let (db, messages) ← Database.load #[trickyBib]

  -- Entries appear in file order. The entry in `@comment{...}` is read, the repeated key is
  -- dropped, and the entries with syntax errors are kept.
  assertBEq
    #[
      "incomment", "Knuth:1984", "paren-key}x", "child", "Parent", "accents", "unicode", "broken",
      "broken-value", "good-after-broken"
    ]
    (db.entries.map (·.key))

  -- Both preambles are kept, including the one that lacks its closing delimiter.
  assertBEq
    "\\newcommand{\\noopsort}[1]{} \\providecommand{\\url}[1]{\\texttt{#1}}\\hyphenation{data-base}"
    db.preamble

  -- Types and field names are in lower case, and lookup by key ignores case.
  let some knuth := db.find? "KNUTH:1984"
    | fail "Knuth:1984 not found"
  assertBEq
    ({
       key := "Knuth:1984"
       type := "article"
       fields := #[
         ("author", "Donald E. Knuth"), ("title", "Literate Programming"),
         ("journal", "The Computer Journal"), ("year", "1984"), ("volume", "27"), ("number", "2"),
         ("pages", "97--111"), ("month", "May")
       ]
     }
      : Entry)
    knuth
  assertBEq (some "May") (knuth.field? "MONTH")

  -- A parenthesized entry, quotes inside braces, a redefined macro, and `#` with numbers.
  assertBEq (some "A ``quoted'' title with {\"}braced{\"} quotes")
    (fieldOf db "paren-key}x" "title")
  assertBEq (some "Second Press") (fieldOf db "paren-key}x" "publisher")
  assertBEq (some "1996") (fieldOf db "paren-key}x" "year")
  assertBEq (some "Volume 3 of Lecture Notes in Computer Science") (fieldOf db "paren-key}x" "note")

  -- Whitespace is collapsed, the first of two duplicate fields wins, and the child inherits the
  -- fields that it lacks from its parent, which comes later in the file.
  assertBEq (some "A Paper With several lines and a tab") (fieldOf db "child" "title")
  assertBEq (some "1--10") (fieldOf db "child" "pages")
  assertBEq (some "Parent") (fieldOf db "child" "crossref")
  assertBEq (some "Proceedings of the $n$th Conference on {\\LaTeX}")
    (fieldOf db "child" "booktitle")
  assertBEq (some "July~4--6") (fieldOf db "child" "month")
  assertBEq (some "") (fieldOf db "Parent" "publisher")

  -- Entries with syntax errors keep the fields in front of the error.
  assertBEq (some #[("author", "An Author"), ("title", "A title")])
    ((db.find? "broken").map (·.fields))
  assertBEq (some #[]) ((db.find? "broken-value").map (·.fields))
  assertBEq (some "Still here") (fieldOf db "good-after-broken" "title")

  -- Names.
  assertBEq
    (some {
      names :=
        #[{ first := "Charles Louis Xavier Joseph", von := "de la", last := "Vall{\\'e}e Poussin" }]
    })
    ((db.find? "paren-key}x").bind (·.names? "author"))
  assertBEq
    (some {
      names := #[
        { first := "Jean-Paul", last := "Sartre" },
        { first := "Ludwig", von := "van", last := "Beethoven" },
        { first := "Henry", last := "Ford", jr := "Jr." }
      ]
      others := true
    })
    ((db.find? "child").bind (·.names? "author"))
  assertBEq
    (some {
      names := #[
        { last := "{Barnes and Noble, Inc.}" },
        { first := "Karl-Heinz", last := "M{\\\"u}ller" }
      ]
    })
    ((db.find? "child").bind (·.names? "editor"))
  assertBEq (some #["Vi\\`ete", "Erd{\\H o}s", "G\\\"odel", "Ore", "Stra{\\ss}e", "\\v{C}apek"])
    ((db.find? "accents").bind (·.names? "author") |>.map (·.names.map (·.last)))
  -- The von part of a name in a script other than Latin.
  assertBEq
    (some {
      names := #[
        { first := "Hans Christian", last := "Ørsted" },
        { first := "Στέλιος", von := "της", last := "Ελλάδας" },
        { first := "Charles", von := "de", last := "Gaulle" }
      ]
    })
    ((db.find? "unicode").bind (·.names? "author"))
  assertBEq #["Karl", "Heinz"] (Name.tokens "Karl-Heinz")

  -- Structured text.
  let some title := (db.find? "accents").bind (·.text? "title")
    | fail "accents has no title"
  assertBEq
    ({
       segments := #[
         .command "'" #[#[.text "E"]], .text "tude sur l'", .group #[.command "oe" #[]],
         .text "uvre: na", .command "\"" #[#[.command "i" #[]]], .text "ve ",
         .command "emph" #[#[.text "and"]], .text " ",
         .group #[.command "em" #[], .text "emphasized"], .text ", ",
         .math false "\\alpha \\le \\beta"
       ]
     }
      : Text)
    title
  assertBEq "Étude sur l’œuvre: naïve and emphasized, \\alpha \\le \\beta" title.toPlain
  assertBEq
    "\\'{E}tude sur l'{\\oe}uvre: na\\\"{\\i}ve \\emph{and} {\\em emphasized}, $\\alpha \\le \
      \\beta$"
    title.toTeX
  assertBEq title (Text.parse title.toTeX)
  assertBEq
    (#[
       .text "Étude sur l’œuvre: naïve ", .emph #[.text "and"], .text " ",
       .emph #[.text "emphasized"], .text ", ", .math .inline "\\alpha \\le \\beta"
     ]
      : Array (Verso.Doc.Inline .none))
    (title.toInlines .none)
  assertBEq
    (some "François Viète and Paul Erdős and Kurt Gödel and Øystein Ore and Straße, Józef and \
      Čapek, Karel")
    ((db.find? "accents").bind (·.text? "author") |>.map (·.toPlain))
  assertBEq (some "A “quoted” title with \"braced\" quotes")
    ((db.find? "paren-key}x").bind (·.text? "title") |>.map (·.toPlain))
  assertBEq (some "July 4–6") ((db.find? "Parent").bind (·.text? "month") |>.map (·.toPlain))
  assertBEq (some "Proceedings of the nth Conference on LaTeX")
    ((db.find? "Parent").bind (·.text? "title") |>.map (·.toPlain))
  assertBEq (some "https://example.org/~user")
    ((db.find? "accents").bind (·.text? "howpublished") |>.map (·.toPlain))
  assertBEq (some "Ærøskøbing, Þórshöfn, 北京 and Ελληνικά")
    ((db.find? "unicode").bind (·.text? "title") |>.map (·.toPlain))

  -- Errors and warnings, with line and column.
  assertBEq
    #[
      s!"{trickyBib}:5:37: error: missing `)` in @preamble",
      s!"{trickyBib}:44:2: warning: ignoring the extra `pages` field of `child`",
      s!"{trickyBib}:54:2: warning: macro `undefinedmacro` is undefined",
      s!"{trickyBib}:71:6: error: repeated entry `KNUTH:1984`",
      s!"{trickyBib}:77:20: error: expected `,` or `}`",
      s!"{trickyBib}:82:9: warning: macro `anotherundefinedmacro` is undefined",
      s!"{trickyBib}:82:33: error: missing a field part"
    ]
    (messages.map toString)

  -- The database survives a round trip through JSON and through BibTeX source.
  match fromJson? (α := Database) (toJson db) with
  | .ok db' =>
    assertBEq db.entries db'.entries
    assertBEq db.preamble db'.preamble
    assertBEq (db.find? "parent") (db'.find? "parent")
    assertBEq db.sources db'.sources
    assertBEq db.fieldSources db'.fieldSources
    assertBEq db.inheritedFields db'.inheritedFields
  | .error e => fail s!"can't read the database back from JSON: {e}"
  let source := intercalate "\n" (db.entries.map (·.toBibTeX))
  let (db', messages') := Database.ofFiles #[("written.bib", source)]
  assertBEq db.entries db'.entries
  assertBEq #[] (messages'.map toString)
