/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Verso
import VersoManual
import Errata

/-!
Tests that {lit}`bibtex_database` defines one constant per entry and that citations resolve names.
-/

set_option guard_msgs.diff true

namespace Verso.ReferenceNamesTest

open Verso Genre Manual
open Errata

/-- Checks that no two elements of an HTML page have the same identifier, and returns them. -/
def assertIdsUnique (page : String) : TestM (Std.HashSet String) := do
  let mut seen : Std.HashSet String := {}
  for piece in (page.split " id=\"").drop 1 do
    let id := (piece.takeWhile (· != '"')).copy
    assertTrue (! seen.contains id) s!"the identifier `{id}` is used twice"
    seen := seen.insert id
  return seen

def taken : Nat := 5

/--
error: ../bibtex/names.bib:8:0: The entry `taken` can't be defined, because 'Verso.ReferenceNamesTest.taken' already exists
-/
#guard_msgs in
bibtex_database "../bibtex/names.bib"

example : Verso.Stem.Reference := «DBLP:journals/cj/Knuth84»

/-- info: "Literate Programming" -/
#guard_msgs in
#eval Verso.Stem.RefText.plain «DBLP:journals/cj/Knuth84».title

#docs (Manual) stringLabel "Citing by string" :=
:::::::
A string is a key {citep "DBLP:journals/cj/Knuth84"}[].
:::::::

/--
error: Unknown reference 'DBLP:journals/cj/Knuth48'

Hint: Use the name of a reference
  "DBLP:journals/cj/Knuth8̲48̵"
-/
#guard_msgs (error) in
#docs (Manual) unknownLabel "An unknown name" :=
:::::::
A typo {citep "DBLP:journals/cj/Knuth48"}[].
:::::::

/-- A reference that is written in Lean and lacks its journal. -/
def noJournal : Verso.Stem.Reference where
  type := .article
  author := "Lamport, Leslie"
  title := "Time, clocks, and the ordering of events"
  date := 1978

set_option linter.deprecated false in
/-- A {name}`Citable` that is cited through its conversion to a reference. -/
def oldStyle : InProceedings where
  title := inlines!"A *paper*"
  authors := #[inlines!"Ada Lovelace"]
  year := 1843
  booktitle := inlines!"Notes"

/--
warning: The reference 'Verso.ReferenceNamesTest.noJournal' lacks its journal
---
warning: The reference 'Verso.ReferenceNamesTest.noJournal' lacks its journal
-/
#guard_msgs (warning) in
#docs (Manual) leanReferences "References written in Lean" :=
:::::::
Each citation {citep noJournal}[] warns, as {citet noJournal}[] shows, and old references such as
{citet oldStyle}[] convert.
:::::::

/-- info: "Lovelace" -/
#guard_msgs in
#eval (Verso.Stem.Citation.ToReference.toReference oldStyle).authorText

#docs (Manual) placement "Placement" :=
:::::::
# Main
A citation {citep "DBLP:journals/cj/Knuth84"}[].

# Appendix
%%%
appendix := true
%%%

# Index
%%%
number := false
%%%
:::::::

#docs (Manual) unnumberedEnd "Unnumbered end" :=
:::::::
# Main
A citation {citep "DBLP:journals/cj/Knuth84"}[].

# Index
%%%
number := false
%%%
:::::::

#docs (Manual) noCitations "No citations" :=
:::::::
# Main
:::::::

#docs (Manual) draftCitations "Draft citations" :=
:::::::
# Main
:::draft
A citation {citep "DBLP:journals/cj/Knuth84"}[] in a draft block.
:::

A citation {draft}[{citep "DBLP:journals/cj/Knuth84"}[]] in a draft inline.

# Notes
%%%
draft := true
%%%
A citation {citep "DBLP:journals/cj/Knuth84"}[] in a draft part.
:::::::

#docs (Manual) taggedBibliography "Tagged bibliography" :=
:::::::
# References
%%%
tag := "bibliography"
%%%
A citation {citep "DBLP:journals/cj/Knuth84"}[].
:::::::

/-- The titles of a document's top-level parts after the bibliography is placed. -/
def placedTitles (doc : Verso.Doc.Part Manual) (beforeTrailingUnnumbered : Bool) (draft := false)
    : Array String :=
  (Verso.Stem.Citation.placeBibliography doc "References" beforeTrailingUnnumbered
    draft).subParts.map (·.titleString)

/-- info: #["Main", "Notes"] -/
#guard_msgs in
#eval placedTitles draftCitations.toPart true

/-- info: #["Main", "Notes", "References"] -/
#guard_msgs in
#eval placedTitles draftCitations.toPart true (draft := true)

open Verso.Stem in
/-- A document with a citation, and with a bibliography in draft-only content. -/
def draftBibliography : Verso.Doc.Part Manual :=
  let cites := taggedBibliography.toPart
  let hidden : Verso.Doc.Block Manual :=
    .other (StemGenre.ofBlock Block.draft) #[.other (StemGenre.ofBlock Block.bibliography) #[]]
  { cites with subParts := cites.subParts.map fun p => { p with content := p.content.push hidden } }

/-- info: #["References", "References"] -/
#guard_msgs in
#eval placedTitles draftBibliography false

/-- info: #["References"] -/
#guard_msgs in
#eval placedTitles draftBibliography false (draft := true)

/-- A document that already has a bibliography doesn't get another one. -/
@[test]
def bibliographyPlacedOnce : Test := do
  let once := Verso.Stem.Citation.placeBibliography taggedBibliography.toPart "References"
  let twice := Verso.Stem.Citation.placeBibliography once "References"
  assertBEq (once.subParts.map (·.titleString)) (twice.subParts.map (·.titleString))

/-- The errors from traversing a manual, and its parts' titles and tags. -/
def traverseManual (doc : Verso.Doc.Part Manual)
    : IO (Array String × Array (String × Option String)) := do
  let logger ← Verso.Logger.new
  let (text, _) ←
    Verso.Genre.Manual.traverse doc {} |>.run (extension_impls% (genre := Manual)) |>.run logger
  let errors := (← logger.errors).map (·.text)
  return (errors, text.subParts.map fun p => (p.titleString, p.metadata.bind (·.tag)))

/--
The bibliography of a manual doesn't take the tag of a chapter that is also called References, and
the chapter keeps its tag.
-/
@[test]
def bibliographyAvoidsChapterTag : Test := do
  let (errors, parts) ← traverseManual taggedBibliography.toPart
  assertBEq #[] errors
  assertBEq (some (some "bibliography")) (parts[0]?.map (·.2))

/-- A book that the title of a manual cites. -/
def titleWork : Verso.Stem.Reference where
  type := .book
  author := "Knuth, Donald E."
  title := "The TeXbook"
  date := 1984

#docs (Manual) citedTitle "Following {citet titleWork}[]" :=
:::::::
Text.
:::::::

/--
A citation in the title of a manual has one anchor on the front page, because the headers' copies of
the title leave out the citation's anchor and links.
-/
@[test]
def titleCitationOnce : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain citedTitle.toPart
        (options := ["--output", dir.toString, "--without-tex", "--without-html-single"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let page ← IO.FS.readFile (dir / "html-multi" / "index.html")
    discard <| assertIdsUnique page
    assertContains
      "class=\"header-title\"><h1><span>Following <span class=\"citation-in-text\">\
        <span>Knuth (1984)</span></span></span></h1>"
      page

/--
The citations of a manual survive saving its traversal state as JSON and reading it again, as
delayed builds do, also when a cited name needs escaping.
-/
@[test]
def citationsSurviveSavedState : Test := do
  let logger ← Verso.Logger.new
  let (_, state) ←
    Verso.Genre.Manual.traverse stringLabel.toPart {}
      |>.run (extension_impls% (genre := Manual))
      |>.run logger
  let before := Verso.Stem.Citation.citationState state
  assertBEq #[`Verso.ReferenceNamesTest.«DBLP:journals/cj/Knuth84»] (before.cited.map (·.1))
  match (Lean.FromJson.fromJson? (Lean.ToJson.toJson state) : Except String TraverseState) with
  | .error e => fail s!"the saved state couldn't be read: {e}"
  | .ok again =>
    let after := Verso.Stem.Citation.citationState again
    assertBEq (before.cited.map (·.1)) (after.cited.map (·.1))
    assertBEq (before.uses.map (·.2.size)) (after.uses.map (·.2.size))

/-- info: #["Main", "References", "Appendix", "Index"] -/
#guard_msgs in
#eval placedTitles placement.toPart true

/-- info: #["Main", "References", "Index"] -/
#guard_msgs in
#eval placedTitles unnumberedEnd.toPart true

/-- info: #["Main", "Index", "References"] -/
#guard_msgs in
#eval placedTitles unnumberedEnd.toPart false

/-- info: #["Main"] -/
#guard_msgs in
#eval placedTitles noCitations.toPart true

set_option linter.deprecated false in
/-- A {name}`Citable` whose authors would be split differently by BibTeX's rules. -/
def oldStyleNames : InProceedings where
  title := inlines!"A paper"
  authors := #[
    inlines!"John Smith, Jr.", inlines!"Research and Development",
    inlines!"Barnes and Noble, Inc.", inlines!"Ludwig van Beethoven"
  ]
  year := 2000
  booktitle := inlines!"Notes"

/--
info: #["John Smith, Jr.", "Research and Development", "Barnes and Noble, Inc.", "Ludwig van Beethoven"]
-/
#guard_msgs in
#eval (Verso.Stem.Citation.ToReference.toReference oldStyleNames).author.names.map (·.display)

/--
The authors of an old-style reference are shown as they were written, and their given names and
particles survive export to BibTeX.
-/
@[test]
def oldStyleNamesKeepDisplay : Test := do
  let reference := Verso.Stem.Citation.ToReference.toReference oldStyleNames
  assertBEq #[] (Verso.Stem.Citation.ToReference.problems oldStyleNames)
  assertBEq 4 reference.author.names.size
  let beethoven : Verso.Stem.Author.Name.Parts := {
    family := some "Beethoven"
    given := some "Ludwig"
    nonDroppingParticle := some "van"
  }
  assertBEq (some beethoven) (reference.author.names[3]?.bind (·.parts))
  assertContains "van Beethoven, Ludwig" (reference.toBibTeX "x")

set_option linter.deprecated false in
/-- A name for the type of old-style papers. -/
abbrev Paper := InProceedings

/-- A paper whose type is an abbreviation. -/
def paperA : Paper where
  title := inlines!"A paper"
  authors := #[inlines!"Jane Smith"]
  year := 2022
  booktitle := inlines!"Proceedings"

/-- A name for the type of references. -/
abbrev Work := Verso.Stem.Reference

/-- A reference whose type is an abbreviation. -/
def workZ : Work where
  type := .book
  author := "Writer, Zed"
  title := "Last"
  date := 2004

-- Values whose types are abbreviations of citable types can be cited.
#docs (Manual) abbreviatedTypes "Abbreviated types" :=
:::::::
See {citep paperA workZ}[].
:::::::

/-- Three works that one citation cites together. -/
def workA : Verso.Stem.Reference where
  type := .book
  author := "Writer, Ann"
  title := "First"
  date := 2001

/-- The second work. -/
def workB : Verso.Stem.Reference where
  type := .book
  author := "Writer, Bea"
  title := "Second"
  date := 2002

/-- The third work. -/
def workC : Verso.Stem.Reference where
  type := .book
  author := "Writer, Cy"
  title := "Third"
  date := 2003

#docs (Manual) marginNotes "Margin notes" :=
:::::::
First {citep workA workB workC}[] then {citet workA}[].
:::::::

/-- Margin notes and repeated citations have different identifiers. -/
@[test]
def marginNoteIdsDiffer : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain marginNotes.toPart
        (options := ["--output", dir.toString, "--without-tex", "--without-html-single"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    discard <| assertIdsUnique (← IO.FS.readFile (dir / "html-multi" / "index.html"))

/-- The generated bibliography has a directory of its own next to a chapter called References. -/
@[test]
def bibliographyDirectoryDiffers : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain taggedBibliography.toPart
        (options := ["--output", dir.toString, "--without-tex", "--without-html-single"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    -- The pages of the two parts, which are in different directories.
    let mut chapters := 0
    let mut bibliographies := 0
    for entry in ← (dir / "html-multi").readDir do
      let page := entry.path / "index.html"
      if ← page.pathExists then
        let text ← IO.FS.readFile page
        if text.contains "A citation" then chapters := chapters + 1
        if text.contains "<ul class=\"works-cited\">" then bibliographies := bibliographies + 1
    assertBEq (1, 1) (chapters, bibliographies)

#docs (Manual) bibliographyFile "Bibliography file" :=
:::::::
# Main
%%%
tag := "main"
file := "bibliography"
%%%
A citation {citep workA}[].
:::::::

/--
The generated bibliography has a directory of its own next to a chapter whose directory is called
{lit}`bibliography`.
-/
@[test]
def bibliographyAvoidsChapterFile : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain bibliographyFile.toPart
        (options := ["--output", dir.toString, "--without-tex", "--without-html-single"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    assertContains "Main" (← IO.FS.readFile (dir / "html-multi" / "bibliography" / "index.html"))
    assertTrue (← (dir / "html-multi" / "bibliography-2" / "index.html").pathExists)
      "the bibliography's page is missing"

#docs (Manual) codeInNote "Code in a note" :=
:::::::
A citation {citep workA}[with `x_y`].
:::::::

/-- Code in a citation's note is set without verbatim commands, which don't work in arguments. -/
@[test]
def codeInNoteNotVerbatim : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain codeInNote.toPart
        (options :=
          ["--output", dir.toString, "--with-tex", "--without-html-single", "--without-html-multi"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "tex" / "main.tex")
    assertContains "\\parencite[{with \\texttt{x\\symbol{95}y}}]" tex

#docs (Manual) entryIdTaken "Entry identifier taken" :=
:::::::
# Section
%%%
tag := "--ref-Verso___ReferenceNamesTest___workA"
%%%

A citation {citep workA}[].

# Later Section
%%%
tag := "--citation-Verso___ReferenceNamesTest___workA-details-0"
%%%

# Last Section
%%%
tag := "--ref-Verso___ReferenceNamesTest___workA-details"
%%%
:::::::

/--
The identifiers of bibliography entries, citations and their details differ from the tags of
sections, including sections that come after them.
-/
@[test]
def entryIdsAvoidTags : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain entryIdTaken.toPart
        (options := ["--output", dir.toString, "--with-html-single", "--without-html-multi"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let seen ← assertIdsUnique (← IO.FS.readFile (dir / "html-single" / "index.html"))
    -- The sections keep the tags that their authors chose.
    for tag
        in [
          "--ref-Verso___ReferenceNamesTest___workA",
          "--citation-Verso___ReferenceNamesTest___workA-details-0",
          "--ref-Verso___ReferenceNamesTest___workA-details"
        ] do
      assertTrue (seen.contains tag) s!"the section tag `{tag}` isn't an identifier"

/-- A work whose name can't be read back from its text. -/
def «#» : Verso.Stem.Reference where
  type := .book
  author := "Writer, Hash"
  title := "Unusual Name"
  date := 2003

#docs (Manual) unusualName "Unusual name" :=
:::::::
A citation {citep "#"}[].
:::::::

/-- A work whose name can't be read back from its text appears in the bibliography. -/
@[test]
def unusualNameInBibliography : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Verso.Genre.Manual.manualMain unusualName.toPart
        (options := ["--output", dir.toString, "--with-tex", "--without-html-multi"])
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    assertContains "Unusual Name" (← IO.FS.readFile (dir / "tex" / "verso-works-cited.bib"))

#docs (Manual) citedHeadings "Cited headings" :=
:::::::
# Chapter

## Unnumbered
%%%
number := false
%%%

A citation {citep workA}[].

## Following {citet workA}[]

Text.
:::::::

/--
A citation in an unnumbered section is described by that section's title alone, and a citation in a
heading by the heading's own section.
-/
@[test]
def citedHeadingsDescribed : Test := do
  let logger ← Verso.Logger.new
  let (_, state) ←
    Verso.Genre.Manual.traverse citedHeadings.toPart {}
      |>.run (extension_impls% (genre := Manual))
      |>.run logger
  let uses := Verso.Stem.Citation.citationUses state ``workA
  assertBEq #["Unnumbered", "1.1. Following "] (uses.mapIdx fun i use => use.placeText i)

end Verso.ReferenceNamesTest
