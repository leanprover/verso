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
def placedTitles (doc : Verso.Doc.Part Manual) (beforeTrailingUnnumbered : Bool)
    (draft := false) : List String :=
  (Verso.Stem.Citation.placeBibliography doc "References" beforeTrailingUnnumbered draft).subParts.toList.map
    (·.titleString)

/-- info: ["Main", "Notes"] -/
#guard_msgs in
#eval placedTitles draftCitations.toPart true

/-- info: ["Main", "Notes", "References"] -/
#guard_msgs in
#eval placedTitles draftCitations.toPart true (draft := true)

/-- The errors from traversing a manual, and its parts' titles and tags. -/
def traverseManual (doc : Verso.Doc.Part Manual) :
    IO (Array String × Array (String × Option String)) := do
  let logger ← Verso.Logger.new
  let (text, _) ← Verso.Genre.Manual.traverse doc {}
    |>.run (extension_impls% (genre := Manual)) |>.run logger
  let errors := (← logger.errors).map (·.text)
  return (errors, text.subParts.map fun p => (p.titleString, p.metadata.bind (·.tag)))

/--
The bibliography of a manual gets a tag that differs from that of a chapter that is also called
References.
-/
@[test]
def bibliographyAvoidsChapterTag : Test := do
  let (errors, parts) ← traverseManual taggedBibliography.toPart
  assertBEq #[] errors
  assertBEq #[("References", some "bibliography"), ("References", some "bibliography-2")] parts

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
def titleCitationOnce : Test := IO.FS.withTempDir fun dir => do
  let code ← Verso.Genre.Manual.manualMain citedTitle.toPart
    (options := ["--output", dir.toString, "--without-tex", "--without-html-single"])
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "html-multi" / "index.html")
  assertBEq 2 (page.splitOn "id=\"--citation-Verso___ReferenceNamesTest___titleWork\"").length
  assertContains "class=\"header-title\"><h1><span>Following <span class=\"citation-in-text\">\
    <span>Knuth (1984)</span></span></span></h1>" page

/--
The citations of a manual survive saving its traversal state as JSON and reading it again, as
delayed builds do, also when a cited name needs escaping.
-/
@[test]
def citationsSurviveSavedState : Test := do
  let logger ← Verso.Logger.new
  let (_, state) ← Verso.Genre.Manual.traverse stringLabel.toPart {}
    |>.run (extension_impls% (genre := Manual)) |>.run logger
  let before := Verso.Stem.Citation.citationState state
  assertBEq #[`Verso.ReferenceNamesTest.«DBLP:journals/cj/Knuth84»] (before.cited.map (·.1))
  match (Lean.FromJson.fromJson? (Lean.ToJson.toJson state) : Except String TraverseState) with
  | .error e => fail s!"the saved state couldn't be read: {e}"
  | .ok again =>
    let after := Verso.Stem.Citation.citationState again
    assertBEq (before.cited.map (·.1)) (after.cited.map (·.1))
    assertBEq (before.uses.map (·.2.size)) (after.uses.map (·.2.size))

/-- info: ["Main", "References", "Appendix", "Index"] -/
#guard_msgs in
#eval placedTitles placement.toPart true

/-- info: ["Main", "References", "Index"] -/
#guard_msgs in
#eval placedTitles unnumberedEnd.toPart true

/-- info: ["Main", "Index", "References"] -/
#guard_msgs in
#eval placedTitles unnumberedEnd.toPart false

/-- info: ["Main"] -/
#guard_msgs in
#eval placedTitles noCitations.toPart true

end Verso.ReferenceNamesTest
