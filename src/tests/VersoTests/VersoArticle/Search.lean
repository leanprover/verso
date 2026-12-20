/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Doc Genre Stem
open Verso.Stem.InlineLean

namespace Verso.Tests.VersoArticle.Search

/-! Tests for the search data that HTML editions write. -/

open Article

/-- An HTML edition that leaves out identifying content. -/
def anonymous : Edition :=
  { Edition.html (name := "anonymous") with
    properties := Properties.ofList [(`format, "HTML")] |>.setBool `anonymous }

#docs (Article) paper "Paper" :=
:::::::
%%%
editions := [Edition.html, anonymous]
%%%

# Results

The results concern aardvarks.

# Acknowledgments
%%%
only := { flags := [(`anonymous, false)] }
%%%

The authors thank the zebras.
:::::::

/-- The contents of the files in an edition's search directory and its cross-reference file. -/
def searchData (edition : System.FilePath) : IO String := do
  let mut out ← IO.FS.readFile (edition / "xref.json")
  for entry in ← (edition / "-verso-search").readDir do
    if entry.fileName.startsWith "searchIndex" then
      out := out ++ (← IO.FS.readFile entry.path)
  return out

/--
Each HTML edition writes search data for the sections that it includes, and only for those.
-/
@[test]
def searchCoversTheEdition : Test := IO.FS.withTempDir fun dir => do
  let code ← articleMain paper.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let full ← searchData (dir / "html")
  let anon ← searchData (dir / "anonymous")
  assertTrue (full.contains "aardvarks") "the HTML edition's index lacks the results"
  assertTrue (full.contains "zebras") "the HTML edition's index lacks the acknowledgments"
  assertTrue (full.contains "Paper--Acknowledgments") "the HTML edition's xref.json lacks a section"
  assertTrue (anon.contains "aardvarks") "the anonymous edition's index lacks the results"
  assertTrue (!anon.contains "zebras") "the anonymous edition's index has the acknowledgments"
  assertTrue (!anon.contains "Paper--Acknowledgments") "the anonymous edition lists a left-out section"

#docs (Article) definitions "Definitions" :=
:::::::
```lean
def plain : Nat := 1

theorem «weird name» : True := trivial
```
:::::::

/-- Traverses an article and shows the anchors that its definitions in Lean code get. -/
def anchors (doc : Part Article) : IO Unit := do
  let impls := extension_impls% (genre := Article)
  let logger : Logger IO := { log _ _ _ := pure (), errors := pure #[], warnings := pure #[] }
  let (_, state) ← ((traverse doc {}).run impls).run logger
  for (name, id) in (state.definitionIds {}).toList do
    IO.println s!"{name}: {id}"

/-
Definitions get anchors for search results to link to, including names with spaces.
-/
/--
info: Verso.Tests.VersoArticle.Search.plain: Verso___Tests___VersoArticle___Search___plain
Verso.Tests.VersoArticle.Search.«weird name»: Verso___Tests___VersoArticle___Search____FLQQ_weird-name_FLQQ_
-/
#test_msgs in
#eval anchors definitions.toPart
