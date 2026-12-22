/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output

namespace Verso.Tests.VersoArticle.Driver

/-! Tests for building an article's editions with `articleMain`. -/

/--
A template that writes the article's body as TeX, with a comment that states which edition it is the result of.
-/
@[article_template]
def bodyOnly : Article.Template where
  build edition doc state outDir := do
    let tex : TeX.TeXT Article Article.BuildM (Array Output.TeX) := doc.content.mapM (·.toTeX)
    let (body, _) ← tex ({ headerLevel := none }, {}, state, {}) {}
    IO.FS.createDirAll outDir
    let file := outDir / "main.tex"
    IO.FS.writeFile file <| s!"% {edition.label}\n" ++ String.join (body.toList.map (·.asString))
    return file

/-- An edition that uses the test template. -/
def first : Article.Edition := { name := "first", label := "First", template := ``bodyOnly }

/-- Another edition that uses the test template. -/
def second : Article.Edition := { name := "second", label := "Second", template := ``bodyOnly }

#docs (Article) paper "Paper" :=
:::::::
%%%
editions := [first, second]
%%%

Text of the paper.
:::::::

#docs (Article) webOnly "Web Only" :=
:::::::
Text.
:::::::

/--
Runs the driver on an article in a fresh output directory, which is relative so that the driver's
messages are the same on every machine, and shows what it built.
-/
def build (doc : Part Article) (options : List String) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-driver"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← Article.articleMain doc (["--output", dir.toString] ++ options)
    IO.println s!"exit code: {code}"
    for name in ["first", "second", "acm"] do
      let file := dir / name / "main.tex"
      if ← file.pathExists then
        IO.println s!"{name}/main.tex:\n{← IO.FS.readFile file}"
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/-
Each edition is built in its own directory.
-/
/--
info: Built the edition `first`: .lake/test-output/article-driver/first/main.tex
Built the edition `second`: .lake/test-output/article-driver/second/main.tex
exit code: 0
first/main.tex:
% First
Text of the paper.


second/main.tex:
% Second
Text of the paper.

-/
#test_msgs in
#eval show IO Unit from do
  build paper.toPart []

/-
`--edition` builds only the selected edition.
-/
/--
info: Built the edition `second`: .lake/test-output/article-driver/second/main.tex
exit code: 0
second/main.tex:
% Second
Text of the paper.

-/
#test_msgs in
#eval show IO Unit from do
  build paper.toPart ["--edition", "second"]

/-
Selecting an edition that the article doesn't have is an error.
-/
/--
info: The article has no edition named `third`.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build paper.toPart ["--edition", "third"]

/-
An article that lists no editions has the HTML edition.
-/
/--
info: Built the edition `html`: .lake/test-output/article-driver/html/index.html
exit code: 0
-/
#test_msgs in
#eval show IO Unit from do
  build webOnly.toPart []

/-
`--edition` takes a comma-separated list of editions.
-/
/--
info: Built the edition `first`: .lake/test-output/article-driver/first/main.tex
Built the edition `second`: .lake/test-output/article-driver/second/main.tex
exit code: 0
first/main.tex:
% First
Text of the paper.


second/main.tex:
% Second
Text of the paper.

-/
#test_msgs in
#eval show IO Unit from do
  build paper.toPart ["--edition", "first,second"]

/-
An unknown option is rejected before anything is built.
-/
/--
info: Unknown flag `--bogus`.
Run `article -h` for further information.
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build paper.toPart ["--bogus"]

#docs (Article) duplicated "Duplicated" :=
:::::::
%%%
editions := [first, first, second]
%%%

Text.
:::::::

/-
Two editions with the same name are an error, and nothing is built.
-/
/--
info: The article has more than one edition named `first`. Give each edition its own name, because the name selects the edition and is the name of its output directory.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build duplicated.toPart []

#docs (Article) flaggedAnonymous "Flagged Anonymous" :=
:::::::
%%%
editions := [{ first with properties := first.properties.setBool `anonymous }]
%%%

Text.
:::::::

/-
Anonymity is the edition's field, so setting it as a property is an error, and nothing is built.
-/
/--
info: The edition `first` sets the flag `anonymous` in its properties. Set the edition's `anonymous` field instead, as in `.html (anonymous := true)`.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build flaggedAnonymous.toPart []

open Verso.Genre.Article in
/-- An author whose affiliation has no country. -/
def countryless : Author where
  name := "Pat Example"
  affiliation := ["Nowhere Institute"]

#docs (Article) noCountry "No Country" :=
:::::::
%%%
authors := [countryless]
editions := [.acmart (name := "acm")]
%%%

Text.
:::::::

/-
The acmart class requires a country for every affiliation, so an affiliation without one is an error
and the edition isn't written.
-/
/--
info: Building the edition `acm` failed: The affiliation “Nowhere Institute” of the author “Pat Example” has no country, which the acmart class requires.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build noCountry.toPart []

open Verso.Genre.Article in
#docs (Article) twoAbstracts "Two Abstracts" :=
:::::::
%%%
editions := [.latexArticle (name := "tex")]
%%%

:::abstract
The first abstract.
:::

:::abstract
The second abstract.
:::

Text.
:::::::

/-
An abstract that isn't at the start of the article's text is reported at its directive, and the
editions are built anyway.
-/
/--
info: src/tests/VersoTests/VersoArticle/Driver.lean:239:0-241:3: An article's abstract must be at the start of its text, before any other text or sections.
Built the edition `tex`: .lake/test-output/article-driver/tex/main.tex
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build twoAbstracts.toPart []

open Article in
#docs (Article) unaffiliatedEmail "Unaffiliated Email" :=
:::::::
%%%
authors := [{ name := "Ada Example", email := some "ada@example.org" }]
editions := [.lncs]
%%%

Text.
:::::::

/-
LNCS shows email addresses under institutes, so an author's email address without an affiliation
produces a warning. The edition is still built.
-/
/--
info: In the edition `lncs`: The author “Ada Example” has an email address but no affiliation, so LNCS can't show the address.
Built the edition `lncs`: .lake/test-output/article-driver/lncs/main.tex
exit code: 0
-/
#test_msgs in
#eval build unaffiliatedEmail.toPart []

#docs (Article) footnotes "Footnotes" :=
:::::::
%%%
editions := [first]
%%%

A claim[^note] and the same claim again[^note].

[^note]: The note.
:::::::

/-
Footnotes become margin notes before traversal, and margin notes are footnotes in TeX. Each use of a
footnote is a note of its own.
-/
/--
info: Built the edition `first`: .lake/test-output/article-driver/first/main.tex
exit code: 0
first/main.tex:
% First
A claim\footnote{The note.} and the same claim again\footnote{The note.}.

-/
#test_msgs in
#eval build footnotes.toPart []

open Verso.Genre.Article in
#docs (Article) noConcepts "No Concepts" :=
:::::::
%%%
editions := [.acmart (name := "acm") (options := .cameraReady)]
%%%

Text.
:::::::

/-
ACM's publications require CCS concepts and keywords, so a camera-ready copy without them is an
error.
-/
/--
info: Building the edition `acm` failed: The article has no ACM CCS concepts, which ACM requires in its publications. Add them, or set `requireConcepts := false` in the edition's options.
The article has no keywords, which ACM requires in its publications. Add them, or set `requireConcepts := false` in the edition's options.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval show IO Unit from do
  build noConcepts.toPart []

open Verso.Genre.Article in
#docs (Article) conceptsNotRequired "Concepts Not Required" :=
:::::::
%%%
editions := [
  .acmart (name := "acm-preprint"),
  .acmart (name := "acm-submission") (options := .submission),
  .acmart (name := "acm-unchecked") (options := { AcmartOptions.cameraReady with requireConcepts := false })]
%%%

Text.
:::::::

/-
Preprints and copies for review don't need CCS concepts or keywords, and the requirement can be
turned off.
-/
/--
info: Built the edition `acm-preprint`: .lake/test-output/article-driver/acm-preprint/main.tex
Built the edition `acm-submission`: .lake/test-output/article-driver/acm-submission/main.tex
Built the edition `acm-unchecked`: .lake/test-output/article-driver/acm-unchecked/main.tex
exit code: 0
-/
#test_msgs in
#eval show IO Unit from do
  build conceptsNotRequired.toPart []

/-
Each concept is in the CCSXML block for ACM's metadata, and in a `\ccsdesc` with its significance.
-/
/--
info: \begin{CCSXML}
<ccs2012>
 <concept>
  <concept_id>10011007.10011006.10011008.10011009.10011012</concept_id>
  <concept_desc>Software and its engineering~Functional languages</concept_desc>
  <concept_significance>500</concept_significance>
 </concept>
 <concept>
  <concept_id>1.2</concept_id>
  <concept_desc>Theory &amp; practice~Types</concept_desc>
  <concept_significance>100</concept_significance>
 </concept>
</ccs2012>
\end{CCSXML}
\ccsdesc[500]{Software and its engineering~Functional languages}
\ccsdesc[100]{Theory \& practice~Types}
-/
#test_msgs in
#eval IO.println <| Article.ccsToTeX [
  { id := "10011007.10011006.10011008.10011009.10011012",
    path := ["Software and its engineering", "Functional languages"], significance := .high },
  { id := "1.2", path := ["Theory & practice", "Types"], significance := .low }] |>.asString
