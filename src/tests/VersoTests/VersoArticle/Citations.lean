/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle
import VersoTests.CheckTeX
import VersoUtil.Strings

open Verso Doc Genre Stem Output
open Errata
open Verso.Tests (checkTeXBuilds)
open Verso.Strings (intercalate)

namespace Verso.Tests.VersoArticle.Citations

/-! Tests that each edition of an article renders citations with its template's renderer. -/

set_option guard_msgs.diff true

bibtex_database "../../bibtex/citations.bib"

/-- An ACM edition, which cites with natbib. -/
def acm : Article.Edition := .acmart (name := "acm") (options := { nonacm := true })

/-- An ACM edition that cites with biblatex. -/
def acmBiblatex : Article.Edition :=
  .acmart (name := "acm-biblatex") (options := { nonacm := true, natbib := false })

/-- An LNCS edition, which numbers its citations. -/
def lncs : Article.Edition := .lncs (name := "lncs")

/-- A web edition. -/
def web : Article.Edition := .html (name := "web")

open Verso.Output in
/--
A template that keeps the defaults for citations and the bibliography section, and writes the
article's sections as TeX.
-/
def customTemplate : Article.Template where
  build _ doc state outDir := do
    let tex ← Article.renderArticleTeX doc state
    IO.FS.createDirAll outDir
    IO.FS.writeFile (outDir / "main.tex") (TeX.seq (tex.body ++ tex.sections)).asString
    return outDir / "main.tex"

/-- An edition that uses {name}`customTemplate`. -/
def custom : Article.Edition := {
  name := "custom"
  label := "Custom"
  template := ``customTemplate
}

#docs (Article) paper "Paper" :=
:::::::
%%%
editions := [acm, acmBiblatex, web]
%%%

Literate programming {citep knuth84}[] interleaves prose and code.
{citet lamport94}[] describes LaTeX.

# Details

More text.

# Proofs
%%%
appendix := true
%%%

Appendix text.
:::::::

#docs (Article) textualInLncs "Textual citations in LNCS" :=
:::::::
%%%
editions := [lncs]
%%%

{citet lamport94}[] describes LaTeX.
{citet knuth84 lamport94}[on typesetting] wrote about typesetting.
:::::::

#docs (Article) fullInAcm "Full citations in ACM" :=
:::::::
%%%
editions := [acm]
%%%

{citehere lamport94}[]
:::::::

/-- The lines of a file that contain any of some strings. -/
def linesWith (file : System.FilePath) (needles : Array String) : IO (Array String) := do
  if !(← file.pathExists) then return #[s!"{file} is missing"]
  let text ← IO.FS.readFile file
  return (text.split '\n').fold (init := #[]) fun lines line =>
    if needles.any (line.contains ·) then lines.push line.copy else lines

/-- The number of times that a string occurs in a text. -/
def occurrences (text needle : String) : Nat :=
  (text.split needle).fold (init := 0) (fun n _ => n + 1) - 1

/-- The values of an attribute on an HTML page, such as {lit}`id`. -/
def attributeValues (page attr : String) : Array String :=
  (page.split s!" {attr}=\"").drop 1
    |>.fold (init := #[]) fun values piece => values.push (piece.takeWhile (· != '"')).copy

/-- Checks that no two elements of an HTML page have the same identifier. -/
def assertIdsUnique (page : String) : TestM Unit := do
  let mut seen : Std.HashSet String := {}
  for id in attributeValues page "id" do
    assertTrue (! seen.contains id) s!"the identifier `{id}` is used twice"
    seen := seen.insert id

/-- Builds an article in a fresh output directory and shows its citation-related output. -/
def build (doc : Part Article) (editions : Array String) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-citations"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← Article.articleMain doc ["--output", dir.toString]
    IO.println s!"exit code: {code}"
    for name in editions do
      if ← (dir / name / "main.tex").pathExists then
        let lines ←
          linesWith (dir / name / "main.tex") #[
            "cite", "bibliography", "appendix", "section{", "biblatex", "natbib", "addbibresource"
          ]
        IO.println s!"{name}/main.tex:\
          \n{intercalate "\n" lines}"
      let page := dir / name / "index.html"
      if ← page.pathExists then
        let html ← IO.FS.readFile page
        let position (needle : String) : Option Nat := (html.find? needle).map (·.offset.byteIdx)
        let placed : Bool :=
          match position "<ul class=\"works-cited\">", position "Appendix text." with
          | some h, some p => decide (h < p)
          | _, _ => false
        let entries := occurrences html "<details class=\"cited-from\">"
        IO.println
          s!"{name}/index.html: bibliography before appendices: {placed}, entries: {entries}"
      let bib := dir / name / "verso-works-cited.bib"
      if ← bib.pathExists then
        let keys :=
          ((← IO.FS.readFile bib).split '\n').fold (init := #[]) fun keys line =>
            if line.startsWith "@" then keys.push line.copy else keys
        IO.println s!"{name}/verso-works-cited.bib: {keys}"
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/--
info: Built the edition `acm`: .lake/test-output/article-citations/acm/main.tex
Built the edition `acm-biblatex`: .lake/test-output/article-citations/acm-biblatex/main.tex
Built the edition `web`: .lake/test-output/article-citations/web/index.html
exit code: 0
acm/main.tex:
Literate programming \citep{Verso.Tests.VersoArticle.Citations.knuth84} interleaves prose and code.
\citet{Verso.Tests.VersoArticle.Citations.lamport94} describes LaTeX.
\section{Details}\label{Paper----Details}
\bibliographystyle{ACM-Reference-Format}
\bibliography{verso-works-cited}
\appendix
\section{Proofs}\label{Paper----Proofs}
acm/verso-works-cited.bib: #[@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
acm-biblatex/main.tex:
\documentclass[acmsmall,nonacm,natbib=false]{acmart}
\usepackage[backend=biber,style=acmauthoryear,backref=true,useprefix=true]{biblatex}
\addbibresource{verso-works-cited.bib}
Literate programming \parencite{Verso.Tests.VersoArticle.Citations.knuth84} interleaves prose and code.
\textcite{Verso.Tests.VersoArticle.Citations.lamport94} describes LaTeX.
\section{Details}\label{Paper----Details}
\printbibliography
\appendix
\section{Proofs}\label{Paper----Proofs}
acm-biblatex/verso-works-cited.bib: #[@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
web/index.html: bibliography before appendices: true, entries: 2
-/
#test_msgs in
#eval build paper.toPart #["acm", "acm-biblatex", "web"]

/--
info: Built the edition `lncs`: .lake/test-output/article-citations/lncs/main.tex
exit code: 0
lncs/main.tex:
Lamport~\cite{Verso.Tests.VersoArticle.Citations.lamport94} describes LaTeX.
Knuth~\cite{Verso.Tests.VersoArticle.Citations.knuth84}, Lamport~\cite[{on typesetting}]{Verso.Tests.VersoArticle.Citations.lamport94} wrote about typesetting.
\bibliographystyle{splncs04}
\bibliography{verso-works-cited}
lncs/verso-works-cited.bib: #[@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
-/
#test_msgs in
#eval build textualInLncs.toPart #["lncs"]

#docs (Article) authorYearLncs "Author-year LNCS" :=
:::::::
%%%
editions := [.lncs (name := "lncs") (options := { citeAuthorYear := true })]
%%%

Literate programming {citep knuth84}[] interleaves prose and code.
:::::::

/--
info: In the edition `lncs`: llncs with `citeAuthorYear` can't cite references from Verso. Remove `citeAuthorYear` from the LNCS options to cite with numbers in Springer's style.
Built the edition `lncs`: .lake/test-output/article-citations/lncs/main.tex
An error was encountered!
exit code: 1
lncs/main.tex:
\documentclass[runningheads,citeauthoryear]{llncs}
lncs/verso-works-cited.bib: #[@article{Verso.Tests.VersoArticle.Citations.knuth84,]
-/
#test_msgs in
#eval build authorYearLncs.toPart #["lncs"]

#docs (Article) webLinks "Web links" :=
:::::::
%%%
editions := [web]
%%%

# Intro

Literate programming {citep knuth84}[] interleaves prose and code.
:::::::

/--
A web edition links citations to their entries and entries back to their citations with links that
stay on the page, and says which section cites each work.
-/
@[test]
def webLinksStayOnPage : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain webLinks.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    -- The citation links to its entry, and the entry links back to the citation.
    let ids := attributeValues page "id"
    let targets :=
      (attributeValues page "href").filterMap fun href =>
        if href.startsWith "#" then some (href.drop 1).copy else none
    assertTrue (targets.size ≥ 2) s!"the page has the on-page links {targets}"
    for target in targets do
      assertTrue (ids.contains target) s!"the link to `{target}` has no target on the page"
    assertTrue (! page.contains "href=\"/#") "a link leads to the root of the site"
    assertTrue (page.contains ">1. Intro</a>") "the entry doesn't name the citing section"

open Verso.Genre.Article in
#docs (Article) abstractCitation "Abstract citation" :=
:::::::
%%%
editions := [acm, web]
%%%

:::abstract
Literate programming {citep knuth84}[] interleaves prose and code.
:::

# Intro

Text without citations.
:::::::

/-- An article that cites works only in its abstract still gets its bibliography. -/
@[test]
def abstractCitationsGetBibliography : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain abstractCitation.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
    assertContains "\\bibliography{verso-works-cited}" tex
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    assertContains "<ul class=\"works-cited\">" page

#docs (Article) draftCitation "Draft citation" :=
:::::::
%%%
editions := [acm, web]
%%%

# Intro

:::draft
Literate programming {citep knuth84}[] interleaves prose and code.
:::
:::::::

/-- An article whose citations are all in draft-only content gets no bibliography outside drafts. -/
@[test]
def draftCitationsGetNoBibliography : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain draftCitation.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
    assertNotContains "\\bibliography" tex
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    assertNotContains "<ul class=\"works-cited\">" page
    assertNotContains "References" page

/-- An article that cites a work and has its bibliography in draft-only content. -/
def draftBibliography : Part Article :=
  let doc := abstractCitation.toPart
  let bibliography : Doc.Block Article := .other (StemGenre.ofBlock Stem.Block.bibliography) #[]
  {
    doc with
    content := doc.content.push (.other (StemGenre.ofBlock Stem.Block.draft) #[bibliography])
  }

/-- A draft of an article with its bibliography in draft-only content has one bibliography. -/
@[test]
def draftBibliographyOnce : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain draftBibliography ["--output", dir.toString, "--draft"]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
    assertBEq 1 (occurrences tex "\\bibliography{verso-works-cited}")

/-- A conference paper with editors, pages, a DOI and an arXiv eprint. -/
def workshopPaper : Stem.Reference where
  type := .inproceedings
  author := "Smith, Jane and John Doe"
  title := inlines!"A Paper"
  booktitle := inlines!"Proceedings of the Workshop"
  editor := "Ann Editor"
  publisher := "ACM"
  location := "New York"
  pages := "12--34"
  date := 2025
  doi := "10.5555/abc_def"
  eprint := some { id := "2501.00001", archive := some "arXiv", primaryClass := some "cs.PL" }

/-- A translated book in its second edition. -/
def translatedBook : Stem.Reference where
  type := .book
  author := "Leslie Lamport"
  title := inlines!"LaTeX"
  subtitle := inlines!"A Document Preparation System"
  translator := "T. Ranslator"
  edition := 2
  publisher := "Addison-Wesley"
  location := "Reading, MA"
  date := 1994
  isbn := "0-201-52983-1"

/-- Software with a version and an address that was accessed on a date. -/
def leanSoftware : Stem.Reference where
  type := .software
  author := "The Lean Developers"
  title := inlines!"Lean"
  version := inlines!"4.38.0"
  url := "https://lean-lang.org"
  urldate := some { start := { year := 2026, month := some 12, day := some 21 } }
  date := 2026

#docs (Article) citationInHeading "A citation in a heading" :=
:::::::
%%%
editions := [web]
%%%

# Following {citet knuth84}[]

Text.
:::::::

#docs (Article) customCitation "Custom template" :=
:::::::
%%%
editions := [custom]
%%%

# Intro

Following {citet knuth84}[].
:::::::

/-- A template that keeps the default bibliography section gets the bibliography once. -/
@[test]
def customTemplateBibliographyOnce : Test :=
  IO.FS.withTempDir fun dir => do
    let code ←
      Article.articleMain customCitation.toPart ["--output", dir.toString]
        (templates := (article_templates%).insert ``customTemplate customTemplate)
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "custom" / "main.tex")
    assertBEq 1 (occurrences tex "\\printbibliography")

/--
A citation in a section heading appears once with its identifier and link: the table of contents
shows its text without them.
-/
@[test]
def citationInHeadingOnce : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain citationInHeading.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    assertIdsUnique page
    assertContains "Following <span class=\"citation-in-text\"><span>Knuth (1984)</span></span></a>"
      page

/-- An article that cites two different references under one name. -/
def conflictingCitations : Part Article :=
  let cite (r : Stem.Reference) : Doc.Inline Article :=
    .other (Stem.Inline.cite #[(`clash, r)] .parenthetical) #[]
  {
    title := #[.text "Conflicting citations"]
    titleString := "Conflicting citations"
    metadata := some { editions := [web] }
    content := #[.para #[cite knuth84, .text " and ", cite lamport94]]
    subParts := #[]
  }

/-- Citing two different references under one name fails the edition. -/
@[test]
def conflictingCitationsFail : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain conflictingCitations ["--output", dir.toString]
    assertTrue (code != 0) "the driver succeeded"

#docs (Article) entryDetails "Entry details" :=
:::::::
%%%
editions := [web]
%%%

# Intro

Works {citep workshopPaper}[], {citep translatedBook}[] and {citep leanSoftware}[].
:::::::

/--
Bibliography entries show what identifies each work, and each entry opens a popover with the work's
complete details and its identifiers as links.
-/
@[test]
def entriesShowDetails : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain entryDetails.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    assertContains
      ("Jane Smith and John Doe, 2025. <span class=\"reference-name opens-details\">“A \
          Paper”</span>. In <em>Proceedings of the Workshop</em>. "
        ++ "Edited by Ann Editor. New York: ACM. pp. 12–34.</button>")
      page
    assertContains
      ("Leslie Lamport, 1994. <span class=\"reference-name opens-details\"><em>LaTeX: A Document \
          Preparation System</em></span>. "
        ++ "Translated by T. Ranslator. 2nd edition. Reading, MA: Addison-Wesley.</button>")
      page
    assertContains
      "The Lean Developers, 2026. <span class=\"reference-name \
        opens-details\"><em>Lean</em></span>. Version 4.38.0.</button>"
      page
    assertContains "<a href=\"https://doi.org/10.5555/abc_def\">10.5555/abc_def</a>" page
    assertContains "<a href=\"https://arxiv.org/abs/2501.00001\">2501.00001 [cs.PL]</a>" page
    assertContains "<span class=\"label\">ISBN</span><span class=\"value\">0-201-52983-1</span>"
      page
    assertContains "<a href=\"https://lean-lang.org\">https://lean-lang.org</a>" page
    assertContains
      "<span class=\"label\">Accessed</span><span class=\"value\">21 December 2026</span>" page
    -- A button can't contain links.
    let mut afterButton := false
    for piece in page.split "<button type=\"button\" class=\"reference-entry\"" do
      if afterButton then
        let piece := piece.copy
        assertNotContains "<a " (piece.sliceTo (piece.find "</button>")).copy
      afterButton := true

#docs (Article) everyTemplate "Every template" :=
:::::::
%%%
editions := [acm, acmBiblatex, .amsart (name := "amsart"), .latexArticle (name := "article")]
%%%

Literate programming {citep knuth84}[] interleaves prose and code.
{citet lamport94}[] describes LaTeX, and {citet identifiers}[] has a DOI and an address.

# Proofs
%%%
appendix := true
%%%

Appendix text.
:::::::

#docs (Article) numberedLncs "Numbered LNCS" :=
:::::::
%%%
editions := [lncs]
%%%

Literate programming {citep knuth84}[] interleaves prose and code, as {citep lamport94}[] describes.
An article {citep identifiers}[] has a DOI and an address.
:::::::

/--
Builds an article's editions and checks that each one's TeX builds into a PDF whose citations
resolve.
-/
def compileEditions (doc : Part Article) (editions : Array String) : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain doc ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    for name in editions do
      checkTeXBuilds (dir / name)

/-- Every TeX edition builds with its template's citation backend. Runs under `--check-tex`. -/
@[test]
def editionsCompile : Test := do
  if ← flag "check-tex" then
    compileEditions everyTemplate.toPart #["acm", "acm-biblatex", "amsart", "article"]
    compileEditions numberedLncs.toPart #["lncs"]

/--
info: In the edition `acm`: acmart with natbib can't express full citations (`citehere`). It supports textual citations (`citet`), parenthetical citations (`citep`). Set `natbib := false` in the acmart options to cite with biblatex, which supports full citations.
Built the edition `acm`: .lake/test-output/article-citations/acm/main.tex
An error was encountered!
exit code: 1
acm/main.tex:
\bibliographystyle{ACM-Reference-Format}
\bibliography{verso-works-cited}
acm/verso-works-cited.bib: #[@book{Verso.Tests.VersoArticle.Citations.lamport94,]
-/
#test_msgs in
#eval build fullInAcm.toPart #["acm"]

/-- A work whose name differs from that of {name}`Foo` only in letter case. -/
def foo : Stem.Reference where
  type := .misc
  author := "A. Writer"
  title := inlines!"Lower"
  date := 2020

/-- A work whose name differs from that of {name}`foo` only in letter case. -/
def Foo : Stem.Reference where
  type := .misc
  author := "B. Writer"
  title := inlines!"Upper"
  date := 2021

#docs (Article) caseKeys "Keys that differ in letter case" :=
:::::::
%%%
editions := [acm]
%%%

Both {citep foo}[] and {citep Foo}[].
:::::::

/--
Names that differ only in letter case get BibTeX keys that differ in more than letter case, in both
the citations and the BibTeX file.
-/
@[test]
def caseKeysDiffer : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain caseKeys.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
    let bib ← IO.FS.readFile (dir / "acm" / "verso-works-cited.bib")
    let ns := "Verso.Tests.VersoArticle.Citations"
    -- `Foo` comes before `foo` in the order of names.
    for key in #[s!"{ns}.Foo", s!"{ns}.foo_2"] do
      assertContains s!"\{{key}}" tex
      assertContains s!"\{{key}," bib

/-- A work whose only Greek letter is in its title. -/
def lambdaWork : Stem.Reference where
  type := .misc
  author := "A. Writer"
  title := inlines!"Typed λ-calculus"
  date := 2020

#docs (Article) lambdaTitle "A Greek letter in a cited title" :=
:::::::
%%%
editions := [.latexArticle (name := "article") (options := { engine := .pdflatex })]
%%%

Following {citep lambdaWork}[].
:::::::

/--
A character that appears only in a cited work builds with pdfLaTeX, because the font setup also
reads the BibTeX file. Runs under `--check-tex`.
-/
@[test]
def citedCharactersCompile : Test := do
  if ← flag "check-tex" then
    compileEditions lambdaTitle.toPart #["article"]

namespace JaneResearcher

/-- A work in a namespace that identifies an author of the article that cites it. -/
def ownWork : Stem.Reference where
  type := .misc
  author := "J. Researcher"
  title := inlines!"Earlier work"
  date := 2019
  fields := #[
    ("ids", inlines!"JaneResearcherDraft"),
    ("local-file", inlines!"/Users/jane/papers/notes.pdf")
  ]

end JaneResearcher

#docs (Article) anonymousLabels "Citation labels in anonymous editions" :=
:::::::
%%%
editions := [
  .html (name := "html") (anonymous := true),
  .acmart (name := "acm") (options := { nonacm := true, anonymous := true })
]
%%%

Both {citep JaneResearcher.ownWork}[] and {citet foo}[], then {citep JaneResearcher.ownWork}[] again.
:::::::

/--
The labels of citations in anonymous editions don't contain the names of the cited constants, so the
names of namespaces and modules don't identify the authors. The fields that Verso doesn't interpret
are left out, since they can contain anything.
-/
@[test]
def anonymousLabelsHidden : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain anonymousLabels.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let html ← IO.FS.readFile (dir / "html" / "index.html")
    let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
    let bib ← IO.FS.readFile (dir / "acm" / "verso-works-cited.bib")
    for (file, text) in #[("HTML", html), ("TeX", tex), ("BibTeX", bib)] do
      assertTrue (! text.contains "JaneResearcher") s!"the {file} output names the namespace"
    assertTrue (! bib.contains "notes.pdf") "the BibTeX output has a field that isn't interpreted"
    assertContains "{work1," bib
    assertContains "{work2," bib

/-! # Entries that can't be imported completely -/

namespace Reported

/--
error: ../../bibtex/broken.bib:5:2: `broken`: The field `title`: the TeX command `\frobnicate` isn't known
---
error: ../../bibtex/broken.bib:13:2: `badyear`: The field `year`: `circa 1900` isn't a number
-/
#test_msgs in
bibtex_database (onImportError := .error) "../../bibtex/broken.bib"

/-- An entry that can't be read completely is still defined. -/
example : Stem.Reference := broken

end Reported

namespace Silent

#test_msgs in
bibtex_database (onImportError := .silent) "../../bibtex/broken.bib"

end Silent

namespace Warned

/--
warning: 2 entries couldn't be read completely: `broken`, `badyear`
-/
#test_msgs in
bibtex_database "../../bibtex/broken.bib"

/--
warning: 'Verso.Tests.VersoArticle.Citations.Warned.broken' couldn't be imported completely:
  ../../bibtex/broken.bib:5:2: `broken`, field `title`: the TeX command `\frobnicate` isn't known (imported at Citations.lean)

Hint: Cite only the parts of the entry that were understood
  broken ̲+̲a̲l̲l̲o̲w̲I̲m̲p̲o̲r̲t̲E̲r̲r̲o̲r̲s̲
-/
#test_msgs in
#docs (Article) citesBroken "Cites a broken entry" :=
:::::::
%%%
editions := [acm, web]
%%%

A broken entry {citep broken}[] and a fine one {citep fine}[].
:::::::

#test_msgs in
#docs (Article) allowsBroken "Allows a broken entry" :=
:::::::
%%%
editions := [acm, web]
%%%

A broken entry {citep broken +allowImportErrors}[] and a fine one {citep fine}[].
:::::::

/-- Citing an entry that can't be read completely fails each edition that includes the citation. -/
@[test]
def importErrorsFailOutput : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain citesBroken.toPart ["--output", dir.toString]
    assertTrue (code != 0) "the driver succeeded"

/--
A citation that allows import errors renders only the parts of the entry that were understood: both
the web edition and the TeX edition's database have the field's text without its commands.
-/
@[test]
def importErrorsAllowed : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain allowsBroken.toPart ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    let page ← IO.FS.readFile (dir / "web" / "index.html")
    assertContains "“Uses x here”" page
    let bib ← IO.FS.readFile (dir / "acm" / "verso-works-cited.bib")
    assertContains "title = {Uses {x} here}" bib
    assertNotContains "frobnicate" bib

end Warned
