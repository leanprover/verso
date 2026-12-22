/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle
import VersoTests.CheckTeX

open Verso Doc Genre Stem Output
open Errata
open Verso.Tests (checkTeXBuilds)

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
def custom : Article.Edition := { name := "custom", label := "Custom", template := ``customTemplate }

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
def linesWith (file : System.FilePath) (needles : List String) : IO (List String) := do
  if !(← file.pathExists) then return [s!"{file} is missing"]
  let text ← IO.FS.readFile file
  return text.splitOn "\n" |>.filter fun line => needles.any (line.contains ·)

/-- Builds an article in a fresh output directory and shows its citation-related output. -/
def build (doc : Part Article) (editions : List String) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-citations"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← Article.articleMain doc ["--output", dir.toString]
    IO.println s!"exit code: {code}"
    for name in editions do
      if ← (dir / name / "main.tex").pathExists then
        let lines ← linesWith (dir / name / "main.tex")
          ["cite", "bibliography", "appendix", "section{", "biblatex", "natbib", "addbibresource"]
        IO.println s!"{name}/main.tex:\n{"\n".intercalate lines}"
      let page := dir / name / "index.html"
      if ← page.pathExists then
        let html ← IO.FS.readFile page
        let position (needle : String) : Option Nat :=
          match html.splitOn needle with
          | before :: _ :: _ => some before.length
          | _ => none
        let heading := position "<h2 id=\"bibliography\">References"
        let placed : Bool := match heading, position "<h2 id=\"Paper--Proofs\">" with
          | some h, some p => decide (h < p)
          | _, _ => false
        let entries := (html.splitOn "<li id=\"--ref-").length - 1
        IO.println s!"{name}/index.html: bibliography before appendices: {placed}, entries: {entries}"
      let bib := dir / name / "verso-works-cited.bib"
      if ← bib.pathExists then
        let keys := (← IO.FS.readFile bib).splitOn "\n" |>.filter (·.startsWith "@")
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
acm/verso-works-cited.bib: [@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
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
acm-biblatex/verso-works-cited.bib: [@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
web/index.html: bibliography before appendices: true, entries: 2
-/
#test_msgs in
#eval build paper.toPart ["acm", "acm-biblatex", "web"]

/--
info: Built the edition `lncs`: .lake/test-output/article-citations/lncs/main.tex
exit code: 0
lncs/main.tex:
Lamport~\cite{Verso.Tests.VersoArticle.Citations.lamport94} describes LaTeX.
Knuth~\cite{Verso.Tests.VersoArticle.Citations.knuth84}, Lamport~\cite[{on typesetting}]{Verso.Tests.VersoArticle.Citations.lamport94} wrote about typesetting.
\bibliographystyle{splncs04}
\bibliography{verso-works-cited}
lncs/verso-works-cited.bib: [@article{Verso.Tests.VersoArticle.Citations.knuth84,, @book{Verso.Tests.VersoArticle.Citations.lamport94,]
-/
#test_msgs in
#eval build textualInLncs.toPart ["lncs"]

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
lncs/verso-works-cited.bib: [@article{Verso.Tests.VersoArticle.Citations.knuth84,]
-/
#test_msgs in
#eval build authorYearLncs.toPart ["lncs"]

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
def webLinksStayOnPage : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain webLinks.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  assertTrue (page.contains "href=\"#--ref-Verso___Tests___VersoArticle___Citations___knuth84\"")
    "the citation doesn't link to its entry on the page"
  assertTrue (page.contains "href=\"#--citation-") "the entry doesn't link back on the page"
  assertTrue (!page.contains "href=\"/#") "a link leads to the root of the site"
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
def abstractCitationsGetBibliography : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain abstractCitation.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
  assertContains "\\bibliography{verso-works-cited}" tex
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  assertContains "<li id=\"--ref-" page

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
def draftCitationsGetNoBibliography : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain draftCitation.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let tex ← IO.FS.readFile (dir / "acm" / "main.tex")
  assertNotContains "\\bibliography" tex
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  assertNotContains "id=\"bibliography\"" page
  assertNotContains "References" page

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
def customTemplateBibliographyOnce : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain customCitation.toPart ["--output", dir.toString]
    (templates := (article_templates%).insert ``customTemplate customTemplate)
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let tex ← IO.FS.readFile (dir / "custom" / "main.tex")
  assertBEq 2 (tex.splitOn "\\printbibliography").length

/--
A citation in a section heading appears once with its identifier and link: the table of contents
shows its text without them.
-/
@[test]
def citationInHeadingOnce : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain citationInHeading.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  let anchor := "id=\"--citation-Verso___Tests___VersoArticle___Citations___knuth84\""
  assertBEq 2 (page.splitOn anchor).length
  assertContains "Following <span class=\"citation-in-text\"><span>Knuth (1984)</span></span></a>" page

/-- An article that cites two different references under one name. -/
def conflictingCitations : Part Article :=
  let cite (r : Stem.Reference) : Doc.Inline Article :=
    .other (Stem.Inline.cite #[(`clash, r)] .parenthetical) #[]
  { title := #[.text "Conflicting citations"], titleString := "Conflicting citations",
    metadata := some { editions := [web] },
    content := #[.para #[cite knuth84, .text " and ", cite lamport94]], subParts := #[] }

/-- Citing two different references under one name fails the edition. -/
@[test]
def conflictingCitationsFail : Test := IO.FS.withTempDir fun dir => do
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
def entriesShowDetails : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain entryDetails.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  assertContains ("Jane Smith and John Doe, 2025. <span class=\"reference-name opens-details\">“A Paper”</span>. In <em>Proceedings of the Workshop</em>. " ++
    "Edited by Ann Editor. New York: ACM. pp. 12–34.</button>") page
  assertContains ("Leslie Lamport, 1994. <span class=\"reference-name opens-details\"><em>LaTeX: A Document Preparation System</em></span>. " ++
    "Translated by T. Ranslator. 2nd edition. Reading, MA: Addison-Wesley.</button>") page
  assertContains "The Lean Developers, 2026. <span class=\"reference-name opens-details\"><em>Lean</em></span>. Version 4.38.0.</button>" page
  assertContains "<a href=\"https://doi.org/10.5555/abc_def\">10.5555/abc_def</a>" page
  assertContains "<a href=\"https://arxiv.org/abs/2501.00001\">2501.00001 [cs.PL]</a>" page
  assertContains "<span class=\"label\">ISBN</span><span class=\"value\">0-201-52983-1</span>" page
  assertContains "<a href=\"https://lean-lang.org\">https://lean-lang.org</a>" page
  assertContains "<span class=\"label\">Accessed</span><span class=\"value\">21 December 2026</span>" page
  -- A button can't contain links.
  for button in (page.splitOn "<button type=\"button\" class=\"reference-entry\"").drop 1 do
    let inside := (button.splitOn "</button>").head!
    assertNotContains "<a " inside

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
def compileEditions (doc : Part Article) (editions : List String) : Test :=
  IO.FS.withTempDir fun dir => do
    let code ← Article.articleMain doc ["--output", dir.toString]
    assertTrue (code == 0) s!"the driver failed with exit code {code}"
    for name in editions do
      checkTeXBuilds (dir / name)

/-- Every TeX edition builds with its template's citation backend. Runs under `--check-tex`. -/
@[test]
def editionsCompile : Test := do
  if ← flag "check-tex" then
    compileEditions everyTemplate.toPart
      ["acm", "acm-biblatex", "amsart", "article"]
    compileEditions numberedLncs.toPart ["lncs"]

/--
info: In the edition `acm`: acmart with natbib can't express full citations (`citehere`). It supports textual citations (`citet`), parenthetical citations (`citep`). Set `natbib := false` in the acmart options to cite with biblatex, which supports full citations.
Built the edition `acm`: .lake/test-output/article-citations/acm/main.tex
An error was encountered!
exit code: 1
acm/main.tex:
\bibliographystyle{ACM-Reference-Format}
\bibliography{verso-works-cited}
acm/verso-works-cited.bib: [@book{Verso.Tests.VersoArticle.Citations.lamport94,]
-/
#test_msgs in
#eval build fullInAcm.toPart ["acm"]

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
def importErrorsFailOutput : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain citesBroken.toPart ["--output", dir.toString]
  assertTrue (code != 0) "the driver succeeded"

/--
A citation that allows import errors renders only the parts of the entry that were understood: both
the web edition and the TeX edition's database have the field's text without its commands.
-/
@[test]
def importErrorsAllowed : Test := IO.FS.withTempDir fun dir => do
  let code ← Article.articleMain allowsBroken.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "web" / "index.html")
  assertContains "“Uses x here”" page
  let bib ← IO.FS.readFile (dir / "acm" / "verso-works-cited.bib")
  assertContains "title = {Uses {x} here}" bib
  assertNotContains "frobnicate" bib

end Warned

