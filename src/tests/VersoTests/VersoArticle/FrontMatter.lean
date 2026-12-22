/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Doc Genre Stem

namespace Verso.Tests.VersoArticle.FrontMatter

/-! Tests for the front matter of editions. -/

open Article

def university : Affiliation := { institution := "Example University", country := some "Denmark" }

def society : Affiliation := { institution := "Lighthouse Keepers' Mutual Society" }

def ada : Author :=
  { name := "Ada Example", email := some "ada@example.org", affiliation := [university, society] }

def grace : Author :=
  { name := "Grace Example", kind := .person (orcid := some "0000-0002-1825-0097"),
    affiliation := [university], notes := [.corresponding] }

/-
Each name opens its details and is followed by the numbers of its affiliations, which are listed once.
-/
/--
info: <div class="front-authors"><p class="authors"><span class="author"><button type="button" class="author-name opens-details" popovertarget="author-1-details" style="anchor-name: --author-1">Ada Example</button><sup class="affiliation-markers">1,2</sup></span> and <span class="author"><button type="button" class="author-name opens-details" popovertarget="author-2-details" style="anchor-name: --author-2">Grace Example</button><sup class="affiliation-markers">1</sup><a class="orcid" href="https://orcid.org/0000-0002-1825-0097" aria-label="ORCID iD 0000-0002-1825-0097"><img src="d/orcid-id.svg" alt width="16" height="16"/></a></span></p><ol class="affiliations"><li><sup>1</sup> Example University, Denmark</li><li><sup>2</sup> Lighthouse Keepers' Mutual Society</li></ol><div id="author-1-details" class="author-details" popover="auto" style="position-anchor: --author-1"><p class="author-details-name">Ada Example</p><ul><li><span class="label">Email</span> <a href="mailto:ada@example.org">ada@example.org</a></li></ul><a href="#author-1">Authors</a></div><div id="author-2-details" class="author-details" popover="auto" style="position-anchor: --author-2"><p class="author-details-name">Grace Example</p><ul><li><span class="label">ORCID</span> <a href="https://orcid.org/0000-0002-1825-0097">0000-0002-1825-0097</a></li><li>Corresponding author.</li></ul><a href="#author-2">Authors</a></div></div>
-/
#test_msgs in
#eval IO.println (authorsHtml "d" [ada, grace]).render

/-
Authors who share their only affiliation have no markers, and the affiliation is shown once.
-/
/--
info: <p class="authors"><span class="author"><button type="button" class="author-name opens-details" popovertarget="author-1-details" style="anchor-name: --author-1">Grace Example</button><a class="orcid" href="https://orcid.org/0000-0002-1825-0097" aria-label="ORCID iD 0000-0002-1825-0097"><img src="d/orcid-id.svg" alt width="16" height="16"/></a></span>, <span class="author"><button type="button" class="author-name opens-details" popovertarget="author-2-details" style="anchor-name: --author-2">Bo Example</button></span>, and <span class="author"><button type="button" class="author-name opens-details" popovertarget="author-3-details" style="anchor-name: --author-3">Cy Example</button></span></p><p class="affiliations">Example University, Denmark</p>
-/
#test_msgs in
#eval do
  let html := (authorsHtml "d" [grace, { name := "Bo Example", affiliation := [university] },
    { name := "Cy Example", affiliation := [university] }]).render
  let start := "<div class=\"front-authors\">".length
  IO.println ((html.splitOn "<div id=\"author-1-details\"").head!.drop start).copy

/-- An HTML edition that leaves out identifying content. -/
def anonymous : Edition :=
  .html (name := "anonymous") (options := { baseUrl := some "https://example.org/paper" })
    (anonymous := true)

/-- Anonymous editions of each TeX template. -/
def anonymousTeX : List Edition := [
  .latexArticle (name := "article") (anonymous := true),
  .amsart (name := "amsart") (anonymous := true),
  .lncs (name := "lncs") (anonymous := true),
  .acmart (name := "acm") (options := .submission)
]

#docs (Article) paper "Paper" :=
:::::::
%%%
authors := [ada, grace]
venue := some "Proceedings of the Workshop"
editions := anonymous :: anonymousTeX
%%%

The paper's text.
:::::::

/--
An anonymous edition shows a line in place of the authors, and nothing in its output identifies them.
-/
@[test]
def anonymousLeavesOutAuthors : Test := IO.FS.withTempDir fun dir => do
  let code ← articleMain paper.toPart ["--output", dir.toString]
  assertTrue (code == 0) s!"the driver failed with exit code {code}"
  let page ← IO.FS.readFile (dir / "anonymous" / "index.html")
  assertTrue (page.contains "Anonymous author(s)") "the page lacks the anonymous authors line"
  assertTrue (page.contains "Proceedings of the Workshop") "the page lacks the venue"
  assertTrue (page.contains "og:url") "the page lacks its URL"
  for s in ["Ada Example", "Grace Example", "ada@example.org", "0000-0002-1825-0097",
      "Example University", "Lighthouse Keepers", "id=\"authors\""] do
    assertTrue (!page.contains s) s!"the page contains “{s}”"
  for edition in anonymousTeX do
    let tex ← IO.FS.readFile (dir / edition.name / "main.tex")
    for s in ["Ada Example", "Grace Example", "ada@example.org", "0000-0002-1825-0097",
        "Example University", "Lighthouse Keepers"] do
      assertTrue (!tex.contains s) s!"the {edition.name} edition contains “{s}”"
