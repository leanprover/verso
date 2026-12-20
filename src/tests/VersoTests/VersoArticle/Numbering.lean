/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output

namespace Verso.Tests.VersoArticle.Numbering

/-! Tests for section numbers, appendices, and references to sections that an edition leaves out. -/

open Article

/-- A template that writes the article's sections as TeX. -/
@[article_template]
def sectionsOnly : Template where
  build _ doc state outDir := do
    let tex ← renderArticleTeX doc state
    IO.FS.createDirAll outDir
    let file := outDir / "main.tex"
    IO.FS.writeFile file <| String.join (tex.sections.toList.map (·.asString ++ "\n"))
    return file

/-- An edition that shows Verso's section numbers and has the HTML format. -/
def web : Edition :=
  { name := "web", label := "Web", template := ``sectionsOnly,
    properties := .ofList [(`format, "HTML")] }

/-- An edition that uses the TeX-only test template and has the TeX format. -/
def print : Edition :=
  { name := "print", label := "Print", template := ``sectionsOnly, properties := .ofList [(`format, "TeX")] }

#docs (Article) paper "Paper" :=
:::::::
%%%
editions := [web, print]
%%%

# Introduction

# Proofs
%%%
only := { strings := [(`format, "TeX")] }
%%%

# Results

# Acknowledgments
%%%
number := false
%%%

# Extra Proofs
%%%
appendix := true
%%%

# Extra Data
%%%
appendix := true
%%%
:::::::

/--
Traverses an article with the driver's traversal and shows the number of each section in each
edition's view.
-/
def numbers (doc : Part Article) : IO Unit := do
  let logger : Logger IO := { log _ _ _ := pure (), errors := pure #[], warnings := pure #[] }
  for e in editionsOf doc do
    let (view, _) ←
      ((traverse (forEdition e doc) {}).run (ExtensionImpls.fromLists [] [])).run logger
    IO.println s!"{e.name}:"
    for s in view.subParts do
      let number := s.metadata.bind (·.assignedNumber) |>.map toString |>.getD "-"
      IO.println s!"  {s.titleString}: {number}"

/-
Each edition counts only the sections that it includes. Appendices are lettered, and sections that
aren't numbered get no number.
-/
/--
info: web:
  Introduction: 1
  Results: 2
  Acknowledgments: -
  Extra Proofs: A
  Extra Data: B
print:
  Introduction: 1
  Proofs: 2
  Results: 3
  Acknowledgments: -
  Extra Proofs: A
  Extra Data: B
-/
#test_msgs in
#eval numbers paper.toPart

/-- An HTML edition that leaves out identifying content. -/
def anonymousWeb : Edition :=
  { name := "anonymous-web", label := "Anonymous web", template := ``sectionsOnly,
    properties := Properties.ofList [(`format, "HTML")] |>.setBool `anonymous }

#docs (Article) twoWebs "Two Webs" :=
:::::::
%%%
editions := [web, anonymousWeb]
%%%

# Acknowledgments
%%%
only := { flags := [(`anonymous, false)] }
%%%

# Introduction

# Results
:::::::

/-
Two editions with the same format number the sections that each of them includes.
-/
/--
info: web:
  Acknowledgments: 1
  Introduction: 2
  Results: 3
anonymous-web:
  Introduction: 1
  Results: 2
-/
#test_msgs in
#eval numbers twoWebs.toPart

/-
Appendices are the last top-level sections. A section after an appendix, and an appendix inside a
section, are reported.
-/
#docs (Article) misplaced "Misplaced" :=
:::::::

# Proofs
%%%
appendix := true
%%%

# Conclusion

## Details
%%%
appendix := true
%%%
:::::::

/--
info: The section “Conclusion” follows an appendix. Appendices come after every other top-level section.
The section “Details” is an appendix inside the section “Conclusion”. Only top-level sections can be appendices.
-/
#test_msgs in
#eval for p in appendixProblems misplaced.toPart do IO.println p

/-- Runs the driver on an article in a fresh output directory and shows what it built. -/
def build (doc : Part Article) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-numbering"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← articleMain doc ["--output", dir.toString]
    IO.println s!"exit code: {code}"
    for name in ["web", "print"] do
      let file := dir / name / "main.tex"
      if ← file.pathExists then
        let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (!·.trimAscii.isEmpty)
        IO.println s!"{name}/main.tex:\n{"\n".intercalate lines}"
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/-
TeX output has one `\appendix`, before the first appendix.
-/
/--
info: Built the edition `web`: .lake/test-output/article-numbering/web/main.tex
Built the edition `print`: .lake/test-output/article-numbering/print/main.tex
exit code: 0
web/main.tex:
\section{Introduction}\label{Paper----Introduction}
\section{Results}\label{Paper----Results}
\section*{Acknowledgments}\label{Paper----Acknowledgments}
\appendix
\section{Extra Proofs}\label{Paper----Extra--Proofs}
\section{Extra Data}\label{Paper----Extra--Data}
print/main.tex:
\section{Introduction}\label{Paper----Introduction}
\section{Proofs}\label{Paper----Proofs}
\section{Results}\label{Paper----Results}
\section*{Acknowledgments}\label{Paper----Acknowledgments}
\appendix
\section{Extra Proofs}\label{Paper----Extra--Proofs}
\section{Extra Data}\label{Paper----Extra--Data}
-/
#test_msgs in
#eval build paper.toPart

/-
A reference to a section that an edition leaves out doesn't resolve in that edition.
-/
#docs (Article) referring "Referring" :=
:::::::
%%%
editions := [web, print]
%%%

See {ref "proofs"}[the proofs].

# Proofs
%%%
tag := "proofs"
only := { strings := [(`format, "TeX")] }
%%%
:::::::

/--
info: In the edition `web`: No destination found for tag `proofs` in `Verso.Genre.Manual.section`
Built the edition `web`: .lake/test-output/article-numbering/web/main.tex
Built the edition `print`: .lake/test-output/article-numbering/print/main.tex
An error was encountered!
exit code: 1
web/main.tex:

print/main.tex:
\section{Proofs}\label{proofs}
-/
#test_msgs in
#eval build referring.toPart

#docs (Article) misplacedEditions "Misplaced Editions" :=
:::::::
%%%
editions := [web, print]
%%%

# Proofs
%%%
appendix := true
%%%

# Conclusion
:::::::

/-
An appendix out of place is an error, and no edition is built.
-/
/--
info: The section “Conclusion” follows an appendix. Appendices come after every other top-level section.
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval build misplacedEditions.toPart

/-
Rendering TeX fails on an appendix out of place.
-/
/--
info: The section “Conclusion” follows an appendix. Appendices come after every other top-level section.
-/
#test_msgs in
#eval do
  let logger : Logger IO := { log _ _ _ := pure (), errors := pure #[], warnings := pure #[] }
  try
    discard <| ((renderArticleTeX misplacedEditions.toPart (.initialize {})).run
      (ExtensionImpls.fromLists [] [])).run logger
    IO.println "rendered"
  catch e => IO.println e

#docs (Article) sectionKeywords "Section Keywords" :=
:::::::
%%%
editions := [web, print]
%%%

# Introduction
%%%
keywords := ["numbering"]
%%%
:::::::

/-
A section's document fields are reported once, not once per edition.
-/
/--
info: Ignoring the document field `keywords` on the section “Introduction”. Document fields apply only to the document.
Built the edition `web`: .lake/test-output/article-numbering/web/main.tex
Built the edition `print`: .lake/test-output/article-numbering/print/main.tex
exit code: 0
web/main.tex:
\section{Introduction}\label{Section--Keywords----Introduction}
print/main.tex:
\section{Introduction}\label{Section--Keywords----Introduction}
-/
#test_msgs in
#eval build sectionKeywords.toPart
