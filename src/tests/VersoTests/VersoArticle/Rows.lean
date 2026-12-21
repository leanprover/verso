/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Genre Article
open Verso.Stem (image row cell top middle bottom)

namespace Verso.Tests.VersoArticle.Rows

/-! Tests for rows of pictures and cells that share one scale. -/

/--
Replaces a message's location, such as {lit}`/path/Rows.lean:12:0:`, with the text of the line that
it refers to, so that expected messages don't change when lines move.
-/
def showLocation (message : String) : IO String := do
  match message.splitOn ":" with
  | file :: line :: _col :: rest =>
    if let some n := line.toNat? then
      if file.endsWith ".lean" then
        let lines := (← IO.FS.readFile file).splitOn "\n"
        return s!"at `{lines[n - 1]?.getD ""}`:" ++ ":".intercalate rest
    pure message
  | _ => pure message

/-- Builds an article's editions in a fresh directory, and shows its rows in HTML and TeX. -/
def buildRows (doc : Doc.Part Article) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-rows"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let (out, code) ←
      IO.FS.withIsolatedStreams <| Article.articleMain doc ["--output", dir.toString]
    for message in out.splitOn "\n" |>.dropLast do
      IO.println (← showLocation message)
    IO.println s!"exit code: {code}"
    unless code == 0 do
      return
    let html ← IO.FS.readFile (dir / "web" / "index.html")
    for tag in html.splitOn "<" |>.drop 1 do
      let tag := tag.takeWhile (· != '>')
      if tag.startsWith "div class=\"verso-row" || tag.startsWith "img" then
        IO.println s!"<{tag}>"
    let tex ← IO.FS.readFile (dir / "tex" / "main.tex")
    for line in tex.splitOn "\n" do
      if ["minipage", "\\hspace{", "\\ifdim\\dimexpr"].any (line.contains ·) then
        IO.println line
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/-
Two images and a cell share a scale. Their widths are multiples of the text width, so each child's
share of the row is its multiple's share of their sum.
-/
#test_msgs in
#docs (Article) withRow "With a Row" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

::::row (align := middle) (minScale := "0.6")
{image "images/dot.svg" (width := "0.3textwidth")}[A dot]

{image "figures/dot.svg" (width := "0.2textwidth")}[A square]

:::cell (width := "0.2textwidth")
Text beside the pictures.
:::
::::
:::::::

/--
info: Built the edition `web`: .lake/test-output/article-rows/web/index.html
Built the edition `tex`: .lake/test-output/article-rows/tex/main.tex
exit code: 0
<div class="verso-row" style="display: flex; flex-wrap: wrap; gap: 1em; align-items: center; container-type: inline-size">
<div class="verso-row-cell" style="flex: 42.85714 1 calc((calc(0.42 * var(--verso-text-width) + 2em) - 100%) * 999)">
<div class="verso-row-content" style="max-width: min(calc(0.3 * var(--verso-text-width)), 100cqi); margin-inline: auto">
<img class="verso-image" src="images/dot.svg" alt="A dot" style="width: calc(0.3 * var(--verso-text-width))"/>
<div class="verso-row-cell" style="flex: 28.57143 1 calc((calc(0.42 * var(--verso-text-width) + 2em) - 100%) * 999)">
<div class="verso-row-content" style="max-width: min(calc(0.2 * var(--verso-text-width)), 66.66667cqi); margin-inline: auto">
<img class="verso-image" src="images/dot-2.svg" alt="A square" style="width: calc(0.2 * var(--verso-text-width))"/>
<div class="verso-row-cell" style="flex: 28.57143 1 calc((calc(0.42 * var(--verso-text-width) + 2em) - 100%) * 999)">
<div class="verso-row-content" style="max-width: min(calc(0.2 * var(--verso-text-width)), 66.66667cqi); margin-inline: auto">
\par\noindent \begin{minipage}[c]{\dimexpr\ifdim\dimexpr 0.3\textwidth\relax<\dimexpr(\linewidth - \dimexpr 2em\relax)*3/7\relax\dimexpr 0.3\textwidth\relax\else\dimexpr(\linewidth - \dimexpr 2em\relax)*3/7\relax\fi\relax}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 0.3\textwidth\relax]{images/dot.svg}}\end{minipage}%
\hspace{\dimexpr 1em\relax}%
\begin{minipage}[c]{\dimexpr\ifdim\dimexpr 0.2\textwidth\relax<\dimexpr(\linewidth - \dimexpr 2em\relax)*2/7\relax\dimexpr 0.2\textwidth\relax\else\dimexpr(\linewidth - \dimexpr 2em\relax)*2/7\relax\fi\relax}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 0.2\textwidth\relax]{images/dot-2.svg}}\end{minipage}%
\hspace{\dimexpr 1em\relax}%
\begin{minipage}[c]{\dimexpr\ifdim\dimexpr 0.2\textwidth\relax<\dimexpr(\linewidth - \dimexpr 2em\relax)*2/7\relax\dimexpr 0.2\textwidth\relax\else\dimexpr(\linewidth - \dimexpr 2em\relax)*2/7\relax\fi\relax}Text beside the pictures.\end{minipage}%
\ifdim\dimexpr \dimexpr 0.42\textwidth\relax\relax>\dimexpr \linewidth - \dimexpr 2em\relax\relax\PackageWarning{verso}{A row is below its minimum scale}\fi
-/
#test_msgs in
#eval buildRows withRow.toPart

/-
A row's line width is the row's width. In HTML, the row is a container, so its children's natural
widths use `cqi`. In TeX, the children's widths are computed outside their minipages.
-/
#test_msgs in
#docs (Article) lineWidthRow "Line Width Row" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

::::row (align := bottom)
{image "images/dot.svg" (width := "0.3linewidth")}[A dot]

{image "figures/dot.svg" (width := "0.2linewidth")}[A square]
::::
:::::::

/--
info: Built the edition `web`: .lake/test-output/article-rows/web/index.html
Built the edition `tex`: .lake/test-output/article-rows/tex/main.tex
exit code: 0
<div class="verso-row" style="display: flex; flex-wrap: wrap; gap: 1em; align-items: flex-end; container-type: inline-size">
<div class="verso-row-cell" style="flex: 60 1 calc((calc(25% + 1em) - 100%) * 999)">
<div class="verso-row-content" style="max-width: min(30cqi, 100cqi); margin-inline: auto">
<img class="verso-image" src="images/dot.svg" alt="A dot" style="width: 30%"/>
<div class="verso-row-cell" style="flex: 40 1 calc((calc(25% + 1em) - 100%) * 999)">
<div class="verso-row-content" style="max-width: min(20cqi, 66.66667cqi); margin-inline: auto">
<img class="verso-image" src="images/dot-2.svg" alt="A square" style="width: 20%"/>
\par\noindent \begin{minipage}[b]{\dimexpr\ifdim\dimexpr 0.3\linewidth\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*3/5\relax\dimexpr 0.3\linewidth\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*3/5\relax\fi\relax}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 0.3\linewidth\relax]{images/dot.svg}}\end{minipage}%
\hspace{\dimexpr 1em\relax}%
\begin{minipage}[b]{\dimexpr\ifdim\dimexpr 0.2\linewidth\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*2/5\relax\dimexpr 0.2\linewidth\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*2/5\relax\fi\relax}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 0.2\linewidth\relax]{images/dot-2.svg}}\end{minipage}%
\ifdim\dimexpr \dimexpr 0.25\linewidth\relax\relax>\dimexpr \linewidth - \dimexpr 1em\relax\relax\PackageWarning{verso}{A row is below its minimum scale}\fi
-/
#test_msgs in
#eval buildRows lineWidthRow.toPart

/-
A row that may scale up fills the line. Its children's widths have no maximum in HTML, and TeX
always uses the scaled widths. The gap between the children is given.
-/
#test_msgs in
#docs (Article) scaleUpRow "Scale Up Row" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

::::row (align := top) +scaleUp (gap := "3mm")
{image "images/dot.svg" (width := "2cm")}[A dot]

:::cell (width := "1cm")
Text.
:::
::::
:::::::

/--
info: Built the edition `web`: .lake/test-output/article-rows/web/index.html
Built the edition `tex`: .lake/test-output/article-rows/tex/main.tex
exit code: 0
<div class="verso-row" style="display: flex; flex-wrap: wrap; gap: 0.3cm; align-items: flex-start; container-type: inline-size">
<div class="verso-row-cell" style="flex: 66.66667 1 calc((1.8cm - 100%) * 999)">
<div class="verso-row-content" style="max-width: 100cqi; margin-inline: auto">
<img class="verso-image" src="images/dot.svg" alt="A dot" style="width: 2cm"/>
<div class="verso-row-cell" style="flex: 33.33333 1 calc((1.8cm - 100%) * 999)">
<div class="verso-row-content" style="max-width: 50cqi; margin-inline: auto">
\par\noindent \begin{minipage}[t]{\dimexpr(\linewidth - \dimexpr 0.3cm\relax)*2/3\relax}\vspace{0pt}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}}\end{minipage}%
\hspace{\dimexpr 0.3cm\relax}%
\begin{minipage}[t]{\dimexpr(\linewidth - \dimexpr 0.3cm\relax)*1/3\relax}\vspace{0pt}Text.\end{minipage}%
\ifdim\dimexpr \dimexpr 1.5cm\relax\relax>\dimexpr \linewidth - \dimexpr 0.3cm\relax\relax\PackageWarning{verso}{A row is below its minimum scale}\fi
-/
#test_msgs in
#eval buildRows scaleUpRow.toPart

/- Alignments are `top`, `middle` and `bottom`. -/
/--
error: Expected `top`, `middle` or `bottom`
-/
#test_msgs in
#docs (Article) badAlign "Bad Align" :=
:::::::
::::row (align := center)
{image "images/dot.svg" (width := "2cm")}[A dot]
::::
:::::::

/- A plain paragraph isn't a cell. -/
#test_msgs in
#docs (Article) notACell "Not a Cell" :=
:::::::
:::row
{image "images/dot.svg" (width := "1cm")}[A dot]

Some text.
:::
:::::::

/--
info: at `Some text.`: In the edition `html`: A row's children must be images with sizes, diagrams with units, or cells. Put other content in a `cell` with a width.
Built the edition `html`: .lake/test-output/article-rows/html/index.html
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval buildRows notACell.toPart

/- Widths that aren't multiples of one length can't share a scale. -/
#test_msgs in
#docs (Article) notParallel "Not Parallel" :=
:::::::
:::row
{image "images/dot.svg" (width := "1cm")}[A dot]

{image "images/dot.svg" (width := "0.2textwidth")}[Another dot]
:::
:::::::

/--
info: at `{image "images/dot.svg" (width := "0.2textwidth")}[Another dot]`: In the edition `html`: The widths of a row's children must be multiples of one length, so they can share a scale, but `0.2textwidth` isn't a multiple of `1cm`
Built the edition `html`: .lake/test-output/article-rows/html/index.html
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval buildRows notParallel.toPart

/- Images in rows need sizes and can't have maximum heights. -/
#test_msgs in
#docs (Article) badImages "Bad Images" :=
:::::::
:::row
![A dot](images/dot.svg)

{image "images/dot.svg" (width := "1cm") (maxHeight := "1cm")}[A bounded dot]
:::
:::::::

/--
info: at `![A dot](images/dot.svg)`: In the edition `html`: An image in a row needs a size, which the `image` role gives it
Built the edition `html`: .lake/test-output/article-rows/html/index.html
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval buildRows badImages.toPart

/- A minimum scale is between 0 and 1. -/
/-- error: Expected a number between 0 and 1 -/
#test_msgs in
#docs (Article) badScale "Bad Scale" :=
:::::::
:::row (minScale := "1.5")
{image "images/dot.svg" (width := "1cm")}[A dot]
:::
:::::::
