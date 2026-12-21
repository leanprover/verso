/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle
import VersoTests.VersoArticle.Messages

open Errata
open Verso Genre Article
open Verso.Tests.VersoArticle (showLocation)
open Verso.Stem (image table figure figureRef numberedTable tableRef caption multifigure subfigure)

namespace Verso.Tests.VersoArticle.Numbered

/-! Tests for numbered blocks, such as figures and tables, and references to them. -/

/-- The text of some HTML, without its tags. -/
def stripTags (html : String) : String := Id.run do
  let mut out := ""
  let mut inTag := false
  for c in html.toList do
    if c == '<' then
      inTag := true
    else if c == '>' then
      inTag := false
    else if !inTag then
      out := out.push c
  out

/-- The parts of some HTML that follow each occurrence of one string, up to the next of another. -/
def between (html start stop : String) : List String :=
  (html.splitOn start).drop 1 |>.map fun s => (s.splitOn stop).head!

section
open Verso.Stem
open Lean Elab
open Verso.Doc.Elab

/--
A numbered proposition, which uses numbering and references without being a numbered box. Its tag
is its only argument. The block's own name is its domain and its counter.
-/
block_extension Block.proposition (tag : Option String) where
  data := Lean.toJson tag
  traverse id data content := do
    let tag? := (Lean.fromJson? (α := Option String) data).toOption.join
    let text := " ".intercalate <| content.toList.filterMap fun
      | .para inlines => some (inlinesPlainText inlines)
      | _ => none
    let _ ← registerNumbered id ``Block.proposition ``Block.proposition
      { htmlName := "Proposition", htmlPlural := "Propositions", texName := "Proposition" } tag?
      text
    pure none
  toHtml := some fun _ goB id _ content => do
    let st ← Doc.Html.HtmlT.state
    let n := (st.numberOf? id).getD "?"
    return .element "div" (#[("class", "proposition")] ++ st.htmlId id)
      (.seq #[Lean.Html.text s!"Proposition {n}. ", .seq (← content.mapM goB)])
  toTeX := some fun _ goB id _ content => do
    let label := ((← Doc.TeX.state).numberedLabel? id).map (s!"\\label\{{·}}") |>.getD ""
    return .seq #[.raw s!"\\begin\{proposition}{label}\n", .seq (← content.mapM goB),
      .raw "\\end{proposition}\n"]

/-- A numbered proposition with an optional tag. -/
@[directive]
def proposition : Verso.Doc.Elab.DirectiveExpanderOf Verso.Stem.NumberedBoxArgs
  | { tag }, stxs => do
    let blocks ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.proposition $(quote tag)) #[ $[ $blocks ],* ])

/-- Refers to a proposition by its tag. -/
@[role]
def propositionRef : RoleExpanderOf NumberedRefArgs := numberedRefRole ``Block.proposition

end

/--
The HTML template, but with figures' captions above them. It's registered before
{name}`buildNumbered`, which uses the templates that are registered where it's defined.
-/
@[article_template]
def Template.htmlCaptionsAbove : Template := {
  Template.html with
  captionPlacements := captionPlacementsOfList [(``figure, .above)]
}

/--
Builds an article's editions in a fresh directory, and shows its numbered blocks and references in
HTML and TeX.
-/
def buildNumbered (doc : Doc.Part Article) : IO Unit := do
  -- Each run has its own directory, so that runs in an editor and on the command line can overlap.
  IO.FS.withTempDir fun dir => do
    let (out, code) ←
      IO.FS.withIsolatedStreams <| Article.articleMain doc ["--output", dir.toString]
    IO.print (out.replace dir.toString "<output>")
    IO.println s!"exit code: {code}"
    unless code == 0 do
      return
    let html ← IO.FS.readFile (dir / "web" / "index.html")
    for figure in between html "<figure class=\"verso-numbered-box\"" "</figure>" do
      let id := (between figure "id=\"" "\"").head?.getD ""
      -- The content is an image or a table, so the caption is first if neither comes before it.
      let beforeCaption := (figure.splitOn "<figcaption>").head!
      let captionFirst := ! beforeCaption.contains "<img" && ! beforeCaption.contains "<table"
      let caption := stripTags ((between figure "<figcaption>" "</figcaption>").head?.getD "")
      IO.println
        s!"figure #{id} {if captionFirst then "(caption above)" else "(caption below)"}: {caption}"
    for prop in between html "<div class=\"proposition\"" "</div>" do
      IO.println s!"proposition{(prop.splitOn ">").head!}: \
        {stripTags ((prop.splitOn ">").drop 1 |> ">".intercalate)}"
    for link in between html "<a href=\"/#" "</a>" do
      let (target, text) :=
        match link.splitOn "\">" with
        | t :: rest => (t, stripTags ("\">".intercalate rest))
        | [] => ("", "")
      IO.println s!"link #{target}: {text}"
    let mappers ← IO.FS.readFile (dir / "web" / "-verso-search" / "domain-mappers.js")
    let .ok xref := Lean.Json.parse (← IO.FS.readFile (dir / "web" / "xref.json"))
      | IO.println "xref.json isn't JSON"
    for domain in [``figure, ``numberedTable, ``Block.proposition] do
      let .ok (.obj entries) := (xref.getObjValD domain.toString).getObjVal? "contents"
        | continue
      for (key, refs) in entries.toList do
        let data := (refs.getArrVal? 0 |>.toOption |>.getD .null).getObjValD "data"
        let field (k : String) := (data.getObjValAs? String k).toOption.getD ""
        IO.println s!"search {domain} {key}: {field "htmlName"} {field "number"}: {field "text"}"
      unless mappers.contains s!"'{domain}'" do
        IO.println s!"{domain} has no search mapper"
    if ← (dir / "tex" / "main.tex").pathExists then
      let tex ← IO.FS.readFile (dir / "tex" / "main.tex")
      for line in tex.splitOn "\n" do
        if [
            "\\begin{figure}", "\\begin{table}", "\\caption{", "\\end{figure}", "\\end{table}",
            "\\ref{", "\\hyperref[", "\\includesvg", "\\begin{tabular", "proposition"
          ].any (line.contains ·) then
          IO.println line

/-
Figures and tables are numbered with separate counters. Figures put their captions below their
content, and tables above. Empty references read as the block's name and number, and references with
text are links with that text. Figures that only TeX editions include don't take HTML numbers, so the
HTML edition's second figure is Figure 2.
-/
#test_msgs in
#docs (Article) numberedDoc "Numbered Blocks" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

See {figureRef "dots"}[], {tableRef "counts"}[] and {figureRef "squares"}[the squares].

::::figure (tag := "dots")
{image "images/dot.svg" (width := "2cm")}[A dot]

:::caption
Some dots.
:::
::::

:::::only (format := "TeX")
::::figure
{image "images/dot.svg" (width := "2cm")}[Another dot]

:::caption
Only in print.
:::
::::
:::::

::::numberedTable (tag := "counts")
:::caption
Counts of things.
:::

:::table +header
* * Thing
  * Count
* * Dots
  * 3
:::
::::

::::figure (tag := "squares")
{image "images/dot.svg" (width := "1cm")}[A square]

:::caption
Some squares.
:::
::::
:::::::

/--
info: Built the edition `web`: <output>/web/index.html
Built the edition `tex`: <output>/tex/main.tex
exit code: 0
figure #dots (caption below): Figure 1. Some dots.
figure #counts (caption above): Table 1. Counts of things.
figure #squares (caption below): Figure 2. Some squares.
link #dots: Figure 1
link #counts: Table 1
link #squares: the squares
search Verso.Stem.figure dots: Figure 1: Some dots.
search Verso.Stem.figure squares: Figure 2: Some squares.
search Verso.Stem.numberedTable counts: Table 1: Counts of things.
See \figurename~\ref{dots}, \tablename~\ref{counts} and \hyperref[squares]{the squares}.
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Some dots.}\label{dots}
\end{figure}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Only in print.}\label{Figure--2}
\end{figure}
\begin{table}[tbp]
\caption{Counts of things.}\label{counts}
\begin{tabular}{ll}
\end{table}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 1cm\relax]{images/dot.svg}
\caption{Some squares.}\label{squares}
\end{figure}
-/
#test_msgs in
#eval buildNumbered numberedDoc.toPart

/-
Numbering and references work without numbered boxes, and their counters are separate from the
boxes'. Propositions have their own number, name and anchor or label, and references to them show
that name and number. The search box finds every proposition by its name, number and statement,
including untagged ones.
-/
#test_msgs in
#docs (Article) propositions "Propositions" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

By {propositionRef "small"}[], and also by {propositionRef "large"}[the large one].

:::proposition (tag := "small")
Some things are small.
:::

::::figure (tag := "dots")
{image "images/dot.svg" (width := "2cm")}[A dot]

:::caption
Some dots.
:::
::::

:::proposition (tag := "large")
Other things are large.
:::

:::proposition
Some things are *medium*.
:::
:::::::

/--
info: Built the edition `web`: <output>/web/index.html
Built the edition `tex`: <output>/tex/main.tex
exit code: 0
figure #dots (caption below): Figure 1. Some dots.
proposition id="small": Proposition 1. Some things are small.
proposition id="large": Proposition 2. Other things are large.
proposition id="Proposition-3": Proposition 3. Some things are medium.
link #small: Proposition 1
link #large: the large one
search Verso.Stem.figure dots: Figure 1: Some dots.
search Verso.Tests.VersoArticle.Numbered.Block.proposition Proposition-3: Proposition 3: Some things are medium.
search Verso.Tests.VersoArticle.Numbered.Block.proposition large: Proposition 2: Other things are large.
search Verso.Tests.VersoArticle.Numbered.Block.proposition small: Proposition 1: Some things are small.
By Proposition~\ref{small}, and also by \hyperref[large]{the large one}.
\begin{proposition}\label{small}
\end{proposition}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Some dots.}\label{dots}
\end{figure}
\begin{proposition}\label{large}
\end{proposition}
\begin{proposition}\label{Proposition--3}
\end{proposition}
-/
#test_msgs in
#eval buildNumbered propositions.toPart

/- Numbered blocks must have exactly one caption, so blocks without one are errors. -/
/--
error: `figure` blocks must have exactly one caption
-/
#test_msgs in
#docs (Article) noCaption "No Caption" :=
:::::::
::::figure
{image "images/dot.svg" (width := "1cm")}[A dot]
::::
:::::::

/- Numbered blocks must have exactly one caption, so blocks with two are errors. -/
/--
error: `figure` blocks must have exactly one caption
-/
#test_msgs in
#docs (Article) twoCaptions "Two Captions" :=
:::::::
::::figure
{image "images/dot.svg" (width := "1cm")}[A dot]

:::caption
One.
:::

:::caption
Two.
:::
::::
:::::::

/- References to tags that no block has are errors. -/
#test_msgs in
#docs (Article) missingTarget "Missing Target" :=
:::::::
%%%
editions := [.html (name := "web")]
%%%

See {figureRef "nowhere"}[].
:::::::

/--
info: In the edition `web`: No destination found for tag `nowhere` in `Verso.Stem.figure`
Built the edition `web`: <output>/web/index.html
An error was encountered!
exit code: 1
-/
#test_msgs in
#eval buildNumbered missingTarget.toPart

/-
Templates choose where each counter's captions go, and editions can override that. Here, the HTML
edition's template puts figures' captions above them, and the TeX edition puts tables' captions
below them.
-/
#test_msgs in
#docs (Article) placedCaptions "Placed Captions" :=
:::::::
%%%
editions := [
  { Edition.html (name := "web") with template := ``Template.htmlCaptionsAbove },
  .latexArticle (name := "tex") (captionPlacements := [(``numberedTable, .below)])
]
%%%

::::figure (tag := "dots")
{image "images/dot.svg" (width := "2cm")}[A dot]

:::caption
Some dots.
:::
::::

::::numberedTable (tag := "counts")
:::caption
Counts of things.
:::

:::table +header
* * Thing
  * Count
* * Dots
  * 3
:::
::::
:::::::

/--
info: Built the edition `web`: <output>/web/index.html
Built the edition `tex`: <output>/tex/main.tex
exit code: 0
figure #dots (caption above): Figure 1. Some dots.
figure #counts (caption above): Table 1. Counts of things.
search Verso.Stem.figure dots: Figure 1: Some dots.
search Verso.Stem.numberedTable counts: Table 1: Counts of things.
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Some dots.}\label{dots}
\end{figure}
\begin{table}[tbp]
\begin{tabular}{ll}
\caption{Counts of things.}\label{counts}
\end{table}
-/
#test_msgs in
#eval buildNumbered placedCaptions.toPart

/--
Builds an article's editions in a fresh directory and shows its figures' captions in HTML and the
TeX of its subfigures.
-/
def buildSubfigures (doc : Doc.Part Article) : IO Unit := do
  -- Each run has its own directory, so that runs in an editor and on the command line can overlap.
  IO.FS.withTempDir fun dir => do
    let (out, code) ←
      IO.FS.withIsolatedStreams <| Article.articleMain doc ["--output", dir.toString]
    for message in (out.replace dir.toString "<output>").splitOn "\n" |>.dropLast do
      IO.println (← showLocation message)
    IO.println s!"exit code: {code}"
    unless code == 0 do
      return
    let html ← IO.FS.readFile (dir / "web" / "index.html")
    for figure in (html.splitOn "<figure class=\"verso-numbered-box\"").drop 1 do
      IO.println s!"figure #{(between figure "id=\"" "\"").head?.getD ""}"
    -- Subfigures' captions come before the captions of the figures that contain them.
    for caption in between html "<figcaption>" "</figcaption>" do
      IO.println s!"caption: {stripTags caption}"
    IO.println s!"grids: {(html.splitOn "class=\"verso-captioned-grid\"").length - 1}"
    for link in between html "<a href=\"/#" "</a>" do
      let (target, text) :=
        match link.splitOn "\">" with
        | t :: rest => (t, stripTags ("\">".intercalate rest))
        | [] => ("", "")
      IO.println s!"link #{target}: {text}"
    let tex ← IO.FS.readFile (dir / "tex" / "main.tex")
    for line in tex.splitOn "\n" do
      if [
          "subcaption", "\\begin{figure}", "\\caption{", "\\end{figure}", "\\ref{",
          "\\adjustbox", "\\begin{minipage}", "\\includesvg", "Some words"
        ].any (line.contains ·) then
        IO.println line

/-
Multifigures contain subfigures side by side, each with its own caption. Subfigures are numbered
with their multifigure's number and a letter and their captions start with the letter. They share
the figure counter and the figure domain, so the next figure is Figure 2, and references to
subfigures read Figure 1a. A subfigure's width comes from its picture or from its `width`, which
lays out its blocks. In TeX, subfigures are subcaption's blocks, whose captions and references are
styled by the document class.
-/
#test_msgs in
#docs (Article) subfigures "Subfigures" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

See {figureRef "pair"}[], {figureRef "left"}[], {figureRef "words"}[] and {figureRef "after"}[].

:::::multifigure (tag := "pair")
::::caption
A dot and some words.
::::

::::subfigure (tag := "left")
:::caption
The left dot.
:::

{image "images/dot.svg" (width := "2cm")}[A dot]
::::

::::subfigure (tag := "words") (width := "4cm")
:::caption
Some words.
:::

Some words.
::::
:::::

::::figure (tag := "after")
{image "images/dot.svg" (width := "1cm")}[A dot]

:::caption
Another figure.
:::
::::
:::::::

/--
info: Built the edition `web`: <output>/web/index.html
Built the edition `tex`: <output>/tex/main.tex
exit code: 0
figure #pair
figure #left
figure #words
figure #after
caption: (a) The left dot.
caption: (b) Some words.
caption: Figure 1. A dot and some words.
caption: Figure 2. Another figure.
grids: 1
link #pair: Figure 1
link #left: Figure 1a
link #words: Figure 1b
link #after: Figure 2
\usepackage{subcaption}
See \figurename~\ref{pair}, \figurename~\ref{left}, \figurename~\ref{words} and \figurename~\ref{after}.
\begin{figure}[tbp]
\par\noindent \begin{minipage}[t]{\dimexpr\dimexpr\ifdim\dimexpr 2cm\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*1/3\relax\dimexpr 2cm\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*1/3\relax\fi\relax+\versoGridShare\relax}\vspace{0pt}\centering\begin{minipage}[t]{\dimexpr\linewidth-\versoGridShare\relax}\vspace{0pt}\adjustbox{width=\linewidth}{\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}}\end{minipage}\end{minipage}%
\begin{minipage}[t]{\dimexpr\dimexpr\ifdim\dimexpr 4cm\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*2/3\relax\dimexpr 4cm\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*2/3\relax\fi\relax+\versoGridShare\relax}\vspace{0pt}\centering\begin{minipage}[t]{\dimexpr\linewidth-\versoGridShare\relax}\vspace{0pt}Some words.\end{minipage}\end{minipage}%
\par\noindent \begin{minipage}[t]{\dimexpr\dimexpr\ifdim\dimexpr 2cm\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*1/3\relax\dimexpr 2cm\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*1/3\relax\fi\relax+\versoGridShare\relax}\vspace{0pt}\subcaption{The left dot.}\label{left}\end{minipage}%
\begin{minipage}[t]{\dimexpr\dimexpr\ifdim\dimexpr 4cm\relax<\dimexpr(\linewidth - \dimexpr 1em\relax)*2/3\relax\dimexpr 4cm\relax\else\dimexpr(\linewidth - \dimexpr 1em\relax)*2/3\relax\fi\relax+\versoGridShare\relax}\vspace{0pt}\subcaption{Some words.}\label{words}\end{minipage}%
\caption{A dot and some words.}\label{pair}
\end{figure}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 1cm\relax]{images/dot.svg}
\caption{Another figure.}\label{after}
\end{figure}
-/
#test_msgs in
#eval buildSubfigures subfigures.toPart

/-
Documents without multifigures don't load subcaption.
-/
/--
info: Built the edition `web`: <output>/web/index.html
Built the edition `tex`: <output>/tex/main.tex
exit code: 0
figure #dots
figure #counts
figure #squares
caption: Figure 1. Some dots.
caption: Table 1. Counts of things.
caption: Figure 2. Some squares.
grids: 0
link #dots: Figure 1
link #counts: Table 1
link #squares: the squares
See \figurename~\ref{dots}, \tablename~\ref{counts} and \hyperref[squares]{the squares}.
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Some dots.}\label{dots}
\end{figure}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 2cm\relax]{images/dot.svg}
\caption{Only in print.}\label{Figure--2}
\end{figure}
\caption{Counts of things.}\label{counts}
\begin{figure}[tbp]
\includesvg[width=\dimexpr 1cm\relax]{images/dot.svg}
\caption{Some squares.}\label{squares}
\end{figure}
-/
#test_msgs in
#eval buildSubfigures numberedDoc.toPart

/-
Multifigures hold only a caption and subfigures.
-/
/--
error: `multifigure` blocks may contain only a caption and subfigure blocks
-/
#test_msgs in
#docs (Article) strayParagraph "Stray Paragraph" :=
:::::::
:::::multifigure
::::caption
Dots.
::::

A stray paragraph.

::::subfigure
:::caption
A dot.
:::

{image "images/dot.svg" (width := "1cm")}[A dot]
::::
:::::
:::::::

/-
Multifigures must have at least one subfigure.
-/
/--
error: `multifigure` blocks must contain at least one subfigure
-/
#test_msgs in
#docs (Article) noSubfigures "No Subfigures" :=
:::::::
:::::multifigure
::::caption
Dots.
::::
:::::
:::::::

/-
Subfigures must have exactly one caption.
-/
/--
error: `subfigure` blocks must have exactly one caption
-/
#test_msgs in
#docs (Article) captionlessSubfigure "Captionless Subfigure" :=
:::::::
:::::multifigure
::::caption
Dots.
::::

::::subfigure
{image "images/dot.svg" (width := "1cm")}[A dot]
::::
:::::
:::::::

/-
Subfigures without a `width` must hold only an image or diagram with an inherent size besides their
caption, and subfigures must be directly inside multifigures, not on their own or in other figures.
-/
#test_msgs in
#docs (Article) badSubfigures "Bad Subfigures" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

:::::multifigure
::::caption
Words.
::::

::::subfigure
:::caption
Some words.
:::

Some words.
::::
:::::

::::subfigure
:::caption
A lonely dot.
:::

{image "images/dot.svg" (width := "1cm")}[A dot]
::::

:::::figure
::::subfigure
:::caption
A dot in a figure.
:::

{image "images/dot.svg" (width := "1cm")}[A dot]
::::

::::caption
A figure.
::::
:::::
:::::::

/--
info: at `::::subfigure`: In the edition `web`: `subfigure` blocks need a `width` unless they hold only an image or diagram with an inherent size, besides their caption
at `::::subfigure`: In the edition `web`: `subfigure` blocks must be directly inside a `multifigure`
at `::::subfigure`: In the edition `web`: `subfigure` blocks must be directly inside a `multifigure`
Built the edition `web`: <output>/web/index.html
at `::::subfigure`: In the edition `tex`: `subfigure` blocks need a `width` unless they hold only an image or diagram with an inherent size, besides their caption
at `::::subfigure`: In the edition `tex`: `subfigure` blocks must be directly inside a `multifigure`
at `::::subfigure`: In the edition `tex`: `subfigure` blocks must be directly inside a `multifigure`
Built the edition `tex`: <output>/tex/main.tex
6 errors were encountered!
exit code: 1
-/
#test_msgs in
#eval buildSubfigures badSubfigures.toPart
