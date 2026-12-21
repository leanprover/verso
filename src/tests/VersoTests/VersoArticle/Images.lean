/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Genre Article
open Verso.Stem (image)
open Lean (Html)

namespace Verso.Tests.VersoArticle.Images

/-! Tests for how HTML editions mark paragraphs that contain only an image. -/

def img : Html := .element "img" #[("src", "a.svg"), ("alt", "A")] .empty

/-
A paragraph with an image and whitespace is marked, keeping its classes. A paragraph with an image
and text isn't, and nested paragraphs are found.
-/
/--
info: <p class="lead image-only">
<img src="a.svg" alt="A"/></p><p>See <img src="a.svg" alt="A"/></p><section><p class="image-only"><img src="a.svg" alt="A"/></p></section>
-/
#test_msgs in
#eval IO.println <| (markImageParagraphs <| .seq #[
  .element "p" #[("class", "lead")] (.seq #[.text "\n", img]),
  .element "p" #[] (.seq #[.text "See ", img]),
  .element "section" #[] (.element "p" #[] img)]).render

/-! Tests for images that are files in the project. -/

/-
An image's path is relative to the file that contains it. A reference image uses its link
definition's path, which a link can share. Images with the same file name get distinct names in the
output. A link definition that only images use isn't reported as unused.
-/
#test_msgs in
#docs (Article) withImages "With Images" :=
:::::::
%%%
editions := [.html (name := "web"), .latexArticle (name := "tex")]
%%%

A dot: ![A dot](images/dot.svg)

A square: ![A square][square]

The dot again: ![The same dot][dot], which is also [a link][dot].

Sized: {image "images/dot.svg" (width := "0.3textwidth")}[A sized dot] and
{image "figures/dot.svg" (width := "2cm") (maxHeight := "1.5cm")}[A bounded square] and
{image "images/dot.svg" (width := "1cm") (css := "width: 5vw") (tex := "height=1em")}[A raw dot]

[dot]: images/dot.svg

[square]: figures/dot.svg
:::::::

/-- Builds an article's editions in a fresh directory, and shows their images. -/
def buildImages (doc : Doc.Part Article) : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-images"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← Article.articleMain doc ["--output", dir.toString]
    IO.println s!"exit code: {code}"
    for edition in ["web", "tex"] do
      let images := (← (dir / edition / "images").readDir).map (·.fileName) |>.qsort (· < ·)
      IO.println s!"{edition}/images: {images}"
    for i in (← IO.FS.readFile (dir / "web" / "index.html")).splitOn "<img" |>.drop 1 do
      IO.println s!"  <img{i.takeWhile (· != '>')}>"
    for line in (← IO.FS.readFile (dir / "tex" / "main.tex")).splitOn "\n" do
      for cmd in ["\\adjustbox", "\\include"] do
        if let some rest := (line.splitOn cmd)[1]? then
          IO.println s!"  {cmd}{rest}"
          break
    IO.println s!"tex/latexmkrc: {(← IO.FS.readFile (dir / "tex" / "latexmkrc")).trimAscii}"
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/--
info: Built the edition `web`: .lake/test-output/article-images/web/index.html
Built the edition `tex`: .lake/test-output/article-images/tex/main.tex
exit code: 0
web/images: #[dot-2.svg, dot.svg]
tex/images: #[dot-2.svg, dot.svg]
  <img class="verso-image" src="images/dot.svg" alt="A dot"/>
  <img class="verso-image" src="images/dot-2.svg" alt="A square"/>
  <img class="verso-image" src="images/dot.svg" alt="The same dot"/>
  <img class="verso-image" src="images/dot.svg" alt="A sized dot" style="width: calc(0.3 * var(--verso-text-width))"/>
  <img class="verso-image" src="images/dot-2.svg" alt="A bounded square" style="width: 2cm; max-height: 1.5cm; object-fit: contain"/>
  <img class="verso-image" src="images/dot.svg" alt="A raw dot" style="width: 5vw"/>
  \adjustbox{max width=\linewidth}{\includesvg{images/dot.svg}}
  \adjustbox{max width=\linewidth}{\includesvg{images/dot-2.svg}}
  \adjustbox{max width=\linewidth}{\includesvg{images/dot.svg}}, which is also \href{images/dot.svg}{a link}.
  \includesvg[width=\dimexpr 0.3\textwidth\relax]{images/dot.svg} and
  \includesvg[width=\dimexpr 2cm\relax,height=\dimexpr 1.5cm\relax]{images/dot-2.svg} and
  \includesvg[height=1em]{images/dot.svg}
tex/latexmkrc: $pdf_mode = 4;
set_tex_cmds('-shell-escape %O %S');
-/
#test_msgs in
#eval buildImages withImages.toPart

/-- error: The image `https://example.org/dot.png` is a URL, but images in this genre are files in the project. Download the image, and give its path relative to this file. -/
#test_msgs in
#docs (Article) urlImage "URL Image" :=
:::::::
![A dot](https://example.org/dot.png)
:::::::

/-- error: The image file `missing.svg` doesn't exist. Its path is relative to the file that contains it, so it refers to `src/tests/VersoTests/VersoArticle/missing.svg`. -/
#test_msgs in
#docs (Article) missingImage "Missing Image" :=
:::::::
![A dot](missing.svg)
:::::::

/-- error: The image file `missing.svg` doesn't exist. Its path is relative to the file that contains it, so it refers to `src/tests/VersoTests/VersoArticle/missing.svg`. -/
#test_msgs in
#docs (Article) missingRefImage "Missing Reference Image" :=
:::::::
![A dot][dot]

[dot]: missing.svg
:::::::

/-- error: Named argument 'width' (a length, such as "0.9textwidth - 1cm") not found -/
#test_msgs in
#docs (Article) unsizedRole "Unsized Role" :=
:::::::
{image "images/dot.svg"}[A dot]
:::::::

/-- error: Maximum height settings can't use the line width -/
#test_msgs in
#docs (Article) lineWidthHeight "Line Width Height" :=
:::::::
{image "images/dot.svg" (width := "1cm") (maxHeight := "0.5linewidth")}[A dot]
:::::::

/-- error: The image file `missing.svg` doesn't exist. Its path is relative to the file that contains it, so it refers to `src/tests/VersoTests/VersoArticle/missing.svg`. -/
#test_msgs in
#docs (Article) missingRoleImage "Missing Role Image" :=
:::::::
{image "missing.svg" (width := "1cm")}[A dot]
:::::::
