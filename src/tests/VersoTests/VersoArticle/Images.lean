/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Genre Article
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
    for (edition, file, mark) in [("web", "index.html", "<img"), ("tex", "main.tex", "\\include")] do
      let images := (← (dir / edition / "images").readDir).map (·.fileName) |>.qsort (· < ·)
      IO.println s!"{edition}/images: {images}"
      for i in (← IO.FS.readFile (dir / edition / file)).splitOn mark |>.drop 1 do
        IO.println s!"  {mark}{i.takeWhile (· != '>') |>.takeWhile (· != '\n') |>.take 60}"
    IO.println s!"tex/latexmkrc: {(← IO.FS.readFile (dir / "tex" / "latexmkrc")).trimAscii}"
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/--
info: Built the edition `web`: .lake/test-output/article-images/web/index.html
Built the edition `tex`: .lake/test-output/article-images/tex/main.tex
exit code: 0
web/images: #[dot-2.svg, dot.svg]
  <img src="images/dot.svg" alt="A dot"/
  <img src="images/dot-2.svg" alt="A square"/
  <img src="images/dot.svg" alt="The same dot"/
tex/images: #[dot-2.svg, dot.svg]
  \includesvg{images/dot.svg}
  \includesvg{images/dot-2.svg}
  \includesvg{images/dot.svg}, which is also \href{images/dot.svg}{a l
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
