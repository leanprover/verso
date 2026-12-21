/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output
open Verso.Stem.InlineLean

namespace Verso.Tests.VersoArticle.LeanCode

/-! Tests for highlighted Lean code in articles. -/

#docs (Article) paper "Paper" :=
:::::::
%%%
editions := [.latexArticle]
%%%

```lean
def triple (n : Nat) : Nat := 3 * n
```

The function {lean}`triple` multiplies by three.
:::::::

/--
Builds the article's LaTeX edition and shows the lines of the TeX file that set up or contain
highlighted Lean code.
-/
def build : IO Unit := do
  let dir : System.FilePath := ".lake" / "test-output" / "article-lean-code"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  try
    let code ← Article.articleMain paper.toPart ["--output", dir.toString]
    IO.println s!"exit code: {code}"
    let tex ← IO.FS.readFile (dir / "article" / "main.tex")
    let interesting (line : String) : Bool :=
      ["LeanVerbatim", "LeanVerb|", "\\errorDecorate", "expandedtrace", "triple"].any (line.contains ·)
    for line in tex.splitOn "\n" do
      if interesting line then IO.println line
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

/-
A code block and an inline role in an article bring the TeX definitions that highlighted code needs.
-/
/--
info: Built the edition `article`: .lake/test-output/article-lean-code/article/main.tex
exit code: 0
\newcommand{\errorDecorate}[1]{\coloredwave{errorColor}{#1}}
\DefineVerbatimEnvironment{LeanVerbatim}{Verbatim}
\newenvironment{expandedtrace}[1]{%
\begin{LeanVerbatim}
\textbf{def} triple (\textit{n} : Nat) : Nat := 3 * \textit{n}
\end{LeanVerbatim}
The function \LeanVerb|triple| multiplies by three.
-/
#test_msgs in
#eval build
