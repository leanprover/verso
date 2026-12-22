/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output

namespace Verso.Tests.VersoArticle.Toc

/-! Tests for the table of contents of HTML editions. -/

open Article

#docs (Article) paper "Paper" :=
:::::::

# Introduction

## A Subsection With a Long Title
%%%
shortTitle := "Short"
%%%

### Deeper

# Acknowledgments
%%%
number := false
%%%

# Proofs
%%%
appendix := true
%%%
:::::::

/-- Traverses and renders an article, and prints its table of contents. -/
def toc (doc : Part Article) (depth : Option Nat := none) : IO Unit := do
  let impls := ExtensionImpls.fromLists [] []
  let logger : Logger IO := { log _ _ _ := pure (), errors := pure #[], warnings := pure #[] }
  let (view, state) ← ((traverse doc {}).run impls).run logger
  let article ← ((renderArticleHtml view state { tocDepth := depth } false).run impls).run logger
  IO.println article.toc.render

/-
Entries link to their sections' headings and use short titles. Unnumbered sections are listed with
the others, and appendices are grouped after them.
-/
/--
info: <ol class="article-toc" data-verso-suppress="margin navigation"><li><a href="#Paper--Introduction">Introduction</a><ol><li><a href="#Paper--Introduction--A-Subsection-With-a-Long-Title">Short</a><ol><li><a href="#Paper--Introduction--A-Subsection-With-a-Long-Title--Deeper">Deeper</a></li></ol></li></ol></li><li><a href="#Paper--Acknowledgments">Acknowledgments</a></li><li class="appendices"><span class="toc-label">Appendices</span><ol><li><a href="#Paper--Proofs">Proofs</a></li></ol></li></ol>
-/
#test_msgs in
#eval toc paper.toPart

/-
A fixed depth limits the levels shown, and marks the list so that the script leaves it unfolded.
-/
/--
info: <ol class="article-toc" data-fixed-depth="1" data-verso-suppress="margin navigation"><li><a href="#Paper--Introduction">Introduction</a></li><li><a href="#Paper--Acknowledgments">Acknowledgments</a></li><li class="appendices"><span class="toc-label">Appendices</span><ol><li><a href="#Paper--Proofs">Proofs</a></li></ol></li></ol>
-/
#test_msgs in
#eval toc paper.toPart (depth := some 1)
