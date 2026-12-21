/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem

namespace Verso.Tests.VersoArticle.Abstracts

/-! Tests for taking an article's abstract from the start of its text and finding misplaced ones. -/

open Verso.Genre.Article in
#docs (Article) paper "Paper" :=
:::::::

:::abstract
The abstract.
:::

:::abstract
A second abstract.
:::

* A list item.

  :::abstract
  An abstract in a list.
  :::

Text of the paper.

# Introduction

:::abstract
An abstract in a section.
:::

Text of the introduction.
:::::::

open Verso.Genre.Article in
#docs (Article) wellPlaced "Well Placed" :=
:::::::

:::abstract
The abstract.
:::

Text of the paper.

# Introduction

Text of the introduction.
:::::::

open Verso.Genre.Article in
#docs (Article) late "Late" :=
:::::::

Text before the abstract.

:::abstract
The abstract.
:::
:::::::

/-- The first line of an abstract's directive, if it has a location. -/
def abstractLine (b : Doc.Block Article) : Option Nat := do
  let .range r := (← Article.abstractLoc? b).span | Option.none
  pure (r.start.line + 1)

/--
Shows the line of the abstract that is taken from the start of an article, then reports the
misplaced abstracts with the line of each one's directive.
-/
def check (doc : Part Article) : IO Unit := do
  match Article.extractAbstract doc with
  | some (a, _) => IO.println s!"abstract at line {(abstractLine a).getD 0}"
  | Option.none => IO.println "no abstract"
  let logger : Logger IO := {
    log _ text loc? := do
      let line := match loc?.map (·.span) with
        | some (.range r) => s!"line {r.start.line + 1}"
        | _ => "no location"
      IO.println s!"{line}: {text}"
    errors := pure #[]
    warnings := pure #[]
  }
  (Article.reportMisplacedAbstracts doc : BuildLogT IO Unit).run logger

/-
The abstract at the start of the text is taken. A second abstract, an abstract in a list, and an
abstract in a section are each reported at their own directive.
-/
/--
info: abstract at line 19
line 23: An article's abstract must be at the start of its text, before any other text or sections.
line 29: An article's abstract must be at the start of its text, before any other text or sections.
line 37: An article's abstract must be at the start of its text, before any other text or sections.
-/
#test_msgs in
#eval check paper.toPart

/-
An abstract at the start of the text is not an error.
-/
/--
info: abstract at line 48
-/
#test_msgs in
#eval check wellPlaced.toPart

/-
An abstract after other text isn't the article's abstract.
-/
/--
info: no abstract
line 65: An article's abstract must be at the start of its text, before any other text or sections.
-/
#test_msgs in
#eval check late.toPart
