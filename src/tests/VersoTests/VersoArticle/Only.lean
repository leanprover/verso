/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem

namespace Verso.Tests.VersoArticle.Only

/-! Tests for conditions on editions and the content that each edition includes. -/

open Verso.Genre.Article

/-- An HTML edition. -/
def web : Article.Edition :=
  { name := "web", label := "Web", template := `none,
    properties := .ofList [(`format, "HTML")] }

/-- An anonymous TeX edition. -/
def review : Article.Edition :=
  { name := "review", label := "Review", template := `none,
    properties := Properties.ofList [(`format, "TeX")] |>.setBool `anonymous }

/-- A TeX edition that identifies the authors. -/
def final : Article.Edition :=
  { name := "final", label := "Final", template := `none,
    properties := .ofList [(`format, "TeX")] }

/-
A condition without names matches every edition that has its property values. Names restrict it to
the editions with those names. Flags are false unless an edition sets them. A string-valued property matches only
the editions that have it.
-/
#test_guard ({} : Condition).matches web && ({} : Condition).matches review
#test_guard ({ strings := [(`format, "TeX")] } : Condition).matches review
#test_guard !({ strings := [(`format, "TeX")] } : Condition).matches web
#test_guard ({ names := ["web", "final"] } : Condition).matches final
#test_guard !({ names := ["web", "final"] } : Condition).matches review
#test_guard !({ names := ["final"], flags := [(`anonymous, true)] } : Condition).matches final
#test_guard ({ flags := [(`anonymous, false)] } : Condition).matches final
#test_guard !({ strings := [(`venue, "POPL")] } : Condition).matches final

#docs (Article) paper "Paper" :=
:::::::

Everyone reads this.

:::only (format := "TeX") -anonymous
Only the final version thanks the funder.
:::

:::only (name := web) (name := review)
The web and review versions have this paragraph.
:::

The PDF is {only (format := "TeX")}[typeset with LaTeX]{only (format := "HTML")}[a web page].

# Introduction

Text.

# Appendix
%%%
only := { strings := [(`format, "TeX")] }
%%%

Proofs.
:::::::

/-- The text of the article as an edition sees it, one paragraph or section title per line. -/
partial def text (p : Part Article) : List String :=
  [p.titleString] ++ p.content.toList.flatMap blockText ++ p.subParts.toList.flatMap text
where
  blockText : Doc.Block Article → List String
    | .para inlines => [String.join (inlines.toList.map inlineText)]
    | .other _ bs | .concat bs => bs.toList.flatMap blockText
    | _ => []
  inlineText : Doc.Inline Article → String
    | .text s => s
    | .other _ is | .concat is => String.join (is.toList.map inlineText)
    | _ => ""

/--
info: web: [Paper, Everyone reads this., The web and review versions have this paragraph., The PDF is a web page., Introduction, Text.]
review: [Paper, Everyone reads this., The web and review versions have this paragraph., The PDF is typeset with LaTeX., Introduction, Text., Appendix, Proofs.]
final: [Paper, Everyone reads this., Only the final version thanks the funder., The PDF is typeset with LaTeX., Introduction, Text., Appendix, Proofs.]
-/
#test_msgs in
#eval show IO Unit from do
  for e in [web, review, final] do
    IO.println s!"{e.name}: {text (forEdition e paper.toPart)}"

/-
Properties serialize as a JSON object with the flags that are set and the string values.
-/
/--
info: {"strings": {"format": "TeX"}, "flags": ["anonymous"]}
-/
#test_msgs in
#eval IO.println (Lean.toJson review.properties).pretty

/-
A property that is given twice is an error, and so is a Boolean value for a string-valued property.
-/
/--
error: The property `format` is given more than once.
-/
#test_msgs in
#docs (Article) twice "Twice" :=
:::::::
:::only (format := "TeX") (format := "HTML")
Text.
:::
:::::::

/--
error: The property `anonymous` is given more than once.
-/
#test_msgs in
#docs (Article) twiceFlag "Twice" :=
:::::::
:::only +anonymous -anonymous
Text.
:::
:::::::

/--
error: Expected a string. A flag is written `+anonymous` or `-anonymous`.
-/
#test_msgs in
#docs (Article) namedFlag "Named Flag" :=
:::::::
:::only (anonymous := false)
Text.
:::
:::::::
