/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre

namespace Verso.Tests.VersoArticle.Editions

/-! Tests for listing an article's editions in its metadata. -/

/-- A template that is defined outside the article library. -/
@[article_template]
def pamphlet : Article.Template where
  build _ _ _ outDir := pure (outDir / "pamphlet.pdf")

open Article in
/-- An edition that uses the template from this file. -/
def pamphletEdition : Edition where
  name := "pamphlet"
  label := "Pamphlet"
  template := ``pamphlet
  options := Lean.Json.mkObj [("paper", "a5")]
  properties := Properties.ofList [(`format, "PDF")] |>.setBool `anonymous

#docs (Article) listed "Listed" :=
:::::::
%%%
editions := [pamphletEdition, .html]
%%%

Text.
:::::::

#docs (Article) unlisted "Unlisted" :=
:::::::
Text.
:::::::

/-- The editions that an article is built as. -/
def editionsOf (doc : Part Article) : List Article.Edition :=
  match doc.metadata.map (·.editions) with
  | some (e :: es) => e :: es
  | _ => Article.defaultEditions

/-
A document lists editions that are defined at the top of the file, and every edition's template is
in the table of registered templates.
-/
/--
info: pamphlet: Verso.Tests.VersoArticle.Editions.pamphlet (registered)
html: Verso.Genre.Article.Template.html (registered)
-/
#test_msgs in
#eval show IO Unit from do
  let templates : Article.Templates := article_templates%
  for e in editionsOf listed.toPart do
    let status := if templates.contains e.template then "registered" else "missing"
    IO.println s!"{e.name}: {e.template} ({status})"

/-
A document that doesn't list its editions has the single HTML edition.
-/
/-- info: [html] -/
#test_msgs in
#eval IO.println ((editionsOf unlisted.toPart).map (·.name))

/-
Editions are plain data, so they round-trip through JSON.
-/
/-- info: true -/
#test_msgs in
#eval IO.println <|
  match (Lean.FromJson.fromJson? (Lean.toJson pamphletEdition) : Except String Article.Edition) with
  | .ok e => e == pamphletEdition
  | .error _ => false

/-
Only definitions of type `Template` can be registered as templates.
-/
/--
error: `Verso.Tests.VersoArticle.Editions.notATemplate` has type
  Nat
but an article template must have type `Article.Template`
-/
#test_msgs in
@[article_template]
def notATemplate : Nat := 5
