/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output
open Verso.Multi (AllRemotes)

namespace Verso.Tests.VersoArticle.Render

/-! Tests for rendering extension blocks in articles. -/

-- A block that wraps its contents in a box
block_extension Block.box where
  traverse _ _ _ := pure none
  toHtml := some fun _goI goB _id _data content => do
    return .element "div" #[("class", "box")] (.ofArray (← content.mapM goB))
  toTeX := some fun _goI goB _id _data content => open Verso.Output.TeX in do
    return \TeX{"[box]" \Lean{← content.mapM goB} "[/box]"}

/-- The extensions that the documents in these tests use. -/
def impls : ExtensionImpls := .fromLists [] [(``Block.box, Block.box.descr)]

/-- A section that contains a box, which contains a paragraph and another box. -/
def doc : Part Article :=
  .mk #[.text "Paper"] "Paper" none #[
    .other Block.box #[.para #[.text "outer"], .other Block.box #[.para #[.text "inner"]]]
  ] #[]

/-- Traverses an article with the test extensions, returning the result and the final state. -/
def traverseArticle (doc : Part Article) : IO (Part Article × TraverseState) := do
  let logger : Logger IO := default
  (TraverseM.run impls {} (TraverseState.initialize {}) (Genre.traverse Article doc)).run logger

/-
Extension blocks render to HTML through the article's instance, including nested ones.
-/
/-- info: <div class="box"><p>outer</p><div class="box"><p>inner</p></div></div> -/
#test_msgs in
#eval show IO Unit from do
  let (doc, state) ← traverseArticle doc
  let ctx : Html.HtmlT.Context Article := {
    options := {}, traverseContext := {}, traverseState := state, definitionIds := {},
    linkTargets := {}, codeOptions := {}
  }
  let blocks : Html.HtmlT Article (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Html :=
    doc.content.mapM Html.ToHtml.toHtml
  let (html, _) ← ((blocks ctx default) {} impls).run default
  IO.println html.render

/-
Extension blocks render to TeX through the article's instance, including nested ones.
-/
/--
info: [box]outer

[box]inner

[/box]

[/box]
-/
#test_msgs in
#eval show IO Unit from do
  let (doc, state) ← traverseArticle doc
  let tex : TeX.TeXT Article (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX :=
    doc.content.mapM (·.toTeX)
  let (out, _) ← ((tex ({ headerLevel := none }, {}, state, {}) {}) impls).run default
  IO.println out.asString
