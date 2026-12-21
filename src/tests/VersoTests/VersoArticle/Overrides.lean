/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle
import VersoManual

open Verso Doc Genre Stem Output
open Verso.Multi (AllRemotes)

namespace Verso.Tests.VersoArticle.Overrides

/-! Tests for genre-level registration of extension descriptors. -/

-- A block that every STEM genre renders as a div
block_extension Block.frame where
  traverse _ _ _ := pure none
  toHtml := some fun _goI _goB _id _data _content => do
    return .element "div" #[("class", "frame")] .empty
  toTeX := none

/-- Articles render frames as asides. -/
@[block_extension Block.frame (genre := Article)]
def frameForArticle : BlockDescr :=
  { Block.frame.descr with
    toHtml := some fun _goI _goB _id _data _content => do
      return .element "aside" #[("class", "frame")] .empty }

/-- A block that exists only in articles. -/
def Block.note : Stem.Block := {}

/-- Articles render notes as paragraphs. -/
@[block_extension Block.note (genre := Article)]
def noteForArticle : BlockDescr where
  traverse _ _ _ := pure none
  toHtml := some fun _goI _goB _id _data _content => do
    return .element "p" #[("class", "note")] .empty
  toTeX := none

/-- Renders an empty block with the descriptor that an extension table holds for it. -/
def renderBlock (impls : ExtensionImpls) (name : Lean.Name) : IO String := do
  let some descr := impls.getBlock? name | return s!"no descriptor for {name}"
  let some toHtml := descr.toHtml | return s!"no HTML for {name}"
  let ctx : Html.HtmlT.Context AnyStem := {
    options := {}, traverseContext := {}, traverseState := TraverseState.initialize {},
    definitionIds := {}, linkTargets := {}, codeOptions := {}
  }
  let act := toHtml (fun _ => pure .empty) (fun _ => pure .empty) default .null #[]
  let (html, _) ← ((act ctx default) {}).run default
  return html.render

/-
An Article registration replaces the STEM-level descriptor in Article's table only.
-/
/--
info: Article: <aside class="frame"></aside>
Manual: <div class="frame"></div>
Every genre: <div class="frame"></div>
-/
#test_msgs in
#eval show IO Unit from do
  IO.println s!"Article: {← renderBlock (extension_impls% (genre := Article)) ``Block.frame}"
  IO.println s!"Manual: {← renderBlock (extension_impls% (genre := Manual)) ``Block.frame}"
  IO.println s!"Every genre: {← renderBlock extension_impls% ``Block.frame}"

/-
An extension that is registered only for Article is in Article's table only.
-/
/--
info: Article: <p class="note"></p>
Manual: no descriptor for Verso.Tests.VersoArticle.Overrides.Block.note
-/
#test_msgs in
#eval show IO Unit from do
  IO.println s!"Article: {← renderBlock (extension_impls% (genre := Article)) ``Block.note}"
  IO.println s!"Manual: {← renderBlock (extension_impls% (genre := Manual)) ``Block.note}"

/-- A genre for testing registration priorities. -/
def PriorityGenre : Genre := AnyStem

-- STEM-level at a higher priority beats a genre-specific registration at the default priority
@[block_extension Block.frame (priority := 1100)]
def frameHighPriority : BlockDescr :=
  { Block.frame.descr with
    toHtml := some fun _goI _goB _id _data _content => do
      return .element "div" #[("class", "frame high")] .empty }

/-- A genre-specific registration at the same priority as the STEM-level one wins. -/
@[block_extension Block.frame (genre := PriorityGenre) (priority := 1100)]
def frameForPriorityGenre : BlockDescr :=
  { Block.frame.descr with
    toHtml := some fun _goI _goB _id _data _content => do
      return .element "div" #[("class", "frame priority-genre")] .empty }

/-
A higher priority beats specificity, and specificity breaks a priority tie.
-/
/--
info: Article: <div class="frame high"></div>
PriorityGenre: <div class="frame priority-genre"></div>
-/
#test_msgs in
#eval show IO Unit from do
  IO.println s!"Article: {← renderBlock (extension_impls% (genre := Article)) ``Block.frame}"
  IO.println s!"PriorityGenre: {← renderBlock (extension_impls% (genre := PriorityGenre)) ``Block.frame}"

/-- A genre with two conflicting registrations for one extension. -/
def ConflictGenre : Genre := AnyStem

/-- A first registration for the conflicting genre. -/
@[block_extension Block.note (genre := ConflictGenre)]
def noteFirst : BlockDescr := noteForArticle

/-- A second registration for the conflicting genre, at the same priority. -/
@[block_extension Block.note (genre := ConflictGenre)]
def noteSecond : BlockDescr := noteForArticle

/-
Two registrations that remain tied are an error when the genre's table is built.
-/
/--
error: The block extension `Verso.Tests.VersoArticle.Overrides.Block.note` has two registrations with priority 1000, `Verso.Tests.VersoArticle.Overrides.noteFirst` and `Verso.Tests.VersoArticle.Overrides.noteSecond`. Give one of them a higher priority.
-/
#test_msgs in
#check extension_impls% (genre := ConflictGenre)

/-
The genre of a registration must be a genre.
-/
/-- error: `Nat` is not a genre -/
#test_msgs in
@[block_extension Block.note (genre := Nat)]
def noteForNat : BlockDescr := noteForArticle
