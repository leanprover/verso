/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso Genre Article
open Verso.Stem (HtmlAssets JsFile TraverseState)

namespace Verso.Tests.VersoArticle.AssetConflicts

/-! An HTML edition whose extensions provide different files with the same name isn't written. -/

#docs (Article) plain "Plain" :=
:::::::
Text.
:::::::

def js (name contents : String) : JsFile :=
  { filename := name, contents := ⟨contents⟩, sourceMap? := none }

def assets : HtmlAssets :=
  ({ extraJsFiles := .ofArray #[js "a.js" "x"] } : HtmlAssets).combine
    { extraJsFiles := .ofArray #[js "a.js" "y"] }

/-- The conflict is reported, and the edition's directory isn't created. -/
@[test]
def conflictingAssetsAreNotWritten : Errata.Test := do
  let state := (TraverseState.initialize {}).addExtensionResources assets [] []
  IO.FS.withTempDir fun dir => do
    let out := dir / "html"
    let logger ← Logger.new
    try
      discard <| (Template.html.build Edition.html plain.toPart state out).run
        (extension_impls% (genre := Article)) |>.run logger
    catch e => if (← logger.errors).isEmpty then throw e
    assertBEq assets.conflicts ((← logger.errors).map (·.text))
    assertBEq false (← out.pathExists)
