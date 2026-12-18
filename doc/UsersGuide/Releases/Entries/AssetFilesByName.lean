/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "asset-files-by-name"
  prs := [1184]

#doc (Manual) "Detection of HTML Asset Conflicts" =>

When HTML assets such as CSS and JavaScript files are saved in a document build, Verso now checks that the same filename isn't used for different contents.
If this happens, an error is logged during HTML production.
In order to provide actionable error messages, asset provenance is now tracked; this required a change in the representation of file assets.
Instead of set notation, use {name}`AssetFiles.ofArray`.
