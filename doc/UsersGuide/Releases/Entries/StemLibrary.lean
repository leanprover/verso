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
  tag := "stem-library"
  prs := [1189]

open Verso.Stem (StemGenre)

#doc (Manual) "Shared STEM Library" =>

The {name}`Manual` genre has been refactored into a common core for genres of STEM (Science, Technology, Engineering, and Mathematics) writing.
This common core can be used to implement genres that roughly cover the kinds of documents for which LaTeX is a good fit, with hierarchically numbered sections in a linear order.
STEM genres can now share extension code, but they have their own rendering models and document metadata and are thus useful for different kinds of writing.


The STEM library is found in the `VersoStem` library and the `Verso.Stem` namespace.
The {name}`Manual` genre's namespace re-exports most of the moved names, so the majority of documents continue to work unchanged.
New STEM genres should not to follow this model, and instead refer directly to the original names.

The modules `VersoManual.Ext`, `VersoManual.ExternalLean`, `VersoManual.Glossary.Norm`, `VersoManual.HighlightedCode`, `VersoManual.InlineLean` and its submodules are deprecated.
Users should instead import the equivanlent modules from `VersoStem`.

To support multiple genres with a common set of extensions, the extension API has been generalized.
Block and inline element descriptors are now written agaisnt the `AnyStem` genre, which is the minimal STEM genre.
STEM genres should have instances of {name}`StemGenre`, which allows block and inline elements to be freely reused between STEM genres.

The permalink widget (rendered with {name}`permalink`) now takes its link from the HTML rendering monad's context.
