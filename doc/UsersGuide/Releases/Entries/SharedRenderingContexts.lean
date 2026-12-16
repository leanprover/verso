/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import Verso.Doc.Html
import Verso.Doc.TeX

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := false
  tag := "shared-rendering-contexts"
  prs := [1175]

#doc (Manual) "Rendering Code Shared Between Genres" =>

The reader contexts used for generating HTML and TeX code for Verso genres have been made definitionally equal when these genres have the same traversal state and traversal context type.
This allows shared rendering code between compatible genres and allows some API simplification.


* {name}`Verso.Doc.Html.HtmlT.Context` is now an abbreviation for {name}`Verso.Doc.Html.HtmlContext`, which takes the traversal context and state types as parameters.
* {name}`Verso.Code.HighlightHtmlM.Context` is now an abbreviation for {name}`Verso.Code.HighlightHtmlContext`, which takes the traversal context type as a parameter.
* {name}`Verso.Doc.TeX.Options` is now an abbreviation for {name}`Verso.Doc.TeX.TeXOptions`, which is the same for every genre.
* Rendering highlighted code to TeX no longer requires a {name}`Verso.Doc.TeX.GenreTeX` instance.
