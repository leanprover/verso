/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import Verso.Output.Html.CodeBlock

open Verso.Genre Manual InlineLean UsersGuide.Releases
open Verso.Output.Html

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "code-block-actions"
  prs := [1199]

#doc (Manual) "Code Block Toolbars" =>

Verso code blocks now have an extensible toolbar.
By default, in STEM genres and literate HTML, code blocks include a copy button that copies formatted HTML to the clipboard along with the textual content.

Genre authors can use {name}`codeBlock` and {name}`CodeBlockKind` to mark HTML as a semantic code block of a given kind.
The kind is a string that is used to associate additional action buttons with it.

Breaking changes:
* Plain code blocks in all genres are wrapped in a `div` with class `verso-code-block`. This may require updates to custom CSS that uses direct child or sibling selectors on the `pre` elements.
* Literate HTML no longer writes `copy-button.js`.
