/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases
open Verso.Stem (diagram)

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "diagram-alt-text"
  prs := [1207]

#doc (Manual) "Diagrams Require Alt Text" =>

{name}`diagram` code blocks now require an `alt` argument that describes the diagram, such as `(alt := "A circle and a rectangle")`.
In HTML output, the text is used for accessibility.
