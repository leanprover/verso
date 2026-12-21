/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases
open Verso.Stem (multifigure subfigure)

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := false
  tag := "subfigures"
  prs := [1205]

#doc (Manual) "Subfigures in STEM Genres" =>

STEM genres now support multi-figures (via the {name}`multifigure` directive), which are figures that contain multiple subfigures (via the {name}`subfigure` directive).
Multi-figures work similarly to the {name}`row` directive and take the same arguments.
