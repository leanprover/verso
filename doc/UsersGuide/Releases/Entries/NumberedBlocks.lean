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
  breaking := false
  tag := "numbered-blocks"
  prs := [1203]

#doc (Manual) "Numbered Figures and Other Blocks in STEM" =>

STEM genres now contain standardized facilities for defining numbered items.
Numbering can be keyed to any header nesting level, where 0 assigns them at the document scope, 1 at the first level of nesting (per-chapter), etc.
Numbered boxes should typically be mapped to LaTeX float environments and HTML `<figure>`s.
STEM genres may determine their own caption placement.
Figures and tables are included.
