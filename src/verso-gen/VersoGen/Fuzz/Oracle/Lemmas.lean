/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Oracle
import all VersoGen.Fuzz.Oracle

set_option doc.verso true

namespace VersoGen.Fuzz

open Verso.Doc.Concrete (BlockOutline BlockRange)

/--
The position given by {name}`commandStart` is the start of the text or the start of a top-level
block that starts before the edit position.
-/
public theorem commandStart_eq_zero_or_exists {blocks : Array BlockOutline}
    {editPos : String.Pos.Raw} :
    commandStart blocks editPos = 0 ∨
      ∃ b ∈ blocks, ∃ r, b.range? = some r ∧ r.start = commandStart blocks editPos ∧
        r.start < editPos := by
  simp only [commandStart]
  generalize hmax : (Array.max? _ : Option String.Pos.Raw) = m
  cases m <;> grind [Array.max?_eq_some_iff]

/--
Each top-level block that starts before the edit position starts at or before the position given by
{name}`commandStart`.
-/
public theorem le_commandStart {blocks : Array BlockOutline} {editPos : String.Pos.Raw}
    {b : BlockOutline} {r : BlockRange} (hb : b ∈ blocks) (hr : b.range? = some r)
    (hlt : r.start < editPos) : r.start ≤ commandStart blocks editPos := by
  simp only [commandStart]
  generalize hmax : (Array.max? _ : Option String.Pos.Raw) = m
  cases m <;> grind [Array.max?_eq_some_iff, Array.max?_eq_none_iff, Array.filter_eq_empty_iff]

/--
The reuse oracle finds no violation exactly when the top-level blocks that were elaborated again
start at or after its bound.
-/
theorem reuseViolation?_eq_none_iff {text : String} {before after : Array BlockOutline}
    {editPos : String.Pos.Raw} {prev diags : Array Server.TextDiagnostic} :
    reuseViolation? text before after editPos prev diags = none ↔
      ∀ b ∈ blocksElaboratedAgain prev diags, ∀ r, b.range? = some r →
        min (commandStart before editPos) (commandStart after editPos) ≤ r.start := by
  simp only [reuseViolation?, Array.isEmpty_iff, Array.filter_eq_empty_iff]
  grind
