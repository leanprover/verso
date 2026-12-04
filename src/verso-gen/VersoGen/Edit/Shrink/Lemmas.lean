/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Shrink
import all VersoGen.Edit.Shrink
public import VersoGen.Edit.Basic.Lemmas.Basic
public import VersoGen.Doc.Shrink.Lemmas
import all VersoGen.Doc.Shrink.Lemmas

set_option doc.verso true

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc Plausible

variable [BEq ι]

local grind_pattern count_ids_le_of_mem_shrinkInline => y ∈ shrinkInline x, y.ids.count a
local grind_pattern count_inlineIds_le_of_mem_shrinkArray =>
  c' ∈ shrinkArray shrinkInline c, (c'.toList.flatMap Inline.ids).count a
local grind_pattern count_ids_le_of_mem_shrinkNode => m ∈ shrinkNode n, m.ids.count a
attribute [local grind =] Edit.ids InlineEdit.ids SiblingEdit.ids

/-- No node ID occurs more often in a shrink candidate of an edit than in the edit. -/
public theorem count_ids_le_of_mem_shrink {e e' : Edit ι} (h : e' ∈ Shrinkable.shrink e)
    (a : ι) : e'.ids.count a ≤ e.ids.count a := by
  cases e <;> simp only [Shrinkable.shrink] at h <;> grind

end VersoGen.Edit
