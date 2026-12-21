/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

set_option doc.verso true

/-!
Facts about Lean's {name}`List` that Lean doesn't provide.
-/

namespace VersoGen

public theorem nodup_map_of_nodup_flatMap {l : List α} {f : α → β} {g : α → List β}
    (hf : ∀ x, f x ∈ g x) (h : (l.flatMap g).Nodup) : (l.map f).Nodup := by
  induction l <;> grind [List.nodup_append]

public theorem count_flatMap_le_count_flatMap [BEq β] {l : List α} {f g : α → List β} {x : β}
    (h : ∀ a ∈ l, (f a).count x ≤ (g a).count x) :
    (l.flatMap f).count x ≤ (l.flatMap g).count x := by
  induction l <;> grind
