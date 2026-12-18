/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import all Init.Data.Array.Subarray.Split

/-!
Facts about Lean's subarrays that Lean doesn't provide.
-/

namespace Verso.Diff

@[simp, grind =]
public theorem split_eq_take_drop {s : Subarray α} {i : Fin (Std.Slice.size s).succ} :
    s.split i = (s.take i, s.drop i) := by
  simp only [Subarray.split]

@[simp, grind =]
public theorem toList_toSubarray {xs : Array α} : xs.toSubarray.toList = xs.toList := by
  simp [Subarray.toList_eq]
