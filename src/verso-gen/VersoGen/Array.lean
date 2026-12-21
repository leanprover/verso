/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
Facts about Lean's {name}`Array` that Lean doesn't provide.
-/

namespace VersoGen

public theorem extract_append_extract_append_extract {cs : Array α} {s t : Nat} (hst : s ≤ t) :
    cs.extract 0 s ++ cs.extract s t ++ cs.extract t = cs := by
  rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right hst,
    Array.extract_append_extract, Nat.zero_min, Array.extract_eq_self_of_le (by grind)]

public theorem extract_add_one_eq_singleton {cs : Array α} {i : Nat} {c : α}
    (hc : cs[i]? = some c) : cs.extract i (i + 1) = #[c] := by
  ext <;> grind

public theorem extract_add_two_eq_pair {cs : Array α} {i : Nat} {c d : α}
    (hc : cs[i]? = some c) (hd : cs[i + 1]? = some d) : cs.extract i (i + 2) = #[c, d] := by
  ext j <;> grind

open Lean.Order Std.WP in
/--
The specification of {name}`Array.mapM` for {tactic}`vcgen`, with an invariant over the visited
elements, the remaining elements and the results so far.
-/
@[spec]
public theorem Array.mapM_spec {m : Type → Type} {Pred EPosts : Type} [Monad m] [LawfulMonad m]
    [PartialOrder Pred] [PartialOrder EPosts] [MonadicWP m Pred EPosts] [MonadicWP.IsLaxDistrib m]
    {xs : Array α} {f : α → m β}
    (inv : Invariant α (Array β) Pred) {E : EPosts}
    (step : ∀ pref cur suff (_ : xs.toList = pref ++ cur :: suff) ys,
      ⦃inv pref (cur :: suff) ys⦄ f cur ⦃fun y => inv (pref ++ [cur]) suff (ys.push y); E⦄) :
    ⦃inv [] xs.toList #[]⦄ xs.mapM f ⦃fun ys => inv xs.toList [] ys; E⦄ := by
  rw [Array.mapM_eq_foldlM]
  vcgen invariants
  · inv
  with finish
