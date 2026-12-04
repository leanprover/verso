/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.TextEdit.Permute
import all VersoGen.TextEdit.Permute
import VersoGen.TextEdit.Basic.Lemmas
import VersoGen.TextEdit.String

set_option doc.verso true

/-!
Exchanging two replacements with {name}`VersoGen.TextEdit.swap`, and reordering them with
{name}`VersoGen.TextEdit.permute`, keeps the result of applying them.
-/

namespace VersoGen.TextEdit

open String

namespace Replacement

/-! # Exchanging Two Replacements -/

/--
When the second replacement starts after the first one's new text, making it first, at positions
moved back by the first one's change, gives the same text.
-/
theorem apply?_bind_apply?_of_start_add_lt_start {first second : Replacement}
    {text mid fin : String} (hlt : first.start + first.text < second.start)
    (hfirst : first.apply? text = some mid) (hsecond : second.apply? mid = some fin) :
    (({ second with
        start := (second.start.unoffsetBy (first.start + first.text)).offsetBy first.stop,
        stop := (second.stop.unoffsetBy (first.start + first.text)).offsetBy first.stop } :
        Replacement).apply? text).bind first.apply? = some fin := by
  obtain ⟨a, d₁, b, rfl, hfs, hfe, rfl⟩ := apply?_eq_some_iff_append.1 hfirst
  obtain ⟨a', d₂, b', hmid, hss, hse, rfl⟩ := apply?_eq_some_iff_append.1 hsecond
  simp only [Pos.Raw.lt_iff] at hlt
  obtain ⟨u, rfl, rfl⟩ := exists_eq_append_of_append_eq_append (x := a ++ first.text)
    (by simpa only [append_assoc] using hmid) (by grind_pos)
  rw [show a ++ d₁ ++ (u ++ (d₂ ++ b')) = a ++ d₁ ++ u ++ d₂ ++ b' by simp only [append_assoc],
    apply?_append (by grind_pos) (by grind_pos), Option.bind_some,
    show a ++ d₁ ++ u ++ second.text ++ b' = a ++ d₁ ++ (u ++ second.text ++ b') by
      simp only [append_assoc],
    apply?_append hfs hfe]
  simp only [append_assoc]

/--
When the second replacement ends before the first one starts, making it first and moving the first
one by its change gives the same text.
-/
theorem apply?_bind_apply?_of_stop_lt_start {first second : Replacement} {text mid fin : String}
    (hlt : second.stop < first.start) (hfirst : first.apply? text = some mid)
    (hsecond : second.apply? mid = some fin) :
    (second.apply? text).bind ({ first with
        start := (first.start.unoffsetBy second.stop).offsetBy (second.start + second.text),
        stop := (first.stop.unoffsetBy second.stop).offsetBy (second.start + second.text) } :
        Replacement).apply? = some fin := by
  obtain ⟨a, d₁, b, rfl, hfs, hfe, rfl⟩ := apply?_eq_some_iff_append.1 hfirst
  obtain ⟨a', d₂, b', hmid, hss, hse, rfl⟩ := apply?_eq_some_iff_append.1 hsecond
  simp only [Pos.Raw.lt_iff] at hlt
  obtain ⟨u, rfl, rfl⟩ := exists_eq_append_of_append_eq_append (x := a' ++ d₂)
    (by simpa only [append_assoc] using hmid.symm) (by grind_pos)
  rw [show a' ++ d₂ ++ u ++ d₁ ++ b = a' ++ d₂ ++ (u ++ d₁ ++ b) by simp only [append_assoc],
    apply?_append hss hse, Option.bind_some,
    show a' ++ second.text ++ (u ++ d₁ ++ b) = a' ++ second.text ++ u ++ d₁ ++ b by
      simp only [append_assoc],
    apply?_append (by grind_pos) (by grind_pos)]
  simp only [append_assoc]

end Replacement

public theorem apply?_bind_apply?_of_swap_eq_some {first second second' first' : Replacement}
    {text mid fin : String} (hswap : swap first second = some (second', first'))
    (hfirst : first.apply? text = some mid) (hsecond : second.apply? mid = some fin) :
    (second'.apply? text).bind first'.apply? = some fin := by
  revert hswap
  fun_cases swap first second <;>
    grind [Replacement.apply?_bind_apply?_of_start_add_lt_start,
      Replacement.apply?_bind_apply?_of_stop_lt_start]

/-! # Reordering a Sequence -/

theorem applyAll?_swapAt {i : Nat} {l : List Replacement} {text fin : String}
    (h : applyAll? text l = some fin) : applyAll? text (swapAt i l) = some fin := by
  fun_induction swapAt i l generalizing text with
  | case1 =>
    simp only [applyAll?_cons, Option.bind_eq_some_iff] at h ⊢
    grind [Option.bind_eq_some_iff, → apply?_bind_apply?_of_swap_eq_some]
  | _ => grind [Option.bind_eq_some_iff]

/--
Reordering replacements that apply to a text one after the other gives replacements that also apply
one after the other and give the same text, whatever the exchanges.
-/
public theorem applyAll?_permute {swaps : List Nat} {reps : Array Replacement} {text fin : String}
    (h : applyAll? text reps.toList = some fin) :
    applyAll? text (permute swaps reps).toList = some fin := by
  simp only [permute, List.toList_toArray]
  generalize reps.toList = l at h ⊢
  induction swaps generalizing l with grind [applyAll?_swapAt]
