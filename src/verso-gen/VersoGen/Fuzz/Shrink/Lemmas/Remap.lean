/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink

set_option doc.verso true

namespace VersoGen.Fuzz

open VersoGen.Doc.SurfaceDoc

theorem idxOf?_eq_some_iff {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α}
    {j : Nat} :
    xs.idxOf? a = some j ↔ ∃ (h : j < xs.size), xs[j] = a ∧ ∀ k (_ : k < j), xs[k] ≠ a := by
  rcases xs with ⟨xs⟩
  simp [List.idxOf?_eq_some_iff]

theorem idxOf?_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : Array α}
    (hnd : xs.toList.Nodup) {k : Nat} (hk : k < xs.size) : xs.idxOf? xs[k] = some k := by
  refine idxOf?_eq_some_iff.2 ⟨hk, rfl, fun k' hk' heq => ?_⟩
  have := (hnd.getElem_inj (i := k') (j := k) (hi := by grind) (hj := by grind)).1
    (by simpa using heq)
  grind

namespace Remap

theorem range_eq_some_iff {r : Remap} {s t a b : Nat} :
    r.range s t = some (a, b) ↔
      a < b ∧ (r.old.extract s t).filterMap r.cur.idxOf? = Array.range' a (b - a) := by
  simp only [range, Option.bind_eq_bind, Option.bind_eq_some_iff]
  generalize (r.old.extract s t).filterMap r.cur.idxOf? = js
  constructor
  · rintro ⟨f, hf, u, hg, he⟩
    simp only [guard, beq_iff_eq] at hg
    split at hg
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      grind
    · simp at hg
  · rintro ⟨hab, rfl⟩
    refine ⟨a, by grind, (), by simp [guard], by grind⟩

theorem pos_eq_of_mem_after {r : Remap} {i k j : Nat} (hik : i ≤ k) (hk : k < r.old.size)
    (hj : r.cur.idxOf? r.old[k] = some j)
    (hbefore : ∀ k' (h : k' < r.old.size), i ≤ k' → k' < k → r.old[k'] ∉ r.cur) :
    r.pos i = j := by
  have hsplit :
      r.old.extract i = r.old.extract i k ++ (#[r.old[k]] ++ r.old.extract (k + 1)) := by
    ext <;> grind
  have hnone : (r.old.extract i k).findSome? (r.cur.idxOf? ·) = none := by
    simp only [Array.findSome?_eq_none_iff, Array.idxOf?_eq_none_iff,
      Array.mem_extract_iff_getElem]
    grind
  simp only [pos, hsplit, Array.findSome?_append, hnone, Option.none_or,
    Array.findSome?_singleton, hj, Option.some_or]

theorem pos_eq_of_mem_before {r : Remap} {i k j : Nat} (hki : k < i) (hk : k < r.old.size)
    (hj : r.cur.idxOf? r.old[k] = some j)
    (hafter : ∀ k' (h : k' < r.old.size), k < k' → r.old[k'] ∉ r.cur) :
    r.pos i = j + 1 := by
  have hnone {s t : Nat} (hs : k < s) : ∀ x ∈ r.old.extract s t, r.cur.idxOf? x = none := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Array.mem_extract_iff_getElem.1 hx
    exact Array.idxOf?_eq_none_iff.2 (hafter _ _ (by grind))
  have hsplit : r.old.extract 0 i =
      r.old.extract 0 k ++ (#[r.old[k]] ++ r.old.extract (k + 1) i) := by
    ext <;> grind
  have hrev : (r.old.extract (k + 1) i).reverse.findSome? (r.cur.idxOf? ·) = none :=
    Array.findSome?_eq_none_iff.2 fun x hx =>
      hnone (Nat.lt_succ_self k) x (Array.mem_reverse.1 hx)
  simp only [pos, Array.findSome?_eq_none_iff.2 (hnone hki), hsplit, Array.reverse_append,
    Array.findSome?_append, hrev, Option.none_or, show #[r.old[k]].reverse = #[r.old[k]] from rfl,
    Array.findSome?_singleton, hj, Option.some_or]

theorem pos_eq_of_forall_not_mem {r : Remap} {i : Nat} (h : ∀ x ∈ r.old, x ∉ r.cur) :
    r.pos i = min i r.cur.size := by
  have hnone (s t : Nat) : ∀ x ∈ r.old.extract s t, r.cur.idxOf? x = none := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Array.mem_extract_iff_getElem.1 hx
    exact Array.idxOf?_eq_none_iff.2 (h _ (Array.getElem_mem _))
  simp only [pos, Array.findSome?_eq_none_iff.2 (hnone _ _),
    Array.findSome?_eq_none_iff.2 fun x hx => hnone 0 i x (Array.mem_reverse.1 hx)]

theorem filterMap_idxOf?_extract_of_nodup (r : Remap) (hnd : r.cur.toList.Nodup) {s : Nat} :
    ∀ n, s + n ≤ r.cur.size →
      (r.cur.extract s (s + n)).filterMap r.cur.idxOf? = Array.range' s n
  | 0, _ => by simp [show r.cur.extract s s = #[] by grind]
  | n + 1, h => by
    rw [← Nat.add_assoc, Array.extract_succ_right (by grind) (by grind)]
    simp only [Array.filterMap_push, Array.size_push, idxOf?_getElem_of_nodup hnd]
    rw [r.filterMap_idxOf?_extract_of_nodup hnd (s := s) n (by grind), Array.range'_1_concat,
      Array.push_eq_append]

theorem elem_self {ids : Array NodeId} (hnd : ids.toList.Nodup) {i : Nat} (hi : i < ids.size) :
    Remap.elem ⟨ids, ids⟩ i = some i := by
  simp [elem, hi, idxOf?_getElem_of_nodup hnd hi]

theorem pos_self {ids : Array NodeId} (hnd : ids.toList.Nodup) {i : Nat} (hi : i ≤ ids.size) :
    Remap.pos ⟨ids, ids⟩ i = i := by
  have hget (k : Nat) (hk : k < ids.size) : ids.idxOf? ids[k] = some k :=
    idxOf?_getElem_of_nodup hnd hk
  rcases Nat.lt_or_ge i ids.size with hlt | hge
  · exact pos_eq_of_mem_after (k := i) (Nat.le_refl i) (by grind) (hget i hlt) (by grind)
  · rcases Nat.eq_zero_or_pos ids.size with hz | hpos
    · rw [pos_eq_of_forall_not_mem (by grind)]
      grind
    · have := pos_eq_of_mem_before (r := ⟨ids, ids⟩) (i := i) (k := ids.size - 1) (by grind)
        (by grind) (hget _ (by grind)) (by grind)
      grind

theorem range_self {ids : Array NodeId} (hnd : ids.toList.Nodup) {s t : Nat} (hst : s < t)
    (ht : t ≤ ids.size) : Remap.range ⟨ids, ids⟩ s t = some (s, t) := by
  have := filterMap_idxOf?_extract_of_nodup ⟨ids, ids⟩ hnd (s := s) (t - s) (by grind)
  grind [range_eq_some_iff]
