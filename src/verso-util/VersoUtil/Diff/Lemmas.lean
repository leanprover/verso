/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoUtil.Diff
import all VersoUtil.Diff
import VersoUtil.Diff.Subarray
import Std.WP
import Std.Data.HashMap.Lemmas

set_option experimental.vcgen true

/-!
The specification of `diff`: a diff's skipped and deleted entries are the original array, and its
skipped and inserted entries are the edited array.

Elements are compared by their images under a function `f` for which `a == b` exactly when
`f a = f b`, such as `String.Slice.copy` for string slices.
-/

namespace Verso.Diff

open Std.WP Lean.Order

attribute [local grind unfold] bne

attribute [local grind =] Subarray.getElem_eq_getElem_toList Subarray.toList_take
  Subarray.toList_drop

/-- The element of a diff entry that comes from the original array, if there is one. -/
@[simp, grind =]
public def originalElem? : Action × α → Option α
  | (.insert, _) => none
  | (_, x) => some x

/-- The element of a diff entry that comes from the edited array, if there is one. -/
@[simp, grind =]
public def editedElem? : Action × α → Option α
  | (.delete, _) => none
  | (_, x) => some x

/-! # The Loops of `diff` -/

/--
Whether a diff's entries give the original and the edited arrays, with elements compared by their
images under `f`.
-/
def Reconstructs (f : α → β) (original edited : Array α) (out : Array (Action × α)) : Prop :=
  (out.toList.filterMap originalElem?).map f = original.toList.map f ∧
    (out.toList.filterMap editedElem?).map f = edited.toList.map f

/-- The invariant of `diff`'s loops. -/
@[local grind unfold]
def WalkInv (f : α → β) (original edited : Array α) (out : Array (Action × α)) (i j : Nat)
    (rest : List α) : Prop :=
  (out.toList.filterMap originalElem?).map f = (original.toList.map f).take i ∧
    (out.toList.filterMap editedElem?).map f = (edited.toList.map f).take j ∧
    (rest.map f).Sublist ((original.toList.map f).drop i) ∧
    (rest.map f).Sublist ((edited.toList.map f).drop j)

@[local grind unfold]
def MatchesAt (f : α → β) (xs : Array α) (i : Nat) (d : α) : Prop :=
  ∃ h : i < xs.size, f xs[i] = f d

@[local grind unfold]
def WalkInv.deleting (f : α → β) (original edited : Array α) (j : Nat) (d : α)
    (rest : List α) : WhileInvariant (Array (Action × α) × Nat) Prop :=
  WhileInvariant.mk fun done b =>
    WalkInv f original edited b.1 b.2 j (d :: rest) ∧ (done = true → MatchesAt f original b.2 d)

@[local grind unfold]
def WalkInv.inserting (f : α → β) (original edited : Array α) (i : Nat) (d : α)
    (rest : List α) : WhileInvariant (Array (Action × α) × Nat) Prop :=
  WhileInvariant.mk fun done b =>
    WalkInv f original edited b.1 i b.2 (d :: rest) ∧ MatchesAt f original i d ∧
      (done = true → MatchesAt f edited b.2 d)

@[local grind unfold]
def WalkInv.deletingRest (f : α → β) (original edited : Array α) (j : Nat) :
    WhileInvariant (Array (Action × α) × Nat) Prop :=
  WhileInvariant.mk fun done b =>
    WalkInv f original edited b.1 b.2 j [] ∧ (done = true → original.size ≤ b.2)

@[local grind unfold]
def WalkInv.insertingRest (f : α → β) (original edited : Array α) (i : Nat) :
    WhileInvariant (Array (Action × α) × Nat) Prop :=
  WhileInvariant.mk fun done b =>
    WalkInv f original edited b.1 i b.2 [] ∧ original.size ≤ i ∧
      (done = true → edited.size ≤ b.2)

theorem sublist_of_cons_sublist_cons_of_ne {a b : β} {l l' : List β} (hne : b ≠ a)
    (h : (a :: l).Sublist (b :: l')) : (a :: l).Sublist l' := by
  grind

@[local grind ←]
theorem walkInv_delete {f : α → β} {original edited : Array α} {out : Array (Action × α)}
    {i j : Nat} {rest : List α} (hinv : WalkInv f original edited out i j rest)
    (hi : i < original.size) (hne : (rest.map f).head? ≠ some (f original[i])) :
    WalkInv f original edited (out.push (.delete, original[i])) (i + 1) j rest := by
  have hdrop := List.drop_eq_getElem_cons (l := original.toList.map f) (i := i) (by grind)
  cases rest <;> grind [List.take_add_one, sublist_of_cons_sublist_cons_of_ne]

@[local grind ←]
theorem walkInv_insert {f : α → β} {original edited : Array α} {out : Array (Action × α)}
    {i j : Nat} {rest : List α} (hinv : WalkInv f original edited out i j rest)
    (hj : j < edited.size) (hne : (rest.map f).head? ≠ some (f edited[j])) :
    WalkInv f original edited (out.push (.insert, edited[j])) i (j + 1) rest := by
  have hdrop := List.drop_eq_getElem_cons (l := edited.toList.map f) (i := j) (by grind)
  cases rest <;> grind [List.take_add_one, sublist_of_cons_sublist_cons_of_ne]

@[local grind ←]
theorem walkInv_skip {f : α → β} {original edited : Array α} {out : Array (Action × α)}
    {i j : Nat} {d : α} {rest : List α} (hinv : WalkInv f original edited out i j (d :: rest))
    (hi : MatchesAt f original i d) (hj : MatchesAt f edited j d) :
    WalkInv f original edited (out.push (.skip, d)) (i + 1) (j + 1) rest := by
  have hdrop := List.drop_eq_getElem_cons (l := original.toList.map f) (i := i) (by grind)
  have hdrop' := List.drop_eq_getElem_cons (l := edited.toList.map f) (i := j) (by grind)
  grind [List.take_add_one]

@[local grind →]
theorem WalkInv.lt_size {f : α → β} {original edited : Array α} {out : Array (Action × α)}
    {i j : Nat} {d : α} {rest : List α} (hinv : WalkInv f original edited out i j (d :: rest)) :
    i < original.size ∧ j < edited.size := by
  let ⟨_, _, h, h'⟩ := hinv
  grind [h.length_le, h'.length_le]

@[local grind ←]
theorem walkInv_start {f : α → β} {original edited ds : Array α}
    (horig : (ds.toList.map f).Sublist (original.toList.map f))
    (hedit : (ds.toList.map f).Sublist (edited.toList.map f)) :
    WalkInv f original edited #[] 0 0 ds.toList := by
  grind

@[local grind →]
theorem reconstructs_of_walkInv {f : α → β} {original edited : Array α}
    {out : Array (Action × α)} {i j : Nat} (hinv : WalkInv f original edited out i j [])
    (hi : original.size ≤ i) (hj : edited.size ≤ j) : Reconstructs f original edited out := by
  grind [Reconstructs, List.take_of_length_le]

@[local spec low]
theorem triple_id {post : α → Prop} {eposts : EStack⟨⟩} (x : Id α) :
    Triple x (post x) post eposts :=
  ⟨fun h => by rwa [Id.wp_apply_eq]⟩

theorem reconstructs_diff_of_pos [BEq α] [Hashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) {original edited : Array α}
    (hpos : 0 < original.size ∧ 0 < edited.size)
    (horig : ((lcs original.toSubarray edited.toSubarray).toList.map f).Sublist
      (original.toList.map f))
    (hedit : ((lcs original.toSubarray edited.toSubarray).toList.map f).Sublist
      (edited.toList.map f)) :
    Reconstructs f original edited (diff original edited) := by
  rw [diff, dite_eq_right (by grind), dite_eq_right (by grind)]
  apply Id.of_run_eq_wp rfl (Reconstructs f original edited)
  vcgen invariants
    | inv1 => fun _ rest (out, i, j) => WalkInv f original edited out i j rest
    | inv2 _ _ j _ => WalkInv.deletingRest f original edited j
    | inv3 => Variant.ofMeasure fun ((_, i) : _ × Nat) => original.size - i
    | inv4 _ _ _ _ _ i _ => WalkInv.insertingRest f original edited i
    | inv5 => Variant.ofMeasure fun ((_, j) : _ × Nat) => edited.size - j
    | inv6 _ d rest _ _ _ j _ => WalkInv.deleting f original edited j d rest
    | inv7 => Variant.ofMeasure fun ((_, i) : _ × Nat) => original.size - i
    | inv8 _ d rest _ _ _ _ _ _ i _ => WalkInv.inserting f original edited i d rest
    | inv9 => Variant.ofMeasure fun ((_, j) : _ × Nat) => edited.size - j
  with finish

theorem reconstructs_diff_of_size_eq_zero [BEq α] [Hashable α] {f : α → β}
    {original edited : Array α} (h : ¬(0 < original.size ∧ 0 < edited.size)) :
    Reconstructs f original edited (diff original edited) := by
  rw [diff]
  split
  · rw [Array.eq_empty_of_size_eq_zero (xs := original) (by grind)]
    simp [Reconstructs, List.filterMap_map, Function.comp_def]
  · rw [dite_eq_left (by grind), Array.eq_empty_of_size_eq_zero (xs := edited) (by grind)]
    simp [Reconstructs, List.filterMap_map, Function.comp_def]

public theorem filterMap_diff_of_sublist [BEq α] [Hashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) {original edited : Array α}
    (horig : ((lcs original.toSubarray edited.toSubarray).toList.map f).Sublist
      (original.toList.map f))
    (hedit : ((lcs original.toSubarray edited.toSubarray).toList.map f).Sublist
      (edited.toList.map f)) :
    ((diff original edited).toList.filterMap originalElem?).map f = original.toList.map f ∧
      ((diff original edited).toList.filterMap editedElem?).map f = edited.toList.map f := by
  by_cases h : 0 < original.size ∧ 0 < edited.size
  · exact reconstructs_diff_of_pos hf h horig hedit
  · exact reconstructs_diff_of_size_eq_zero h

/-! # The Histogram -/

/-- The invariant of the loops that build `lcs`'s histogram. -/
def HistInv [BEq α] [Hashable α] (f : α → β) (left right : Subarray α)
    (hist : Std.HashMap α (Histogram.Entry α left.size right.size)) : Prop :=
  ∀ k v, hist[k]? = some v →
    (∀ li, v.leftIndex = some li → f left[li] = f k) ∧
      (∀ ri, v.rightIndex = some ri → f right[ri] = f k)

@[local grind ←]
theorem histInv_empty [BEq α] [Hashable α] {f : α → β} {left right : Subarray α} :
    HistInv f left right ∅ := by
  simp [HistInv]

@[local grind ←]
theorem histInv_addLeft [BEq α] [Hashable α] [LawfulHashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) {left right : Subarray α}
    {hist : Std.HashMap α (Histogram.Entry α left.size right.size)}
    (h : HistInv f left right hist) {i : Nat} (hi : i < left.size) :
    HistInv f left right (Histogram.addLeft hist ⟨i, hi⟩ left[i]) := by
  have := equivBEq_of_iff_apply_eq f hf
  grind [HistInv, Histogram.addLeft]

@[local grind ←]
theorem histInv_addRight [BEq α] [Hashable α] [LawfulHashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) {left right : Subarray α}
    {hist : Std.HashMap α (Histogram.Entry α left.size right.size)}
    (h : HistInv f left right hist) {i : Nat} (hi : i < right.size) :
    HistInv f left right (Histogram.addRight hist ⟨i, hi⟩ right[i]) := by
  have := equivBEq_of_iff_apply_eq f hf
  grind [HistInv, Histogram.addRight]

/-- The invariant of the loop that chooses `lcs`'s best element. -/
@[local grind unfold]
def BestInv (f : α → β) (left right : Subarray α)
    (best : Option (Nat × α × Fin left.size × Fin right.size)) : Prop :=
  ∀ c v li ri, best = some (c, v, li, ri) → f left[li] = f v ∧ f right[ri] = f v

@[local grind →]
theorem apply_eq_of_toList_eq [BEq α] [Hashable α] [LawfulHashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) {left right : Subarray α}
    {hist : Std.HashMap α (Histogram.Entry α left.size right.size)}
    (h : HistInv f left right hist) {k : α} {e : Histogram.Entry α left.size right.size}
    {pre post} (hl : hist.toList = pre ++ (k, e) :: post) {li : Fin left.size}
    {ri : Fin right.size} {lc rc : Nat} {wl wr} (he : e = ⟨lc, some li, wl, rc, some ri, wr⟩) :
    f left[li] = f k ∧ f right[ri] = f k := by
  have := equivBEq_of_iff_apply_eq f hf
  have : (k, e) ∈ hist.toList := by simp [hl]
  grind [HistInv, Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some]

/-! # The Common Prefix and Suffix -/

theorem eq_append_of_matchPrefix_go [BEq α] {f : α → β} (hf : ∀ a b, (a == b) = true ↔ f a = f b)
    {left right : Subarray α} {pref : Array α}
    (hl : pref.toList = left.toList.take pref.size)
    (hr : pref.toList.map f = (right.toList.take pref.size).map f) {p : Array α}
    {l r : Subarray α} (hgo : matchPrefix.go left right pref = (p, l, r)) :
    left.toList = p.toList ++ l.toList ∧ right.toList.map f = (p.toList ++ r.toList).map f := by
  fun_induction matchPrefix.go left right pref with
  | case1 pref i hlt heq ih => apply ih _ _ hgo <;> grind [List.take_add_one]
  | case2 | case3 => grind [List.take_append_drop]

theorem eq_append_of_matchSuffix_go [BEq α] {f : α → β} (hf : ∀ a b, (a == b) = true ↔ f a = f b)
    {left right : Subarray α} {i : Nat} (hl : i ≤ left.size) (hr : i ≤ right.size)
    (h : (left.toList.drop (left.size - i)).map f = (right.toList.drop (right.size - i)).map f)
    {l r : Subarray α} {s : Array α} (hgo : matchSuffix.go left right i = (l, r, s)) :
    left.toList = l.toList ++ s.toList ∧ right.toList.map f = (r.toList ++ s.toList).map f := by
  fun_induction matchSuffix.go left right i with
  | case1 i hlt heq ih =>
    refine ih (by grind) (by grind) ?_ hgo
    have hL := List.drop_eq_getElem_cons (l := left.toList) (i := left.size - (i + 1)) (by grind)
    have hR := List.drop_eq_getElem_cons (l := right.toList) (i := right.size - (i + 1)) (by grind)
    grind
  | case2 | case3 => grind [List.take_append_drop]

theorem map_eq_of_matchPrefix_of_matchSuffix [BEq α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b)
    {left right left' right' left'' right'' : Subarray α} {pref suff : Array α} (hpref : matchPrefix left right = (pref, left', right'))
    (hsuff : matchSuffix left' right' = (left'', right'', suff)) :
    left.toList.map f = (pref.toList ++ left''.toList ++ suff.toList).map f ∧
      right.toList.map f = (pref.toList ++ right''.toList ++ suff.toList).map f := by
  have := eq_append_of_matchPrefix_go hf (pref := #[]) (by simp) (by simp) hpref
  have := eq_append_of_matchSuffix_go hf (i := 0) (by simp) (by simp) (by grind [List.drop_of_length_le])
    hsuff
  grind

/-! # The Common Subsequence -/

theorem sublist_of_split {f : α → β} {xs : Subarray α} {i : Fin xs.size} {a b : List α}
    {v : α} (ha : (a.map f).Sublist ((xs.split ⟨i, by grind⟩).1.toList.map f))
    (hb : (b.map f).Sublist (((xs.split ⟨i, by grind⟩).2.drop 1).toList.map f))
    (hv : f xs[i] = f v) : ((a ++ v :: b).map f).Sublist (xs.toList.map f) := by
  have hx := List.drop_eq_getElem_cons (l := xs.toList) (i := i) (by simp)
  rw [← List.take_append_drop i xs.toList, hx]
  grind [List.Sublist.append, List.Sublist.cons_cons]

theorem append_sublist_of_split {f : α → β} {L : List α} {pref suff A B : Array α} {xs : Subarray α}
    {i : Fin xs.size} {v : α}
    (hL : L.map f = (pref.toList ++ xs.toList ++ suff.toList).map f)
    (ha : (A.toList.map f).Sublist ((xs.split ⟨i, by grind⟩).1.toList.map f))
    (hb : (B.toList.map f).Sublist (((xs.split ⟨i, by grind⟩).2.drop 1).toList.map f))
    (hv : f xs[i] = f v) :
    ((pref ++ A ++ #[v] ++ B ++ suff).toList.map f).Sublist (L.map f) := by
  simpa [hL] using (sublist_of_split ha hb hv).append (List.Sublist.refl (suff.toList.map f))

local grind_pattern append_sublist_of_split =>
  ((pref ++ A ++ #[v] ++ B ++ suff).toList.map f).Sublist (L.map f), xs[i]

@[local grind →]
theorem append_sublist_of_map_eq {f : α → β} {L : List α} {pref suff : Array α} {xs : Subarray α}
    (hL : L.map f = (pref.toList ++ xs.toList ++ suff.toList).map f) :
    ((pref ++ suff).toList.map f).Sublist (L.map f) := by
  simp [hL]

/-- The result of `lcs` is a common subsequence of its inputs. -/
public theorem map_lcs_sublist [BEq α] [Hashable α] [LawfulHashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) (left right : Subarray α) :
    ((lcs left right).toList.map f).Sublist (left.toList.map f) ∧
      ((lcs left right).toList.map f).Sublist (right.toList.map f) := by
  fun_induction lcs left right with
  | case1 left right ih2 ih1 =>
  split
  next pref left' right' hpref =>
  split
  next left'' right'' suff hsuff =>
  have hmap := map_eq_of_matchPrefix_of_matchSuffix hf hpref hsuff
  specialize ih1 pref left' right' hpref left'' right'' suff hsuff
  specialize ih2 pref left' right' hpref left'' right'' suff hsuff
  apply Id.of_run_eq_wp rfl (fun (r : Array α) =>
    (r.toList.map f).Sublist (left.toList.map f) ∧ (r.toList.map f).Sublist (right.toList.map f))
  vcgen invariants
    | inv1 => fun _ _ hist => HistInv f left'' right'' hist
    | inv2 => fun _ _ hist => HistInv f left'' right'' hist
    | inv3 => fun _ _ best => BestInv f left'' right'' best
  with finish

/-! # The Specification -/

/--
When two elements are `==` exactly when their images under {name}`f` are equal, the images of a
diff's skipped and deleted entries are the images of the original array, and the images of its
skipped and inserted entries are the images of the edited array.
-/
public theorem filterMap_diff [BEq α] [Hashable α] [LawfulHashable α] {f : α → β}
    (hf : ∀ a b, (a == b) = true ↔ f a = f b) (original edited : Array α) :
    ((diff original edited).toList.filterMap originalElem?).map f = original.toList.map f ∧
      ((diff original edited).toList.filterMap editedElem?).map f = edited.toList.map f := by
  grind [map_lcs_sublist, filterMap_diff_of_sublist]

/--
For elements with a lawful `==`, a diff's skipped and deleted entries are the original array, and
its skipped and inserted entries are the edited array.
-/
public theorem filterMap_diff_of_lawfulBEq [BEq α] [LawfulBEq α] [Hashable α]
    (original edited : Array α) :
    (diff original edited).toList.filterMap originalElem? = original.toList ∧
      (diff original edited).toList.filterMap editedElem? = edited.toList := by
  simpa using filterMap_diff (f := id) (fun _ _ => beq_iff_eq) original edited
