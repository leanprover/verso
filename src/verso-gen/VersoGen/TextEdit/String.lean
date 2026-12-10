/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Init.Data.String.Search
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Search
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.Char
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.Intercalate
import Init.Data.Iterators.Lemmas.Basic
import Init.Data.Iterators.Lemmas.Consumers.Collect

set_option doc.verso true

/-!
Facts about Lean's strings that Lean doesn't provide.
-/

namespace VersoGen.TextEdit

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/--
The pieces given by {name}`String.Slice.splitInclusive` from {name}`currPos` on, for a list of its
searcher's steps.
-/
def splitInclusiveFromSteps {s : Slice} (currPos : s.Pos) : List (SearchStep s) → List Slice
  | [] => if currPos != s.endPos then [s.sliceFrom currPos] else []
  | .rejected .. :: l => splitInclusiveFromSteps currPos l
  | .matched _ q :: l => s.slice! currPos q :: splitInclusiveFromSteps q l

theorem toList_splitInclusive_eq_splitInclusiveFromSteps {ρ : Type} {pat : ρ} {σ : Slice → Type}
    [ToForwardSearcher pat σ] [∀ s, Std.Iterator (σ s) Id (SearchStep s)]
    [∀ s, Std.Iterators.Finite (σ s) Id] {s : Slice} (it : Std.Iter (α := σ s) (SearchStep s))
    (currPos : s.Pos) :
    (Std.Iter.mk (α := SplitInclusiveIterator pat s) (.operating currPos it)).toList =
      splitInclusiveFromSteps currPos it.toList := by
  induction it using Std.Iter.inductSteps generalizing currPos with | step it ihy ihs
  rw [Std.Iter.toList_eq_match_step, Std.Iter.step_eq]
  conv => rhs; rw [Std.Iter.toList_eq_match_step]
  simp only [Std.Iter.toIterM_mk]
  cases it.step using Std.PlausibleIterStep.casesOn with
  | yield it out h => cases out <;> simp [splitInclusiveFromSteps, ← ihy h]
  | skip it h => simp [← ihs h]
  | done =>
    by_cases hc : currPos = s.endPos <;>
      simp [splitInclusiveFromSteps, Std.Iter.toList_eq_match_step (it := Std.Iter.mk _),
        Std.Iter.step_eq, hc]

theorem join_splitInclusiveFromSteps {ρ : Type} {pat : ρ} [PatternModel pat]
    [StrictPatternModel pat] {s : Slice} {pos currPos : s.Pos} {l : List (SearchStep s)}
    (h : IsValidSearchFrom pat pos l) (hle : currPos ≤ pos) :
    String.join ((splitInclusiveFromSteps currPos l).map Slice.copy) =
      (s.sliceFrom currPos).copy := by
  induction h generalizing currPos with
  | endPos =>
    simp only [splitInclusiveFromSteps]
    split
    · simp [join_cons, join_nil]
    · simp_all
  | @matched _ p q hm _ ih =>
    rw [splitInclusiveFromSteps, List.map_cons, join_cons, ih (Std.le_refl _)]
    let ⟨t, e1, e2⟩ := (currPos.splits.le_iff_exists_eq_append q.splits).1
      (Std.le_trans hle (Std.le_of_lt hm.lt))
    have hp := currPos.splits
    have hq := q.splits
    rw [e2] at hp
    rw [e1] at hq
    let ⟨hpq, hcopy⟩ := Slice.copy_slice_eq_iff_splits.2 ⟨_, _, hp, hq⟩
    rw [← Slice.slice_eq_slice! (h := hpq), hcopy, e2]
  | mismatched hlt _ _ ih => exact ih (Std.le_trans hle (Std.le_of_lt hlt))

public theorem join_splitInclusive {s : String} :
    String.join ((s.splitInclusive '\n').toList.map Slice.copy) = s := by
  simp only [String.splitInclusive, Slice.splitInclusive]
  rw [toList_splitInclusive_eq_splitInclusiveFromSteps,
    join_splitInclusiveFromSteps (LawfulToForwardSearcherModel.isValidSearchFrom_toList _)
      (Std.le_refl _)]
  simp

public theorem extract_eq_of_splits {s t₁ t t₂ : String} {p q : s.Pos}
    (hp : p.Splits t₁ (t ++ t₂)) (hq : q.Splits (t₁ ++ t) t₂) : s.extract p q = t := by
  let ⟨h, hcopy⟩ := copy_slice_eq_iff_splits.2 ⟨t₁, t₂, hp, hq⟩
  rw [extract_eq_copy_slice _ _ h, hcopy]

public theorem Pos.Splits.extract_startPos {s t₁ t₂ : String} {p : s.Pos} (h : p.Splits t₁ t₂) :
    s.extract s.startPos p = t₁ :=
  extract_eq_of_splits (t₁ := "") (t := t₁) (t₂ := t₂)
    ⟨by rw [empty_append, h.eq_append], by simp⟩ (by rwa [empty_append])

public theorem Pos.Splits.extract_endPos {s t₁ t₂ : String} {p : s.Pos} (h : p.Splits t₁ t₂) :
    s.extract p s.endPos = t₂ :=
  extract_eq_of_splits (t₁ := t₁) (t := t₂) (t₂ := "") (by rwa [append_empty])
    ⟨by rw [append_empty, h.eq_append], by rw [String.offset_endPos, h.eq_append]⟩

public theorem exists_eq_append_of_append_eq_append {x y x' y' : String} (h : x ++ y = x' ++ y')
    (hle : x.utf8ByteSize ≤ x'.utf8ByteSize) : ∃ u, x' = x ++ u ∧ y = u ++ y' := by
  have hp := String.Pos.splits_ofEqAppend (s := x ++ y) rfl
  have hq := String.Pos.splits_ofEqAppend h
  refine (hp.le_iff_exists_eq_append hq).1 ?_
  rw [String.Pos.le_iff, hp.offset_eq_rawEndPos, hq.offset_eq_rawEndPos, Pos.Raw.le_iff]
  simpa using hle

@[simp]
public theorem append_push {s t : String} {c : Char} : s ++ t.push c = (s ++ t).push c := by
  simp only [push_eq_append, append_assoc]

/-- The text between the ends of {lit}`a` and {lit}`a ++ b` in {lit}`a ++ b ++ c` is {lit}`b`. -/
public theorem copy_slice!_pos! {a b c : String} :
    ((a ++ b ++ c).slice! ((a ++ b ++ c).pos! a.rawEndPos)
      ((a ++ b ++ c).pos! (a ++ b).rawEndPos)).copy = b := by
  have h1 : a.rawEndPos.IsValid (a ++ b ++ c) := by
    simpa only [append_assoc] using Pos.Raw.isValid_rawEndPos.append_right (b ++ c)
  have h2 : (a ++ b).rawEndPos.IsValid (a ++ b ++ c) := Pos.Raw.isValid_rawEndPos.append_right c
  let ⟨h, hcopy⟩ := (String.copy_slice_eq_iff_splits (pos₁ := (a ++ b ++ c).pos _ h1)
    (pos₂ := (a ++ b ++ c).pos _ h2) (t := b)).2 ⟨a, c, ⟨by simp [append_assoc], rfl⟩, ⟨rfl, rfl⟩⟩
  rw [pos!_eq_pos h1, pos!_eq_pos h2, ← String.slice_eq_slice! (h := h), hcopy]
