/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Difference
import all VersoGen.Fuzz.Difference
import Std.WP
import VersoGen.Server.Basic.Lemmas
import Verso.Instances

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Fuzz

open Verso.Doc.Concrete (BlockOutline)

public section

deriving instance ReflBEq, LawfulBEq for LspFeature

end

public theorem blockContext_eq_inBlock {blocks : Array BlockOutline} {pos : String.Pos.Raw}
    {before? after? : Option BlockOutline} {b : BlockOutline}
    (h : blockContext blocks pos = .inBlock before? b after?) :
    b ∈ blocks ∧ b.range?.isSome ∧ b.startPos ≤ pos ∧ pos ≤ b.stopPos := by
  simp only [blockContext] at h
  split at h <;> grind [Array.findFinIdx?_eq_some_iff, Array.getElem_mem]

public theorem blockContext_eq_outside {blocks : Array BlockOutline} {pos : String.Pos.Raw}
    {before? after? : Option BlockOutline} (h : blockContext blocks pos = .outside before? after?)
    {b : BlockOutline} (hb : b ∈ blocks) (hr : b.range?.isSome) :
    pos < b.startPos ∨ b.stopPos < pos := by
  simp only [blockContext] at h
  split at h <;> grind [Array.findFinIdx?_eq_none_iff]

public theorem blockContext_of_forall_stopPos_lt {blocks : Array BlockOutline}
    {pos : String.Pos.Raw}
    (h : ∀ b ∈ blocks, b.range?.isSome → b.startPos ≤ b.stopPos ∧ b.stopPos < pos) :
    blockContext blocks pos = .outside (blocks.filter (·.range?.isSome)).back? none := by
  simp only [blockContext]
  split
  · grind [Array.findFinIdx?_eq_some_iff, Array.getElem_mem]
  · have hbefore : (blocks.filter (·.range?.isSome)).filter (·.stopPos < pos) =
        blocks.filter (·.range?.isSome) := by
      grind [Array.filter_eq_self]
    have hafter : (blocks.filter (·.range?.isSome)).find? (pos < ·.startPos) = none := by
      grind
    rw [hbefore, hafter]

attribute [local grind =] Array.append_eq_empty_iff Array.map_eq_empty_iff

open Std.WP in
theorem diagnosticChanges_eq_empty_iff {inc cold : Array Server.TextDiagnostic} :
    diagnosticChanges inc cold = #[] ↔
      cold.foldl Array.erase inc = #[] ∧ inc.foldl Array.erase cold = #[] := by
  generalize h : diagnosticChanges inc cold = r
  apply Id.of_run_eq_wp h
    (fun r => r = #[] ↔ cold.foldl Array.erase inc = #[] ∧ inc.foldl Array.erase cold = #[])
  vcgen [diagnosticChanges] invariants
  · fun pref _ (onlyCold, changes) =>
      changes.size = pref.length ∧ (changes.size = 0 → onlyCold = inc.foldl Array.erase cold)
  with finish

theorem count_foldl_erase {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs ys : Array α) :
    (ys.foldl Array.erase xs).count a = xs.count a - ys.count a := by
  rcases ys with ⟨ys⟩
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_toArray', List.foldl_cons, List.count_toArray, List.count_cons] at ih ⊢
    grind [Array.count_erase]

theorem foldl_erase_eq_empty_iff {α : Type} [BEq α] [LawfulBEq α] {xs ys : Array α} :
    ys.foldl Array.erase xs = #[] ↔ ∀ a, xs.count a ≤ ys.count a := by
  simp only [Array.eq_empty_iff_forall_not_mem, ← Array.count_eq_zero, count_foldl_erase,
    Nat.sub_eq_zero_iff_le]

open Server

/-- The re-elaborating server's diagnostic of a change, if the change has one. -/
public def Change.reElaboratingDiagnostic? : Change → Option TextDiagnostic
  | .diagnostic d _ _ | .onlyDiagnostic .reElaborating d => some d
  | _ => none

/-- The cold server's diagnostic of a change, if the change has one. -/
public def Change.coldDiagnostic? : Change → Option TextDiagnostic
  | .diagnostic _ c _ | .onlyDiagnostic .cold c => some c
  | _ => none

theorem perm_cons_eraseIdx {l : List α} {k : Nat} (hk : k < l.length) :
    (l[k] :: l.eraseIdx k).Perm l := by
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  exact List.perm_middle.symm

def PairsHaveSameRanges (changes : Array Change) : Prop :=
  ∀ d c s, Change.diagnostic d c s ∈ changes → d.pos = c.pos ∧ d.endPos = c.endPos

/-- The invariant of the loop of {name}`diagnosticChanges`. -/
structure ChangesInv (inc cold : Array TextDiagnostic) (pref : List TextDiagnostic)
    (onlyCold : Array TextDiagnostic) (changes : Array Change) : Prop where
  reElaborating : changes.toList.filterMap Change.reElaboratingDiagnostic? = pref
  perm_cold : (changes.toList.filterMap Change.coldDiagnostic? ++ onlyCold.toList).Perm
    (inc.foldl Array.erase cold).toList
  pairs : PairsHaveSameRanges changes

attribute [local grind cases] ChangesInv
attribute [local grind intro] ChangesInv

@[local grind ←]
theorem changesInv_start {inc cold : Array TextDiagnostic} :
    ChangesInv inc cold [] (inc.foldl Array.erase cold) #[] :=
  ⟨rfl, by simp, nofun⟩

@[local grind ←]
theorem changesInv_finish {inc cold : Array TextDiagnostic} {pref : List TextDiagnostic}
    {onlyCold : Array TextDiagnostic} {changes : Array Change}
    (h : ChangesInv inc cold pref onlyCold changes) :
    ChangesInv inc cold pref #[] (changes ++ onlyCold.map (.onlyDiagnostic .cold)) := by
  let ⟨hre, hperm, hpairs⟩ := h
  refine ⟨by simp [List.filterMap_map, Function.comp_def, Change.reElaboratingDiagnostic?, hre],
    by simpa [List.filterMap_map, Function.comp_def, Change.coldDiagnostic?] using hperm, ?_⟩
  grind [PairsHaveSameRanges]

@[local grind .]
theorem range_eq_of_counterpart {d : TextDiagnostic} {cs : Array TextDiagnostic} {k : Fin cs.size}
    (hk : ((cs.findFinIdx? fun c => (d.pos == c.pos && d.endPos == c.endPos) &&
        d.severity == c.severity).orElse fun _ =>
      cs.findFinIdx? fun c => d.pos == c.pos && d.endPos == c.endPos) = some k) :
    d.pos = cs[k].pos ∧ d.endPos = cs[k].endPos := by
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Array.findFinIdx?_eq_some_iff] at hk
  grind

@[local grind ←]
theorem changesInv_pair {inc cold : Array TextDiagnostic} {pref : List TextDiagnostic}
    {onlyCold : Array TextDiagnostic} {changes : Array Change} {d : TextDiagnostic}
    {k : Fin onlyCold.size} {spans : TextSpans} (h : ChangesInv inc cold pref onlyCold changes)
    (hrange : d.pos = onlyCold[k].pos ∧ d.endPos = onlyCold[k].endPos) :
    ChangesInv inc cold (pref ++ [d]) (onlyCold.eraseIdx k)
      (changes.push (.diagnostic d onlyCold[k] spans)) := by
  let ⟨hre, hperm, hpairs⟩ := h
  refine ⟨by simp [hre, Change.reElaboratingDiagnostic?], ?_, ?_⟩
  · have hk := perm_cons_eraseIdx (l := onlyCold.toList) (k := k) (by simp)
    rw [Array.getElem_toList] at hk
    simpa [Change.coldDiagnostic?] using (List.Perm.append_left _ hk).trans hperm
  · grind [PairsHaveSameRanges]

@[local grind ←]
theorem changesInv_unpaired {inc cold : Array TextDiagnostic} {pref : List TextDiagnostic}
    {onlyCold : Array TextDiagnostic} {changes : Array Change} {d : TextDiagnostic}
    (h : ChangesInv inc cold pref onlyCold changes) :
    ChangesInv inc cold (pref ++ [d]) onlyCold
      (changes.push (.onlyDiagnostic .reElaborating d)) := by
  grind [PairsHaveSameRanges, Change.reElaboratingDiagnostic?, Change.coldDiagnostic?]

open Std.WP in
theorem changesInv_diagnosticChanges {inc cold : Array TextDiagnostic} :
    ChangesInv inc cold (cold.foldl Array.erase inc).toList #[] (diagnosticChanges inc cold) := by
  generalize h : diagnosticChanges inc cold = r
  apply Id.of_run_eq_wp h
    (fun r => ChangesInv inc cold (cold.foldl Array.erase inc).toList #[] r)
  vcgen [diagnosticChanges] invariants
  · fun pref _ (onlyCold, changes) => ChangesInv inc cold pref onlyCold changes
  with finish

/--
The re-elaborating server's diagnostics in the changes given by {name}`diagnosticChanges` are its
surplus diagnostics, in order.
-/
@[simp]
public theorem filterMap_reElaboratingDiagnostic?_diagnosticChanges
    {inc cold : Array TextDiagnostic} :
    (diagnosticChanges inc cold).toList.filterMap Change.reElaboratingDiagnostic? =
      (cold.foldl Array.erase inc).toList :=
  changesInv_diagnosticChanges.reElaborating

/--
The cold server's diagnostics in the changes given by {name}`diagnosticChanges` are a permutation of
its surplus diagnostics.
-/
public theorem perm_filterMap_coldDiagnostic?_diagnosticChanges
    {inc cold : Array TextDiagnostic} :
    ((diagnosticChanges inc cold).toList.filterMap Change.coldDiagnostic?).Perm
      (inc.foldl Array.erase cold).toList := by
  simpa using changesInv_diagnosticChanges.perm_cold

/--
Each change given by {name}`diagnosticChanges` that pairs a diagnostic of each server pairs two
diagnostics with the same range.
-/
public theorem pos_eq_of_diagnostic_mem_diagnosticChanges {inc cold : Array TextDiagnostic}
    {d c : TextDiagnostic} {spans : TextSpans}
    (h : Change.diagnostic d c spans ∈ diagnosticChanges inc cold) :
    d.pos = c.pos ∧ d.endPos = c.endPos :=
  changesInv_diagnosticChanges.pairs d c spans h

attribute [local grind] Change.reElaboratingDiagnostic?

open Std.WP in
/--
The changes given by {name}`diagnosticChanges` are changes with a diagnostic of the re-elaborating
server, followed by changes with only a diagnostic of the cold server.
-/
public theorem exists_eq_append_map_onlyDiagnostic_cold {inc cold : Array TextDiagnostic} :
    ∃ (pre : Array Change) (post : Array TextDiagnostic),
      diagnosticChanges inc cold = pre ++ post.map (.onlyDiagnostic .cold) ∧
      ∀ x ∈ pre, x.reElaboratingDiagnostic?.isSome := by
  generalize h : diagnosticChanges inc cold = r
  apply Id.of_run_eq_wp h (fun r =>
    ∃ (pre : Array Change) (post : Array TextDiagnostic),
      r = pre ++ post.map (Change.onlyDiagnostic .cold) ∧
      ∀ x ∈ pre, x.reElaboratingDiagnostic?.isSome)
  vcgen [diagnosticChanges] invariants
  · fun _ _ (_, changes) => ∀ x ∈ changes, x.reElaboratingDiagnostic?.isSome
  with finish

/--
The diagnostics of the two servers give no changes exactly when they are the same diagnostics,
possibly in another order.
-/
@[simp]
public theorem diagnosticChanges_eq_empty_iff_perm {inc cold : Array TextDiagnostic} :
    diagnosticChanges inc cold = #[] ↔ inc.Perm cold := by
  rw [diagnosticChanges_eq_empty_iff, foldl_erase_eq_empty_iff, foldl_erase_eq_empty_iff,
    Array.perm_iff_toList_perm, List.perm_iff_count]
  simp only [Array.count_toList]
  exact ⟨fun h a => Nat.le_antisymm (h.1 a) (h.2 a), fun h => ⟨fun a => by grind, fun a => by grind⟩⟩
