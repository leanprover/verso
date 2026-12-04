/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
public import VersoGen.Edit.Basic.Lemmas
import all VersoGen.Edit.Basic.Lemmas.NodeIds
import VersoGen.Doc.Zipper.Lemmas
import VersoGen.Doc.Shrink.Lemmas
import VersoGen.Edit.Shrink.Lemmas
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
No node ID occurs more often in a candidate given by a shrink strategy than in the targeted script
shrunk by it.
-/

namespace VersoGen.Fuzz

open Std.WP Lean.Order VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre

/-- The node IDs of a targeted script's base surface document and edits. -/
def TargetedScript.ids (a : TargetedScript) : List NodeId :=
  a.base.ids ++ a.edits.toList.flatMap fun e => e.edit.ids

/-- No node ID occurs more often in {name}`b` than in {name}`a`. -/
def KeepsIds (a b : TargetedScript) : Prop :=
  ∀ x, b.ids.count x ≤ a.ids.count x

theorem keepsIds_of_edits {a b : TargetedScript} (hbase : b.base = a.base)
    (hedits : ∀ x, (b.edits.toList.flatMap fun e => e.edit.ids).count x ≤
      (a.edits.toList.flatMap fun e => e.edit.ids).count x) : KeepsIds a b := by
  grind [KeepsIds, TargetedScript.ids]

theorem keepsIds_of_base {a b : TargetedScript} (hedits : b.edits = a.edits)
    (hbase : ∀ x, b.base.ids.count x ≤ a.base.ids.count x) : KeepsIds a b := by
  grind [KeepsIds, TargetedScript.ids]

/-! # The Strategies -/

@[local grind →]
theorem keepsIds_keepFirstEdits {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ keepFirstEdits a delay f) : KeepsIds a c.script := by
  simp only [keepFirstEdits] at h
  split at h
  · simp only [List.mem_toArray, List.mem_singleton] at h
    subst h
    refine keepsIds_of_edits rfl fun x => ?_
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    have hsplit := congrArg (fun l => (l.flatMap fun e => e.edit.ids).count x)
      (List.take_append_drop f.number a.edits.toList)
    simp only [List.flatMap_append, List.count_append] at hsplit
    grind
  · simp at h

@[local grind →]
theorem keepsIds_waitAfterEachEdit {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ waitAfterEachEdit a delay f) : KeepsIds a c.script := by
  grind [waitAfterEachEdit, KeepsIds]

theorem flatMap_modify {l : List α} {f : α → α} {g : α → List β} (hf : ∀ a, g (f a) = g a)
    {i : Nat} : (l.modify i f).flatMap g = l.flatMap g := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp_all [List.modify_succ_cons, List.modify_zero_cons]

@[local grind ←]
theorem keepsIds_replaceRange {a : TargetedScript} {s t : Nat} (hst : s ≤ t) :
    KeepsIds a { a with edits := replaceRange a.edits s t #[] } :=
  keepsIds_of_edits rfl fun x => by
    simpa using count_flatMap_replaceRange_le (f := fun e : TargetedEdit => e.edit.ids)
      (extra := []) (x := x) (cs := a.edits) (xs := #[]) hst (by simp)

@[local grind →]
theorem keepsIds_removeEdits {a : TargetedScript} {delay : Delay} {f : FailingSequence} :
    ∀ c ∈ removeEdits a delay f, KeepsIds a c.script := by
  generalize hr : removeEdits a delay f = r
  apply Id.of_run_eq_wp hr (fun r => ∀ c ∈ r, KeepsIds a c.script)
  vcgen [removeEdits] invariants
  · WhileInvariant.mk fun _ (out, _) => ⌜∀ c ∈ out, KeepsIds a c.script⌝
  · Variant.ofMeasure fun ((_, size) : Array Candidate × Nat) => size
  · WhileInvariant.mk fun _ (out, _) => ⌜∀ c ∈ out, KeepsIds a c.script⌝
  · Variant.ofMeasure fun ((_, start) : Array Candidate × Nat) => a.edits.size - start
  with finish

@[local grind →]
theorem keepsIds_simplifySending {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ simplifySending a delay f) : KeepsIds a c.script := by
  simp only [simplifySending, Array.mem_append, Array.mem_map] at h
  rcases h with h | ⟨⟨e, i⟩, -, rfl⟩
  · split at h
    · simp only [List.mem_toArray, List.mem_singleton] at h
      subst h
      exact keepsIds_of_edits rfl fun x => by simp [List.flatMap_map]
    · simp at h
  · exact keepsIds_of_edits rfl fun x => by simp [Array.toList_modify, flatMap_modify]

@[local grind →]
theorem keepsIds_shrinkEdits {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ shrinkEdits a delay f) : KeepsIds a c.script := by
  simp only [shrinkEdits, Array.mem_flatMap, Array.mem_map, List.mem_toArray] at h
  obtain ⟨⟨e, i⟩, hmem, edit, hedit, rfl⟩ := h
  let ⟨hi, he⟩ := Array.mem_zipIdx' hmem
  refine keepsIds_of_edits rfl fun x => ?_
  dsimp only
  rw [Array.toList_set!]
  exact count_flatMap_set_le (g := fun e : TargetedEdit => e.edit.ids) (y := { e with edit })
    (by rw [Array.length_toList]; exact hi)
    (fun a => by simpa [he] using count_ids_le_of_mem_shrink hedit a) x

theorem keepsIds_replaceStep {a : TargetedScript} {delay : Delay} {path : List Nat}
    {description : String} {n : Node NodeId} {c : Candidate}
    (hn : ∀ z, Zipper.goto a.base path = some z → ∀ x, n.ids.count x ≤ z.focus.ids.count x)
    (h : replaceStep a delay path description n = some c) : KeepsIds a c.script := by
  simp only [replaceStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, z', hz', rfl⟩ := h
  refine keepsIds_of_base rfl fun x => ?_
  have := Zipper.exists_ids_root_of_replaceFocus? hz'
  have := hn z hz x
  grind

theorem keepsIds_replaceStep_make {a : TargetedScript} {delay : Delay} {path : List Nat}
    {content c' : Array (Inline NodeId)} {make : Array (Inline NodeId) → Node NodeId} {id : NodeId}
    (hmake : ∀ c, (make c).ids = id :: c.toList.flatMap Inline.ids)
    (hfocus : ∀ z, Zipper.goto a.base path = some z → z.focus = make content) {c : Candidate}
    (hle : ∀ x,
      (c'.toList.flatMap Inline.ids).count x ≤ (content.toList.flatMap Inline.ids).count x)
    {d : String} (hc : replaceStep a delay path d (make c') = some c) : KeepsIds a c.script :=
  keepsIds_replaceStep (fun z hz x => by have := hle x; grind) hc

theorem keepsIds_replaceStep_set {a : TargetedScript} {delay : Delay} {path : List Nat}
    {content : Array (Inline NodeId)} {make : Array (Inline NodeId) → Node NodeId} {id : NodeId}
    (hmake : ∀ c, (make c).ids = id :: c.toList.flatMap Inline.ids)
    (hfocus : ∀ z, Zipper.goto a.base path = some z → z.focus = make content) {c : Candidate}
    {j : Nat} (hj : j < content.size) {s : Inline NodeId}
    (hs : ∀ x, s.ids.count x ≤ content[j].ids.count x) {d : String}
    (hc : replaceStep a delay path d (make (content.set! j s)) = some c) : KeepsIds a c.script :=
  keepsIds_replaceStep_make hmake hfocus (fun x => by
    rw [Array.toList_set!]
    exact count_flatMap_set_le (g := Inline.ids) (by rw [Array.length_toList]; exact hj)
      (by simpa using hs) x) hc

theorem keepsIds_simplifyInlines {a : TargetedScript} {delay : Delay} {path : List Nat}
    {what : String} {content : Array (Inline NodeId)} {make : Array (Inline NodeId) → Node NodeId}
    {id : NodeId} (hmake : ∀ c, (make c).ids = id :: c.toList.flatMap Inline.ids)
    (hfocus : ∀ z, Zipper.goto a.base path = some z → z.focus = make content) {c : Candidate}
    (h : c ∈ simplifyInlines a delay path what content make) : KeepsIds a c.script := by
  simp only [simplifyInlines, Array.mem_append, Array.mem_flatMap] at h
  rcases h with h | ⟨⟨inl, j⟩, hmem, h⟩
  · split at h
    · obtain ⟨j, -, hc⟩ := Array.mem_filterMap.1 h
      refine keepsIds_replaceStep_make hmake hfocus (fun x => ?_) hc
      simp only [Array.toList_eraseIdxIfInBounds]
      exact flatMap_eraseIdx_sublist.count_le x
    · simp at h
  · let ⟨hj, hinl⟩ := Array.mem_zipIdx' hmem
    simp only at h
    rcases h with h | h
    · let ⟨s, hs, hc⟩ := Array.mem_filterMap.1 h
      exact keepsIds_replaceStep_set hmake hfocus hj
        (hinl ▸ count_ids_le_of_mem_shrinkInline (List.mem_toArray.1 hs)) hc
    · split at h
      · next _ tid text =>
        split at h
        · simp at h
        · exact keepsIds_replaceStep_set hmake hfocus hj (s := .text tid _)
            (fun x => by simp [← hinl, Inline.ids]) (by simpa using h)
      · simp at h

theorem keepsIds_replaceStep_eraseLine {a : TargetedScript} {delay : Delay} {path : List Nat}
    {id : NodeId} {name args : String} {lines : Array (Line NodeId)}
    (hfocus : ∀ z, Zipper.goto a.base path = some z → z.focus = .block (.code id name args lines))
    {j : Nat} {d : String} {c : Candidate}
    (hc : replaceStep a delay path d (.block (.code id name args (lines.eraseIdxIfInBounds j))) =
      some c) : KeepsIds a c.script := by
  refine keepsIds_replaceStep (fun z hz x => ?_) hc
  have := (flatMap_eraseIdx_sublist (l := lines.toList) (f := Line.ids) (i := j)).count_le x
  grind [Node.ids, Block.ids, Array.toList_eraseIdxIfInBounds]

theorem keepsIds_replaceStep_part {a : TargetedScript} {delay : Delay} {path : List Nat}
    {part q : Part NodeId} (hfocus : ∀ z, Zipper.goto a.base path = some z → z.focus = .part part)
    {d : String} {c : Candidate} (hc : replaceStep a delay path d (.part q) = some c)
    (hq : q.id = part.id) (hb : q.blocks = part.blocks) (hs : q.subParts = part.subParts) :
    KeepsIds a c.script :=
  keepsIds_replaceStep (fun z hz x => by grind [Node.ids, Part.ids]) hc

@[local grind →]
theorem keepsIds_simplifyNodes {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ simplifyNodes a delay f) : KeepsIds a c.script := by
  simp only [simplifyNodes, Array.mem_flatMap] at h
  obtain ⟨path, -, h⟩ := h
  have hfocus {n : Node NodeId} (hn : (Zipper.goto a.base path).map Zipper.focus = some n) :
      ∀ z, Zipper.goto a.base path = some z → z.focus = n := fun z hz => by
    simpa [hz] using hn
  split at h
  · next id content hn =>
    exact keepsIds_simplifyInlines (fun _ => by rw [Node.ids, Block.ids]) (hfocus hn) h
  · next id label content hn =>
    exact keepsIds_simplifyInlines (fun _ => by rw [Node.ids, Block.ids]) (hfocus hn) h
  · next id name args lines hn =>
    split at h
    · obtain ⟨j, -, hc⟩ := Array.mem_filterMap.1 h
      exact keepsIds_replaceStep_eraseLine (hfocus hn) hc
    · simp at h
  · next part hn =>
    rcases Array.mem_append.1 h with h | h
    · obtain ⟨_, -, hc⟩ := Array.mem_filterMap.1 h
      exact keepsIds_replaceStep_part (hfocus hn) hc rfl rfl rfl
    · split at h
      · exact keepsIds_replaceStep_part (q := { part with title := _ }) (hfocus hn)
          (by simpa using h) rfl rfl rfl
      · simp at h
  · simp at h

@[local grind →]
theorem keepsIds_siblingStep {a : TargetedScript} {delay : Delay} {path : List Nat}
    {description : String} {e : SiblingEdit NodeId} {c : Candidate}
    (h : siblingStep a delay path description e = some c) (he : e.ids = []) :
    KeepsIds a c.script := by
  simp only [siblingStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, z', hz', rfl⟩ := h
  refine keepsIds_of_base rfl fun x => ?_
  have := Edit.count_ids_apply hz' x
  grind [Edit.ids]

@[local grind →]
theorem keepsIds_removeSubtrees {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ removeSubtrees a delay f) : KeepsIds a c.script := by
  grind [removeSubtrees, SiblingEdit.ids]

theorem count_ids_removeChildren {base base' : Part NodeId} {path : List Nat} {start count : Nat}
    (h : removeChildren base path start count = some base') (x : NodeId) :
    base'.ids.count x ≤ base.ids.count x := by
  induction count generalizing base with
  | zero =>
    simp only [removeChildren, Option.some.injEq] at h
    exact h ▸ Nat.le_refl _
  | succ count ih =>
    simp only [removeChildren, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, z', hz', h⟩ := h
    have := Edit.count_ids_apply hz' x
    rw [Zipper.root_eq_of_goto_eq_some hz] at this
    grind [Edit.ids, SiblingEdit.ids]

@[local grind →]
theorem keepsIds_removeHalves {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ removeHalves a delay f) : KeepsIds a c.script := by
  simp only [removeHalves, Array.mem_flatMap] at h
  obtain ⟨⟨path, n⟩, -, h⟩ := h
  split at h
  · simp at h
  · obtain ⟨⟨start, count⟩, -, hc⟩ := Array.mem_filterMap.1 h
    obtain ⟨base, hbase, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact keepsIds_of_base rfl (count_ids_removeChildren hbase)

@[local grind →]
theorem keepsIds_hoistContainers {a : TargetedScript} {delay : Delay} {f : FailingSequence}
    {c : Candidate} (h : c ∈ hoistContainers a delay f) : KeepsIds a c.script := by
  grind [hoistContainers, SiblingEdit.ids]

/--
No node ID occurs more often in a candidate given by any of the shrink strategies than in the
targeted script that it shrinks.
-/
theorem keepsIds_of_mem_strategies {s : ShrinkStrategy} (hs : s ∈ strategies) {a : TargetedScript}
    {delay : Delay} {f : FailingSequence} {c : Candidate} (h : c ∈ s a delay f) :
    KeepsIds a c.script := by
  simp only [strategies, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind

end VersoGen.Fuzz
