/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
public import VersoGen.Doc.Basic.Lemmas
import all VersoGen.Doc.Basic.Lemmas
public import VersoGen.Doc.Zipper.Lemmas
public import VersoGen.Edit.Basic.Lemmas
import Std.Data.HashSet.Lemmas
import VersoGen.Functor
import VersoGen.Except

set_option doc.verso true

namespace VersoGen.Fuzz

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit

/-! # Duplicate Node IDs -/

theorem check_run {x : NodeId} {s : Std.HashSet NodeId} :
    (duplicateId?.check x).run s = if x ∈ s then .error x else pure ((), s.insert x) := by
  by_cases hx : x ∈ s <;>
    simp only [duplicateId?.check, Std.HashSet.contains_iff_mem, StateT.run_bind, StateT.run_get,
      pure_bind, hx, ↓reduceIte, StateT.run_modify, bind_pure_comp] <;> rfl

theorem mapM_check_run_eq_ok_iff {xs : List NodeId} {s : Std.HashSet NodeId} :
    (∃ r, (xs.mapM duplicateId?.check).run s = .ok r) ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ s := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨([], s), rfl⟩⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, StateT.run_bind, check_run]
    by_cases hx : x ∈ s
    · simp only [hx, ite_true]
      exact ⟨nofun, fun h => absurd hx (h.2 x (by simp))⟩
    · simp only [hx, ite_false, pure_bind, StateT.run_pure, bind_pure_comp]
      rw [Except.exists_map_eq_ok_iff, ih]
      grind [List.nodup_cons]

/-- The node IDs of an edit script, in the order checked by {name}`duplicateId?`. -/
def scriptIds (s : EditScript NodeId) : List NodeId :=
  s.base.ids ++ s.edits.toList.flatMap fun e => e.edit.ids

theorem duplicateId?_ids_eq {s : EditScript NodeId} :
    (do
        discard <| s.base.mapIdsM duplicateId?.check
        discard <| s.edits.mapM fun (e : ScriptEdit NodeId) => e.edit.mapIdsM duplicateId?.check) =
      discard ((scriptIds s).mapM duplicateId?.check) := by
  have hedits := flatMap_mapM_of_forall_mem (xs := s.edits)
    (g := fun (e : ScriptEdit NodeId) => e.edit.mapIdsM duplicateId?.check) (h := Edit.ids)
    (k := fun e => e.edit.ids) (f := duplicateId?.check) (fun e _ => Edit.ids_mapIdsM)
  rw [← discard_map (s.base.mapIdsM _) Part.ids,
    ← discard_map (s.edits.mapM _) (fun ys => ys.toList.flatMap Edit.ids), Part.ids_mapIdsM,
    hedits, scriptIds, List.mapM_append]
  simp only [discard, map_const, Function.comp_apply, map_bind, bind_map_left]
  rfl

theorem duplicateId?_eq_none_iff {s : EditScript NodeId} :
    duplicateId? s = none ↔ (scriptIds s).Nodup := by
  have hiff : (scriptIds s).Nodup ↔
      ∃ r, ((scriptIds s).mapM duplicateId?.check).run {} = .ok r := by
    rw [mapM_check_run_eq_ok_iff]
    simp
  rw [hiff]
  simp only [duplicateId?]
  rw [duplicateId?_ids_eq]
  simp only [StateT.run'_eq, discard, map_const, Function.comp_apply, StateT.run_map]
  cases ((scriptIds s).mapM duplicateId?.check).run {} <;> simp [Functor.map, Except.map]

/-! # The Node IDs Indexed by Edits -/

theorem nodup_contentIds {n : Node NodeId} (h : n.ids.Nodup) : (contentIds n).toList.Nodup := by
  fun_cases contentIds n <;>
    simp only [Node.ids, Block.ids, DescItem.ids, Line.flatMap_ids, List.nodup_cons,
      List.nodup_append, Array.toList_map, List.nodup_nil] at h ⊢
  all_goals grind [Inline.nodup_map_id_of_nodup_flatMap_ids]

theorem nodup_indexedIds {z : Zipper NodeId} {e : Edit NodeId} (h : z.root.ids.Nodup) :
    (indexedIds z e).toList.Nodup := by
  cases e <;> simp only [indexedIds, Array.toList_map, List.nodup_nil, Array.toList_empty]
  case sibling =>
    cases hu : z.up? with
    | none => simp
    | some u =>
      rw [← Zipper.root_eq_of_up?_eq_some hu] at h
      simpa using Node.nodup_map_id_children (Zipper.nodup_focus_ids h)
  case contents => exact Node.nodup_map_id_children (Zipper.nodup_focus_ids h)
  all_goals exact nodup_contentIds (Zipper.nodup_focus_ids h)
