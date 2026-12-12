/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Basic
import all VersoGen.Edit.Basic
public import VersoGen.Doc.Basic.Lemmas
import all VersoGen.Doc.Basic.Lemmas
public import Std.WP
import VersoGen.Option

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre

open Std.WP in
public theorem Edit.apply_spec {e : Edit ι} {z : Zipper ι} {Q : Zipper ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ z', e.apply z = some z' → Q z') ∧ (e.apply z = none → E ())⦄ e.apply z ⦃Q; E⦄ :=
  Option.triple_self

attribute [local spec] Edit.apply_spec in
open Std.WP in
public theorem apply_eq_some_of_applyEdit_eq_some {p : GenreProfile} {e : Edit ι}
    {z z' : Zipper ι} (h : applyEdit p e z = some z') : e.apply z = some z' :=
  Option.of_eq_some_of_triple h (by vcgen [applyEdit] with finish)

theorem SiblingEdit.shift_zero {se : SiblingEdit ι} : se.shift 0 = se := by
  cases se <;> simp [SiblingEdit.shift]

/-! # The Node IDs of Edits -/

/-- The node IDs of a container, in the order of replacement by {name}`Edit.mapIdsM`. -/
@[expose] public def Container.ids : Container ι → List ι
  | .part id _ | .blockquote id | .directive id .. => [id]
  | .ul id itemId | .ol id itemId => [id, itemId]

/-- The node IDs of a sibling edit, in the order of replacement by {name}`Edit.mapIdsM`. -/
@[expose] public def SiblingEdit.ids : SiblingEdit ι → List ι
  | .insert _ n => n.ids
  | .wrap _ _ k => k.ids
  | .delete _ | .deparent _ | .reparent _ => []

/-- The node IDs of an edit of inlines, in the order of replacement by {name}`Edit.mapIdsM`. -/
@[expose] public def InlineEdit.ids : InlineEdit ι → List ι
  | .insertInline _ inl | .wrapInlines _ _ inl => inl.ids
  | .editText .. | .removeInline _ | .unwrapInline _ => []

/-- The node IDs of an edit of a part, in the order of replacement by {name}`Edit.mapIdsM`. -/
@[expose] public def PartEdit.ids : PartEdit ι → List ι
  | .addSubParts ids => ids.toList
  | .setTitle _ | .addMetadata .. | .removeMetadata _ | .changeMetadata .. => []

/-- The node IDs of an edit, in the order of replacement by {name}`Edit.mapIdsM`. -/
@[expose] public def Edit.ids : Edit ι → List ι
  | .part e => e.ids
  | .inlines e => e.ids
  | .code e => e.lines.toList.flatMap Line.ids
  | .footnoteDef e => e.content.toList.flatMap Inline.ids
  | .reference e => e.use.ids ++ e.definition.ids
  | .sibling e | .contents e => e.ids
  | .directive _ | .command _ | .linkDef _ => []

public theorem Edit.ids_mapIdsM [Monad m] [LawfulMonad m] {f : α → m β} {e : Edit α} :
    Edit.ids <$> e.mapIdsM f = e.ids.mapM f := by
  rcases e with pe | ie | _ | _ | le | _ | fe | re | se | se
  · cases pe <;> simp [Edit.mapIdsM, Edit.ids, PartEdit.ids, Functor.map_map]
  · cases ie <;> simp [Edit.mapIdsM, Edit.ids, InlineEdit.ids, ← Inline.ids_mapIdsM,
      Functor.map_map]
  case code =>
    simp only [Edit.mapIdsM, Edit.ids, bind_pure_comp, Functor.map_map,
      ← flatMap_mapM_of_forall_mem (fun l _ => Line.ids_mapIdsM (l := l) (f := f))]
  case footnoteDef =>
    simp only [Edit.mapIdsM, Edit.ids, bind_pure_comp, Functor.map_map,
      ← flatMap_mapM_of_forall_mem (fun x _ => Inline.ids_mapIdsM (x := x) (f := f))]
  case reference =>
    simp [Edit.mapIdsM, Edit.ids, List.mapM_append, ← Inline.ids_mapIdsM, ← Block.ids_mapIdsM,
      Functor.map_map]
  case sibling se | contents se =>
    cases se
    case wrap k => cases k <;> simp [Edit.mapIdsM, Edit.mapIdsM.sibling, Edit.ids,
      SiblingEdit.ids, Container.ids]
    all_goals simp [Edit.mapIdsM, Edit.mapIdsM.sibling, Edit.ids, SiblingEdit.ids,
      ← Node.ids_mapIdsM, Functor.map_map]
  all_goals simp [Edit.mapIdsM, Edit.ids]

@[simp]
public theorem Edit.ids_assignIds {e : Unidentified.Edit} {n : NodeId} :
    (e.assignIds.run' n).ids = List.range' n e.ids.length := by
  have h := congrArg (fun x => Id.run (x.run n)) (Edit.ids_mapIdsM (f := fun _ => nextId) (e := e))
  simp only [StateT.run_map, Id.run_map, mapM_nextId_run] at h
  exact congrArg Prod.fst h

@[simp]
public theorem Edit.assignIds_run_snd {e : Unidentified.Edit} {n : NodeId} :
    (e.assignIds.run n).2 = n + e.ids.length := by
  have h := congrArg (fun x => Id.run (x.run n)) (Edit.ids_mapIdsM (f := fun _ => nextId) (e := e))
  simp only [StateT.run_map, Id.run_map, mapM_nextId_run] at h
  exact congrArg Prod.snd h
