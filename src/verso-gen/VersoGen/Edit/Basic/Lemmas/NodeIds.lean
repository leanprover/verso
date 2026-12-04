/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Basic.Lemmas.Basic
public import VersoGen.Doc.Zipper.Lemmas
import all VersoGen.Edit.Basic
import all VersoGen.Doc.Zipper
import all VersoGen.Doc.Zipper.Lemmas
import all VersoGen.Doc.Basic.Lemmas
import VersoGen.Array
import VersoGen.List
import VersoGen.Option

set_option doc.verso true

/-!
No node ID occurs more often in the result of an edit than in the edited surface document and the
edit together. A surface document without duplicate node IDs therefore has none after an edit,
when the node IDs of the document and of the edit have no duplicates together.
-/

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre

/-! # Rebuilding Nodes From Their Children -/

theorem Node.exists_ids_withChildren?_block {b : Block ι} {n' : Node ι} {cs : Array (Node ι)}
    (h : (Node.block b).withChildren? cs = some n') :
    ∃ pre, (Node.block b).ids = pre ++ (Node.block b).children.toList.flatMap Node.ids ∧
      n'.ids = pre ++ n'.children.toList.flatMap Node.ids := by
  refine ⟨[b.id], ?_⟩
  cases b <;> simp only [Node.withChildren?, Option.map_eq_map, Option.map_eq_some_iff,
    reduceCtorEq] at h
  all_goals
    obtain ⟨xs, hxs, rfl⟩ := h
    constructor <;> simp [Node.ids, Block.ids_ul, Block.ids_ol, Block.ids_dl, Block.ids_blockquote,
      Block.ids_directive, Block.id, Node.children, List.flatMap_map]

theorem Node.exists_ids_withChildren? {n n' : Node ι} {cs : Array (Node ι)}
    (h : n.withChildren? cs = some n') :
    ∃ pre, n.ids = pre ++ n.children.toList.flatMap Node.ids ∧
      n'.ids = pre ++ cs.toList.flatMap Node.ids := by
  rw [← Node.children_withChildren? h]
  rcases n with p | b | i | i
  · simp only [Node.withChildren?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨ps, hps, bs, hbs, rfl⟩ := h
    refine ⟨[p.id], ?_, ?_⟩ <;> rw [Node.ids, Part.ids_eq] <;>
      simp [Node.children, List.flatMap_map, Node.ids]
  · exact Node.exists_ids_withChildren?_block h
  · simp only [Node.withChildren?, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨xs, hxs, rfl⟩ := h
    exact ⟨[i.id], by simp [Node.ids, Item.ids, Node.children, List.flatMap_map],
      by simp [Node.ids, Item.ids, Node.children, List.flatMap_map]⟩
  · simp only [Node.withChildren?, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨xs, hxs, rfl⟩ := h
    exact ⟨i.id :: i.term.toList.flatMap Inline.ids,
      by simp [Node.ids, DescItem.ids, Node.children, List.flatMap_map],
      by simp [Node.ids, DescItem.ids, Node.children, List.flatMap_map]⟩

/-! # The Node IDs of Changed Children -/

theorem Container.ids_wrap {k : Container ι} {ns : Array (Node ι)} {w : Node ι}
    (h : k.wrap ns = some w) : w.ids = k.ids ++ ns.toList.flatMap Node.ids := by
  cases k <;> simp only [Container.wrap, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq] at h <;>
    obtain ⟨xs, hxs, rfl⟩ := h
  · rw [partsOf?_eq_some hxs, Node.ids, Part.ids_eq]
    simp [Container.ids, List.flatMap_map, Node.ids]
  all_goals
    rw [blocksOf?_eq_some hxs]
    simp [Node.ids, Container.ids, Block.ids_blockquote, Block.ids_directive, Block.ids_ul,
      Block.ids_ol, Item.ids, List.flatMap_map]

theorem ids_appendBlock {b d b' : Block ι} (h : appendBlock b d = some b') :
    b'.ids = b.ids ++ d.ids := by
  cases b <;> simp only [appendBlock, reduceCtorEq, Option.some.injEq, Option.map_eq_some_iff] at h
  case ul | ol | dl =>
    obtain ⟨last, hlast, rfl⟩ := h
    obtain ⟨items, rfl⟩ := Array.back?_eq_some_iff.1 hlast
    simp [Block.ids_ul, Block.ids_ol, Block.ids_dl, Item.ids, DescItem.ids]
  all_goals subst h; simp [Block.ids_blockquote, Block.ids_directive]

theorem flatMap_eraseIdx_sublist {l : List α} {f : α → List β} {i : Nat} :
    List.Sublist ((l.eraseIdx i).flatMap f) (l.flatMap f) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih.append_left (f a)

theorem SiblingEdit.ids_shift {e : SiblingEdit ι} {i : Nat} : (e.shift i).ids = e.ids := by
  cases e <;> rfl

/-! # Moving the Zipper After Sibling Edits -/

@[local grind =]
theorem root_getD_map_lastDescendant {z : Zipper ι} {j : Nat} :
    (((z.child? j).map Zipper.lastDescendant).getD z).root = z.root := by
  cases h : z.child? j <;> grind

attribute [local grind →] Zipper.root_eq_of_lastChild?_eq_some

theorem SiblingEdit.root_reposition {e : SiblingEdit ι} {z : Zipper ι}
    {h : ∃ parent, e.apply parent = some z.focus} : (e.reposition z h).root = z.root := by
  cases e <;> dsimp only [SiblingEdit.reposition] <;> (try split) <;> (try split) <;>
    grind [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some_get]

/-! # Counting the Node IDs of Changed Arrays -/

section

variable [BEq β]

theorem count_flatMap_replaceRange_le {f : α → List β} {cs xs : Array α} {s t : Nat}
    {extra : List β} {x : β} (hst : s ≤ t)
    (h : (xs.toList.flatMap f).count x ≤ ((cs.extract s t).toList.flatMap f ++ extra).count x) :
    ((replaceRange cs s t xs).toList.flatMap f).count x ≤
      (cs.toList.flatMap f ++ extra).count x := by
  conv => rhs; rw [← extract_append_extract_append_extract (cs := cs) hst]
  grind [replaceRange]

theorem count_flatMap_replaceRange {f : α → List β} {cs xs : Array α} {s t : Nat} {x : β}
    (hst : s ≤ t) :
    ((replaceRange cs s t xs).toList.flatMap f).count x =
      (cs.toList.flatMap f).count x + (xs.toList.flatMap f).count x -
        ((cs.extract s t).toList.flatMap f).count x := by
  have h := congrArg (fun a : Array α => (a.toList.flatMap f).count x)
    (extract_append_extract_append_extract (cs := cs) hst)
  simp only [Array.toList_append, List.flatMap_append, List.count_append] at h
  simp only [replaceRange, Array.toList_append, List.flatMap_append, List.count_append]
  grind

theorem count_flatMap_set {f : α → List β} {cs : Array α} {i : Nat} {h : i < cs.size} {a : α}
    {x : β} :
    ((cs.set i a h).toList.flatMap f).count x =
      (cs.toList.flatMap f).count x + (f a).count x - (f cs[i]).count x := by
  have hc : cs.toList = cs.toList.take i ++ cs[i] :: cs.toList.drop (i + 1) := by
    rw [← Array.getElem_toList, List.getElem_cons_drop, List.take_append_drop]
  conv => rhs; rw [hc]
  simp only [Array.toList_set, List.set_eq_take_append_cons_drop, Array.length_toList, h,
    ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.count_append]
  grind

theorem count_flatMap_eraseIdx_le {cs : Array α} {f : α → List β} {i : Nat} {h : i < cs.size}
    {x : β} : ((cs.eraseIdx i h).toList.flatMap f).count x ≤ (cs.toList.flatMap f).count x := by
  simpa using List.Sublist.count_le x (flatMap_eraseIdx_sublist (l := cs.toList) (f := f) (i := i))

end

theorem flatMap_ids_map_block {bs : Array (Block ι)} :
    (bs.map .block).toList.flatMap Node.ids = bs.toList.flatMap Block.ids := by
  simp [Node.ids, List.flatMap_map]

theorem flatMap_ids_map_part {ps : Array (Part ι)} :
    (ps.map .part).toList.flatMap Node.ids = ps.toList.flatMap Part.ids := by
  simp [Node.ids, List.flatMap_map]

theorem flatMap_ids_map_empty_part {ids : Array ι} :
    (ids.map fun id => ({ id, title := "" } : Part ι)).toList.flatMap Part.ids = ids.toList := by
  simp [Part.ids_mk, List.flatMap_map]

section
open Std.WP

@[spec]
theorem blockContent_spec {b : Block ι} {Q : Array (Block ι) → Prop} {E : Unit → Prop} :
    ⦃(∀ bs, blockContent b = some bs → Q bs) ∧ (blockContent b = none → E ())⦄
      blockContent b ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem appendBlock_spec {b d : Block ι} {Q : Block ι → Prop} {E : Unit → Prop} :
    ⦃(∀ b', appendBlock b d = some b' → Q b') ∧ (appendBlock b d = none → E ())⦄
      appendBlock b d ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem Zipper.goto_spec {doc : Part ι} {path : List Nat} {Q : Zipper ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ z, Zipper.goto doc path = some z → Q z) ∧ (Zipper.goto doc path = none → E ())⦄
      Zipper.goto doc path ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem Zipper.replaceFocus?_spec {z : Zipper ι} {n : Node ι} {Q : Zipper ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ z', z.replaceFocus? n = some z' → Q z') ∧ (z.replaceFocus? n = none → E ())⦄
      z.replaceFocus? n ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem Zipper.up?_spec {z : Zipper ι} {Q : Zipper ι → Prop} {E : Unit → Prop} :
    ⦃(∀ u, z.up? = some u → Q u) ∧ (z.up? = none → E ())⦄ z.up? ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem partBlockPath?_spec {doc : Part ι} {path : List Nat} {Q : List Nat → Prop}
    {E : Unit → Prop} :
    ⦃(∀ p, partBlockPath? doc path = some p → Q p) ∧ (partBlockPath? doc path = none → E ())⦄
      partBlockPath? doc path ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem getLast?_spec {l : List α} {Q : α → Prop} {E : Unit → Prop} :
    ⦃(∀ a, l.getLast? = some a → Q a) ∧ (l.getLast? = none → E ())⦄ l.getLast? ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem attach_spec {o : Option α} {Q : {a // o = some a} → Prop} {E : Unit → Prop} :
    ⦃(∀ a h, Q ⟨a, h⟩) ∧ (o = none → E ())⦄ o.attach ⦃Q; E⦄ :=
  ⟨by cases o <;> simp_all [Option.wp_apply_eq]⟩

/-!
The specifications below are registered locally, after the proofs that unfold their functions.
-/

theorem SiblingEdit.apply_spec {parent : Node ι} {e : SiblingEdit ι} {Q : Node ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ n, e.apply parent = some n → Q n) ∧ (e.apply parent = none → E ())⦄ e.apply parent
      ⦃Q; E⦄ :=
  Option.triple_self

theorem InlineEdit.apply_spec {c : Array (Inline ι)} {e : InlineEdit ι}
    {Q : Array (Inline ι) → Prop} {E : Unit → Prop} :
    ⦃(∀ c', e.apply c = some c' → Q c') ∧ (e.apply c = none → E ())⦄ e.apply c ⦃Q; E⦄ :=
  Option.triple_self

theorem PartEdit.apply_spec {p : Part ι} {e : PartEdit ι} {Q : Part ι → Prop} {E : Unit → Prop} :
    ⦃(∀ p', e.apply p = some p' → Q p') ∧ (e.apply p = none → E ())⦄ e.apply p ⦃Q; E⦄ :=
  Option.triple_self

theorem Edit.applyToNode_spec {e : Edit ι} {n : Node ι} {Q : Node ι → Prop} {E : Unit → Prop} :
    ⦃(∀ n', e.applyToNode n = some n' → Q n') ∧ (e.applyToNode n = none → E ())⦄
      e.applyToNode n ⦃Q; E⦄ :=
  Option.triple_self

theorem insertAt?_spec {doc : Part ι} {path : List Nat} {i : Nat} {n : Node ι}
    {Q : Part ι → Prop} {E : Unit → Prop} :
    ⦃(∀ d, insertAt? doc path i n = some d → Q d) ∧ (insertAt? doc path i n = none → E ())⦄
      insertAt? doc path i n ⦃Q; E⦄ :=
  Option.triple_self

theorem ReferenceEdit.apply_spec {e : ReferenceEdit ι} {z : Zipper ι} {Q : Zipper ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ z', e.apply z = some z' → Q z') ∧ (e.apply z = none → E ())⦄ e.apply z ⦃Q; E⦄ :=
  Option.triple_self

end

variable [BEq ι]

theorem count_flatMap_blocks_le {items : List (Item ι)} {x : ι} :
    ((items.flatMap fun i => i.blocks.toList).flatMap Block.ids).count x ≤
      (items.flatMap Item.ids).count x := by
  rw [List.flatMap_assoc]
  exact count_flatMap_le_count_flatMap fun _ _ => List.count_le_count_cons

theorem count_flatMap_descItem_blocks_le {items : List (DescItem ι)} {x : ι} :
    ((items.flatMap fun i => i.blocks.toList).flatMap Block.ids).count x ≤
      (items.flatMap DescItem.ids).count x := by
  rw [List.flatMap_assoc]
  exact count_flatMap_le_count_flatMap fun _ _ =>
    Nat.le_trans ((List.sublist_append_right _ _).count_le _) List.count_le_count_cons

theorem count_ids_blockContent_le {b : Block ι} {bs : Array (Block ι)} {x : ι}
    (h : blockContent b = some bs) : (bs.toList.flatMap Block.ids).count x ≤ b.ids.count x := by
  cases b <;> simp only [blockContent, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    grind [Block.ids_ul, Block.ids_ol, Block.ids_dl, Block.ids_blockquote, Block.ids_directive,
      count_flatMap_blocks_le, count_flatMap_descItem_blocks_le]

/-! # Bounds for Edits -/

section

set_option experimental.vcgen true

open Std.WP

attribute [local grind =] count_flatMap_replaceRange count_flatMap_set flatMap_ids_map_block
  flatMap_ids_map_part flatMap_ids_map_empty_part Node.ids Array.toList_push Array.toList_append
  List.flatMap_append List.flatMap_cons List.flatMap_nil List.count_cons SiblingEdit.ids
attribute [local grind →] Node.exists_ids_withChildren? Container.ids_wrap ids_appendBlock
  extract_add_one_eq_singleton extract_add_two_eq_pair
local grind_pattern count_flatMap_eraseIdx_le => ((cs.eraseIdx i h).toList.flatMap f).count x
local grind_pattern Part.ids_eq => Node.part p
local grind_pattern count_ids_blockContent_le =>
  blockContent b, (bs.toList.flatMap Block.ids).count x

/-! ## Sibling Edits -/

theorem SiblingEdit.count_ids_apply {parent n : Node ι} {e : SiblingEdit ι}
    (h : e.apply parent = some n) (x : ι) : n.ids.count x ≤ (parent.ids ++ e.ids).count x :=
  Option.of_eq_some_of_triple h (by cases e <;> vcgen [SiblingEdit.apply] with finish)

/-! ## Edits of Inlines -/

attribute [local grind =] InlineEdit.ids Inline.ids_emph Inline.ids_bold Inline.ids_link
  Inline.ids_role Inline.ids_text

theorem InlineEdit.count_ids_apply {c c' : Array (Inline ι)} {e : InlineEdit ι}
    (h : e.apply c = some c') (x : ι) :
    (c'.toList.flatMap Inline.ids).count x ≤ (c.toList.flatMap Inline.ids ++ e.ids).count x :=
  Option.of_eq_some_of_triple h (by cases e <;> vcgen [InlineEdit.apply] with finish)

/-! ## Edits of Parts and of Nodes' Own Contents -/

attribute [local grind =] PartEdit.ids Edit.ids Part.ids_mk Block.ids_para Block.ids_footnoteDef
  Block.ids_directive Block.ids_command Block.ids_code Block.ids_linkDef DescItem.ids

local grind_pattern Part.ids_eq => Part.ids p

theorem PartEdit.count_ids_apply {p p' : Part ι} {e : PartEdit ι} (h : e.apply p = some p')
    (x : ι) : p'.ids.count x ≤ (p.ids ++ e.ids).count x :=
  Option.of_eq_some_of_triple h (by cases e <;> vcgen [PartEdit.apply] with finish)

attribute [local spec] PartEdit.apply_spec InlineEdit.apply_spec

local grind_pattern PartEdit.count_ids_apply => e.apply p, p'.ids.count x
local grind_pattern InlineEdit.count_ids_apply => e.apply c, (c'.toList.flatMap Inline.ids).count x

theorem Edit.count_ids_applyToNode {n n' : Node ι} {e : Edit ι} (h : e.applyToNode n = some n')
    (x : ι) : n'.ids.count x ≤ (n.ids ++ e.ids).count x :=
  Option.of_eq_some_of_triple h (by vcgen [Edit.applyToNode] with finish)

/-! ## Edits of the Document -/

attribute [local spec] SiblingEdit.apply_spec
attribute [local grind →] Zipper.exists_ids_root_of_replaceFocus?
local grind_pattern SiblingEdit.count_ids_apply => e.apply parent, n.ids.count x

theorem count_ids_insertAt? {doc doc' : Part ι} {path : List Nat} {i : Nat} {n : Node ι}
    (h : insertAt? doc path i n = some doc') (x : ι) :
    doc'.ids.count x ≤ (doc.ids ++ n.ids).count x :=
  Option.of_eq_some_of_triple h (by vcgen [insertAt?] with finish)

attribute [local spec] insertAt?_spec
local grind_pattern count_ids_insertAt? => insertAt? doc path i n, doc'.ids.count x

theorem ReferenceEdit.count_ids_apply {e : ReferenceEdit ι} {z z' : Zipper ι}
    (h : e.apply z = some z') (x : ι) :
    z'.root.ids.count x ≤ (z.root.ids ++ (e.use.ids ++ e.definition.ids)).count x :=
  Option.of_eq_some_of_triple h (by vcgen [ReferenceEdit.apply] with finish)

attribute [local spec] ReferenceEdit.apply_spec Edit.applyToNode_spec
attribute [local grind =] SiblingEdit.root_reposition SiblingEdit.ids_shift
local grind_pattern ReferenceEdit.count_ids_apply => e.apply z, z'.root.ids.count x
local grind_pattern Edit.count_ids_applyToNode => e.applyToNode n, n'.ids.count x

/--
No node ID occurs more often in the surface document after an edit than in the surface document
before it and the edit together.
-/
public theorem Edit.count_ids_apply {e : Edit ι} {z z' : Zipper ι} (h : e.apply z = some z')
    (x : ι) : z'.root.ids.count x ≤ (z.root.ids ++ e.ids).count x :=
  Option.of_eq_some_of_triple h (by vcgen [Edit.apply] with finish)

public theorem count_ids_applyEdit {p : GenreProfile} {e : Edit ι} {z z' : Zipper ι}
    (h : applyEdit p e z = some z') (x : ι) :
    z'.root.ids.count x ≤ (z.root.ids ++ e.ids).count x :=
  Edit.count_ids_apply (apply_eq_some_of_applyEdit_eq_some h) x

/--
An edit gives a surface document without duplicate node IDs when the surface document before it and
the edit have no duplicate node IDs together.
-/
public theorem Edit.nodup_ids_apply [LawfulBEq ι] {e : Edit ι} {z z' : Zipper ι}
    (h : e.apply z = some z') (hnd : (z.root.ids ++ e.ids).Nodup) : z'.root.ids.Nodup :=
  List.nodup_iff_count.2 fun x =>
    Nat.le_trans (Edit.count_ids_apply h x) (List.nodup_iff_count.1 hnd x)

public theorem nodup_ids_applyEdit [LawfulBEq ι] {p : GenreProfile} {e : Edit ι} {z z' : Zipper ι}
    (h : applyEdit p e z = some z') (hnd : (z.root.ids ++ e.ids).Nodup) : z'.root.ids.Nodup :=
  Edit.nodup_ids_apply (apply_eq_some_of_applyEdit_eq_some h) hnd

end

end VersoGen.Edit
