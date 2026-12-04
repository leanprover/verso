/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Doc.Shrink
import all VersoGen.Doc.Shrink
public import VersoGen.Doc.Basic.Lemmas
import all VersoGen.Doc.Basic
import all VersoGen.Doc.Basic.Lemmas
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
No node ID occurs more often in the results of the shrinking functions of surface documents than in
what they shrink.
-/

namespace VersoGen.Doc

open SurfaceDoc Std.WP

/--
The array {name}`ys` is {name}`xs` without one element, or {name}`xs` with one element replaced by
one of the results of {name}`f` for the element.
-/
def IsShrinkStep (f : α → List α) (xs ys : Array α) : Prop :=
  (∃ i, ∃ hi : i < xs.size, ys = xs.eraseIdx i) ∨
    ∃ i, ∃ hi : i < xs.size, ∃ y ∈ f xs[i], ys = xs.set i y

@[local grind ←]
theorem isShrinkStep_eraseIdx {f : α → List α} {xs : Array α} {i : Nat} (hi : i < xs.size) :
    IsShrinkStep f xs (xs.eraseIdx i) :=
  .inl ⟨i, hi, rfl⟩

@[local grind <=]
theorem isShrinkStep_set {f : α → List α} {xs : Array α} {i : Nat} (hi : i < xs.size) {y : α}
    {pref suff : List α} (hy : f xs[i] = pref ++ y :: suff) : IsShrinkStep f xs (xs.set i y) :=
  .inr ⟨i, hi, y, by simp [hy], rfl⟩

open Std.WP in
theorem mem_shrinkArray {f : α → List α} {xs ys : Array α} (h : ys ∈ shrinkArray f xs) :
    IsShrinkStep f xs ys := by
  generalize hr : shrinkArray f xs = r at h
  rw [shrinkArray, shrinkArrayAttach] at hr
  revert ys
  apply Id.of_run_eq_wp hr (fun r => ∀ ys ∈ r, IsShrinkStep f xs ys)
  vcgen invariants
  · fun _ _ out => ∀ ys ∈ out, IsShrinkStep f xs ys
  · fun _ _ out => ∀ ys ∈ out, IsShrinkStep f xs ys
  with finish

public theorem count_flatMap_set_le [BEq β] {l : List α} {g : α → List β} {i : Nat}
    (hi : i < l.length) {y : α} (hy : ∀ a, (g y).count a ≤ (g l[i]).count a) (a : β) :
    ((l.set i y).flatMap g).count a ≤ (l.flatMap g).count a := by
  conv => rhs; rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  grind [List.set_eq_take_append_cons_drop]

theorem count_flatMap_eraseIdx_le [BEq β] {l : List α} {g : α → List β} {i : Nat}
    (hi : i < l.length) (a : β) : ((l.eraseIdx i).flatMap g).count a ≤ (l.flatMap g).count a := by
  conv => rhs; rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  grind [List.eraseIdx_eq_take_drop_succ]

public theorem count_flatMap_le_of_mem_shrinkArray [BEq β] {f : α → List α} {xs ys : Array α}
    {g : α → List β} (hf : ∀ x ∈ xs, ∀ y ∈ f x, ∀ a, (g y).count a ≤ (g x).count a)
    (h : ys ∈ shrinkArray f xs) (a : β) :
    (ys.toList.flatMap g).count a ≤ (xs.toList.flatMap g).count a := by
  rcases mem_shrinkArray h with ⟨i, hi, rfl⟩ | ⟨i, hi, y, hy, rfl⟩
  · simp only [Array.toList_eraseIdx]
    exact count_flatMap_eraseIdx_le (by simpa using hi) a
  · simp only [Array.toList_set]
    exact count_flatMap_set_le (by simpa using hi)
      (by simpa using hf _ (Array.getElem_mem hi) y hy) a

theorem count_le_count_flatMap_of_mem [BEq β] {l : List α} {g : α → List β} {x : α} (hx : x ∈ l)
    (a : β) : (g x).count a ≤ (l.flatMap g).count a := by
  induction l <;> grind

theorem count_le_count_flatMap_toList_of_mem [BEq β] {xs : Array α} {g : α → List β} {x : α}
    (hx : x ∈ xs) (a : β) : (g x).count a ≤ (xs.toList.flatMap g).count a :=
  count_le_count_flatMap_of_mem (Array.mem_toList_iff.2 hx) a

local grind_pattern count_le_count_flatMap_of_mem => x ∈ l, (l.flatMap g).count a
local grind_pattern count_le_count_flatMap_toList_of_mem => x ∈ xs, (xs.toList.flatMap g).count a
local grind_pattern count_flatMap_le_of_mem_shrinkArray =>
  ys ∈ shrinkArray f xs, (ys.toList.flatMap g).count a

attribute [local grind =] Inline.ids_emph Inline.ids_bold Inline.ids_link Inline.ids_role
  Block.innerBlocks Block.ids_para Block.ids_footnoteDef Block.ids_ul Block.ids_ol Block.ids_dl
  Block.ids_blockquote Block.ids_directive Block.ids_code Block.ids_linkDef Item.ids DescItem.ids
  Part.ids_eq Node.ids shrinkBlock shrinkNode

variable [BEq ι]

public theorem count_ids_le_of_mem_shrinkInline {x y : Inline ι} (h : y ∈ shrinkInline x) (a : ι) :
    y.ids.count a ≤ x.ids.count a := by
  fun_induction shrinkInline x generalizing y a <;> grind

theorem count_inlineIds_le_of_mem_shrinkArray {c c' : Array (Inline ι)}
    (h : c' ∈ shrinkArray shrinkInline c) (a : ι) :
    (c'.toList.flatMap Inline.ids).count a ≤ (c.toList.flatMap Inline.ids).count a :=
  count_flatMap_le_of_mem_shrinkArray (fun _ _ _ hy a => count_ids_le_of_mem_shrinkInline hy a) h a

local grind_pattern count_inlineIds_le_of_mem_shrinkArray =>
  c' ∈ shrinkArray shrinkInline c, (c'.toList.flatMap Inline.ids).count a

theorem count_ids_le_of_mem_innerBlocks {b y : Block ι} (h : y ∈ b.innerBlocks) (a : ι) :
    y.ids.count a ≤ b.ids.count a := by
  cases b <;> grind

local grind_pattern count_ids_le_of_mem_innerBlocks => y ∈ b.innerBlocks, y.ids.count a

theorem count_itemIds_le_of_mem_shrinkArray {items items' : Array (Item ι)}
    (ih : ∀ i ∈ items, ∀ x ∈ i.blocks, ∀ y ∈ shrinkBlock x, ∀ a, y.ids.count a ≤ x.ids.count a)
    (h : items' ∈ shrinkArray
      (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · })) items)
    (a : ι) : (items'.toList.flatMap Item.ids).count a ≤ (items.toList.flatMap Item.ids).count a :=
  count_flatMap_le_of_mem_shrinkArray (fun i hi _ _ _ => have := ih i hi; by grind) h a

theorem count_descItemIds_le_of_mem_shrinkArray {items items' : Array (DescItem ι)}
    (ih : ∀ i ∈ items, ∀ x ∈ i.blocks, ∀ y ∈ shrinkBlock x, ∀ a, y.ids.count a ≤ x.ids.count a)
    (h : items' ∈ shrinkArray
      (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · })) items)
    (a : ι) :
    (items'.toList.flatMap DescItem.ids).count a ≤ (items.toList.flatMap DescItem.ids).count a :=
  count_flatMap_le_of_mem_shrinkArray (fun i hi _ _ _ => have := ih i hi; by grind) h a

local grind_pattern count_itemIds_le_of_mem_shrinkArray =>
  items' ∈ shrinkArray (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · }))
    items, (items'.toList.flatMap Item.ids).count a
local grind_pattern count_descItemIds_le_of_mem_shrinkArray =>
  items' ∈ shrinkArray (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · }))
    items, (items'.toList.flatMap DescItem.ids).count a

omit [BEq ι] in
theorem sizeOf_lt_of_mem_item {items : Array (Item ι)} {i : Item ι} (hi : i ∈ items)
    {x : Block ι} (hx : x ∈ i.blocks) : sizeOf x < sizeOf items := by
  have := Array.sizeOf_lt_of_mem hi
  have := Array.sizeOf_lt_of_mem hx
  cases i
  grind

omit [BEq ι] in
theorem sizeOf_lt_of_mem_descItem {items : Array (DescItem ι)} {i : DescItem ι} (hi : i ∈ items)
    {x : Block ι} (hx : x ∈ i.blocks) : sizeOf x < sizeOf items := by
  have := Array.sizeOf_lt_of_mem hi
  have := Array.sizeOf_lt_of_mem hx
  cases i
  grind

public theorem count_ids_le_of_mem_shrinkBlock {b y : Block ι} (h : y ∈ shrinkBlock b) (a : ι) :
    y.ids.count a ≤ b.ids.count a := by
  cases b
  case ul _ items | ol _ items | dl _ items =>
    have : ∀ i ∈ items, ∀ x ∈ i.blocks, ∀ y ∈ shrinkBlock x, ∀ a, y.ids.count a ≤ x.ids.count a :=
      fun _ _ _ _ _ hy a => count_ids_le_of_mem_shrinkBlock hy a
    grind
  case blockquote _ bs | directive _ _ _ bs =>
    have : ∀ x ∈ bs, ∀ y ∈ shrinkBlock x, ∀ a, y.ids.count a ≤ x.ids.count a :=
      fun _ _ _ hy a => count_ids_le_of_mem_shrinkBlock hy a
    grind
  all_goals grind
termination_by b
decreasing_by
  all_goals grind [→ Array.sizeOf_lt_of_mem, → sizeOf_lt_of_mem_item, → sizeOf_lt_of_mem_descItem]

theorem count_blockIds_le_of_mem_shrinkArray {bs bs' : Array (Block ι)}
    (h : bs' ∈ shrinkArray shrinkBlock bs) (a : ι) :
    (bs'.toList.flatMap Block.ids).count a ≤ (bs.toList.flatMap Block.ids).count a :=
  count_flatMap_le_of_mem_shrinkArray (fun _ _ _ hy a => count_ids_le_of_mem_shrinkBlock hy a) h a

local grind_pattern count_ids_le_of_mem_shrinkBlock => y ∈ shrinkBlock b, y.ids.count a
local grind_pattern count_blockIds_le_of_mem_shrinkArray =>
  bs' ∈ shrinkArray shrinkBlock bs, (bs'.toList.flatMap Block.ids).count a

/-- No node ID occurs more often in a shrink candidate of a part than in the part. -/
public theorem count_ids_le_of_mem_shrinkPart {p q : Part ι} (h : q ∈ shrinkPart p) (a : ι) :
    q.ids.count a ≤ p.ids.count a := by
  fun_induction shrinkPart p generalizing q a <;> grind

local grind_pattern count_ids_le_of_mem_shrinkPart => q ∈ shrinkPart p, q.ids.count a

/-- No node ID occurs more often in a shrink candidate of a node than in the node. -/
public theorem count_ids_le_of_mem_shrinkNode {n m : Node ι} (h : m ∈ shrinkNode n) (a : ι) :
    m.ids.count a ≤ n.ids.count a := by
  cases n <;> grind

end VersoGen.Doc
