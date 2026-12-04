/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Doc.Zipper
public import VersoGen.Doc.Basic.Lemmas
import all VersoGen.Doc.Zipper
import all VersoGen.Doc.Basic.Lemmas

set_option doc.verso true

namespace VersoGen.Doc

open SurfaceDoc

/-! # Arrays Split Around an Index -/

private theorem singleton_append_extract_succ {xs : Array α} {i : Nat} (h : i < xs.size) :
    #[xs[i]] ++ xs.extract (i + 1) = xs.extract i := by
  ext <;> grind

local grind_pattern singleton_append_extract_succ => xs.extract (i + 1)

@[local grind =]
private theorem extract_zero_append_extract {xs : Array α} {i : Nat} :
    xs.extract 0 i ++ xs.extract i = xs := by
  simp [Array.extract_append_extract]
  omega

@[local grind →]
private theorem eq_empty_of_getElem?_zero_eq_none {xs : Array α} (h : xs[0]? = none) : xs = #[] := by
  grind

attribute [local grind =] Array.extract_size Array.push_eq_append Array.append_empty
  Array.empty_append Option.bind_eq_some_iff

private theorem flatMap_extract {xs : Array α} {f : α → List β} {i : Nat} (h : i < xs.size) :
    f xs[i] ++ (xs.extract (i + 1)).toList.flatMap f = (xs.extract i).toList.flatMap f := by
  rw [← singleton_append_extract_succ h]
  simp

local grind_pattern flatMap_extract => (xs.extract (i + 1)).toList.flatMap f

namespace Zipper

/-! # The Traversal Keeps the Document -/

@[simp] theorem plugFrames_nil {p : Part ι} : plugFrames p [] = p := rfl

@[simp] theorem plugFrames_cons {p : Part ι} {f : PartFrame ι} {frames : List (PartFrame ι)} :
    plugFrames p (f :: frames) = plugFrames (f.plug p) frames := rfl

@[simp] theorem listBlock_false {id : ι} {items : Array (Item ι)} :
    listBlock false id items = .ul id items :=
  rfl

@[simp] theorem listBlock_true {id : ι} {items : Array (Item ι)} :
    listBlock true id items = .ol id items :=
  rfl

@[simp] theorem root_part {p : Part ι} {frames : List (PartFrame ι)} :
    (Zipper.part ⟨p, frames⟩).root = plugFrames p frames := rfl

@[simp] theorem root_block {b : Block ι} {ctx : BlockCtx ι} :
    (Zipper.block ⟨b, ctx⟩).root = ctx.plug b := rfl

@[simp] theorem root_item {i : Item ι} {ctx : ItemCtx ι (BlockCtx ι)} :
    (Zipper.item ⟨i, ctx⟩).root = ctx.plug i := rfl

@[simp] theorem root_descItem {i : DescItem ι} {ctx : DescItemCtx ι (BlockCtx ι)} :
    (Zipper.descItem ⟨i, ctx⟩).root = ctx.plug i := rfl

attribute [local grind =] plugFrames_nil plugFrames_cons listBlock_false listBlock_true root_part
  root_block root_item root_descItem PartFrame.plug BlockCtx.plug ItemCtx.plug DescItemCtx.plug

@[grind →]
public theorem root_eq_of_up?_eq_some {z u : Zipper ι} (h : z.up? = some u) : u.root = z.root := by
  rcases z with ⟨p, _ | _⟩ | ⟨b, ctx⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  all_goals (try cases ctx) <;> cases h <;> rfl

@[grind →]
public theorem getElem?_children_indexInParent {z u : Zipper ι} (h : z.up? = some u) :
    u.focus.children[z.indexInParent]? = some z.focus := by
  rcases z with ⟨p, _ | _⟩ | ⟨b, ctx⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ <;> (try cases ctx) <;>
    grind [up?, focus, indexInParent, Node.children, listBlock]

@[local grind →]
public theorem up?_eq_some_of_child?_eq_some {z c : Zipper ι} {i : Nat}
    (h : z.child? i = some c) : c.up? = some z ∧ c.indexInParent = i := by
  rcases z with ⟨⟨⟩, _⟩ | ⟨b, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ <;> (try cases b) <;>
    grind [child?, atIndex?, up?, indexInParent]

@[grind →]
public theorem root_eq_of_child?_eq_some {z c : Zipper ι} {i : Nat} (h : z.child? i = some c) :
    c.root = z.root := by
  grind

theorem down?_eq_child?_zero {z : Zipper ι} : z.down? = z.child? 0 := by
  rcases z with ⟨⟨⟩, _⟩ | ⟨b, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ <;> (try cases b) <;>
    grind [down?, child?, atIndex?, firstBlock?]

@[local grind →]
theorem root_eq_of_down?_eq_some {z z' : Zipper ι} (h : z.down? = some z') :
    z'.root = z.root := by
  grind [down?_eq_child?_zero]

theorem root_eq_of_skipPart?_eq_some {p : Part ι} {frames : List (PartFrame ι)} {z : Zipper ι}
    (h : skipPart? p frames = some z) : z.root = plugFrames p frames := by
  fun_induction skipPart? p frames with grind [skipPart?]

/--
Moving from a block, a list item or a description list item to the next sibling of it or of a node
it is in keeps the document.
-/
theorem root_eq_of_skipBlock?_skipDescItem?_skipItem? :
    (∀ b (ctx : BlockCtx ι) z, skipBlock? b ctx = some z → z.root = ctx.plug b) ∧
    (∀ i (ctx : DescItemCtx ι (BlockCtx ι)) z, skipDescItem? i ctx = some z → z.root = ctx.plug i) ∧
    (∀ i (ctx : ItemCtx ι (BlockCtx ι)) z, skipItem? i ctx = some z → z.root = ctx.plug i) := by
  apply skipBlock?.mutual_induct <;> intros <;>
    grind [skipBlock?, skipItem?, skipDescItem?, root_eq_of_skipPart?_eq_some]

@[local grind →]
theorem root_eq_of_skip?_eq_some {z z' : Zipper ι} (h : z.skip? = some z') :
    z'.root = z.root := by
  have := root_eq_of_skipBlock?_skipDescItem?_skipItem? (ι := ι)
  rcases z with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> grind [skip?, root_eq_of_skipPart?_eq_some]

@[grind →]
theorem root_eq_of_next?_eq_some {z z' : Zipper ι} (h : z.next? = some z') :
    z'.root = z.root := by
  grind [next?, Option.or_eq_some_iff]

public theorem nextN_succ {n : Nat} {z : Zipper ι} : nextN (n + 1) z = (nextN n z).bind next? :=
  rfl

/-- Moving forward in document order keeps the root part. -/
@[grind →]
public theorem root_eq_of_nextN_eq_some {n : Nat} {z z' : Zipper ι} (h : nextN n z = some z') :
    z'.root = z.root := by
  fun_induction nextN n z generalizing z' with grind

/-! # Moving Forward -/

public theorem nextN_succ' {n : Nat} {z : Zipper ι} :
    z.nextN (n + 1) = z.next?.bind (·.nextN n) := by
  induction n generalizing z with simp_all [nextN, Option.bind_assoc]

theorem nextN_add {m n : Nat} {z : Zipper ι} : z.nextN (m + n) = (z.nextN m).bind (·.nextN n) := by
  induction n with simp_all [nextN, Option.bind_assoc]

end Zipper

/-! # The Node IDs From the Focus On -/

/-- The node IDs of each frame's later sibling sub-parts, innermost frame first. -/
def framesAfter : List (PartFrame ι) → List ι
  | [] => []
  | f :: frames => f.right.toList.flatMap Part.ids ++ framesAfter frames

mutual
  /-- The node IDs after the block described by the context, in document order. -/
  def BlockCtx.after : BlockCtx ι → List ι
    | .part _ _ _ _ right subParts frames =>
      right.toList.flatMap Block.ids ++ subParts.toList.flatMap Part.ids ++ framesAfter frames
    | .blockquote _ _ right ctx | .directive _ _ _ _ right ctx =>
      right.toList.flatMap Block.ids ++ BlockCtx.after ctx
    | .item _ _ right ctx => right.toList.flatMap Block.ids ++ ItemCtx.after ctx
    | .descItem _ _ _ right ctx => right.toList.flatMap Block.ids ++ DescItemCtx.after ctx

  /-- The node IDs after the list item described by the context, in document order. -/
  def ItemCtx.after : ItemCtx ι (BlockCtx ι) → List ι
    | .mk _ _ _ right ctx => right.toList.flatMap Item.ids ++ BlockCtx.after ctx

  /-- The node IDs after the description list item described by the context, in document order. -/
  def DescItemCtx.after : DescItemCtx ι (BlockCtx ι) → List ι
    | .mk _ _ right ctx => right.toList.flatMap DescItem.ids ++ BlockCtx.after ctx
end

namespace Zipper

/-- The node IDs after the focus and the nodes in it, in document order. -/
def after : Zipper ι → List ι
  | .part ⟨_, frames⟩ => framesAfter frames
  | .block ⟨_, ctx⟩ => ctx.after
  | .item ⟨_, ctx⟩ => ctx.after
  | .descItem ⟨_, ctx⟩ => ctx.after

/-- The node IDs of the focus, of the nodes in it and of the nodes after it, in document order. -/
public def rest (z : Zipper ι) : List ι := z.focus.ids ++ z.after

/-! # The Node IDs From the Focus On End the Root Part's -/

theorem ids_append_framesAfter_suffix {p : Part ι} {frames : List (PartFrame ι)} :
    p.ids ++ framesAfter frames <:+ (plugFrames p frames).ids := by
  induction frames generalizing p with
  | nil => simp [framesAfter]
  | cons f frames ih =>
    refine List.IsSuffix.trans ?_ ih
    exact ⟨f.id :: (f.blocks.toList.flatMap Block.ids ++ f.left.toList.flatMap Part.ids),
      by simp [Part.ids, PartFrame.plug, framesAfter]⟩

end Zipper

open Zipper in
mutual
  theorem BlockCtx.ids_append_after_suffix_plug :
      (ctx : BlockCtx ι) → (b : Block ι) → b.ids ++ ctx.after <:+ (ctx.plug b).ids
    | .part id title metadata left right subParts frames, b =>
      List.IsSuffix.trans ⟨id :: left.toList.flatMap Block.ids, by simp [Part.ids, BlockCtx.after]⟩
        ids_append_framesAfter_suffix
    | .blockquote id left right ctx, b =>
      List.IsSuffix.trans ⟨id :: left.toList.flatMap Block.ids, by simp [Block.ids, BlockCtx.after]⟩
        (BlockCtx.ids_append_after_suffix_plug ctx (.blockquote id (left ++ #[b] ++ right)))
    | .directive id name args left right ctx, b =>
      List.IsSuffix.trans ⟨id :: left.toList.flatMap Block.ids, by simp [Block.ids, BlockCtx.after]⟩
        (BlockCtx.ids_append_after_suffix_plug ctx
          (.directive id name args (left ++ #[b] ++ right)))
    | .item id left right ctx, b =>
      List.IsSuffix.trans ⟨id :: left.toList.flatMap Block.ids, by simp [Item.ids, BlockCtx.after]⟩
        (ItemCtx.ids_append_after_suffix_plug ctx ⟨id, left ++ #[b] ++ right⟩)
    | .descItem id term left right ctx, b =>
      List.IsSuffix.trans
        ⟨id :: (term.toList.flatMap Inline.ids ++ left.toList.flatMap Block.ids),
          by simp [DescItem.ids, BlockCtx.after]⟩
        (DescItemCtx.ids_append_after_suffix_plug ctx ⟨id, term, left ++ #[b] ++ right⟩)

  theorem ItemCtx.ids_append_after_suffix_plug :
      (ctx : ItemCtx ι (BlockCtx ι)) → (i : Item ι) → i.ids ++ ctx.after <:+ (ctx.plug i).ids
    | .mk ordered listId left right ctx, i =>
      List.IsSuffix.trans
        ⟨listId :: left.toList.flatMap Item.ids, by
          cases ordered <;> simp [Block.ids_ul, Block.ids_ol, listBlock, ItemCtx.after]⟩
        (BlockCtx.ids_append_after_suffix_plug ctx
          (listBlock ordered listId (left ++ #[i] ++ right)))

  theorem DescItemCtx.ids_append_after_suffix_plug :
      (ctx : DescItemCtx ι (BlockCtx ι)) → (i : DescItem ι) →
        i.ids ++ ctx.after <:+ (ctx.plug i).ids
    | .mk listId left right ctx, i =>
      List.IsSuffix.trans
        ⟨listId :: left.toList.flatMap DescItem.ids, by simp [Block.ids_dl, DescItemCtx.after]⟩
        (BlockCtx.ids_append_after_suffix_plug ctx (.dl listId (left ++ #[i] ++ right)))
end

namespace Zipper

theorem rest_suffix_root_ids {z : Zipper ι} : z.rest <:+ z.root.ids := by
  match z with
  | .part ⟨p, frames⟩ => exact ids_append_framesAfter_suffix
  | .block ⟨b, ctx⟩ => exact ctx.ids_append_after_suffix_plug b
  | .item ⟨i, ctx⟩ => exact ctx.ids_append_after_suffix_plug i
  | .descItem ⟨i, ctx⟩ => exact ctx.ids_append_after_suffix_plug i

/-! # Moves Visit the Node IDs in Order -/

attribute [local grind =] rest after focus Node.ids BlockCtx.after ItemCtx.after DescItemCtx.after
  framesAfter Node.id Block.id Part.ids_mk Block.ids_ul Block.ids_ol Block.ids_dl
  Block.ids_blockquote Block.ids_directive Item.ids DescItem.ids

theorem framesAfter_eq_rest_of_skipPart? {p : Part ι} {frames : List (PartFrame ι)}
    {z : Zipper ι} (h : skipPart? p frames = some z) : framesAfter frames = z.rest := by
  fun_induction skipPart? p frames with grind [skipPart?]

/--
The node IDs after a block, a list item or a description list item are those from the focus on
after moving past it.
-/
theorem after_eq_rest_of_skipBlock?_skipDescItem?_skipItem? :
    (∀ b (ctx : BlockCtx ι) z, skipBlock? b ctx = some z → ctx.after = z.rest) ∧
    (∀ i (ctx : DescItemCtx ι (BlockCtx ι)) z, skipDescItem? i ctx = some z → ctx.after = z.rest) ∧
    (∀ i (ctx : ItemCtx ι (BlockCtx ι)) z, skipItem? i ctx = some z → ctx.after = z.rest) := by
  apply skipBlock?.mutual_induct <;> intros <;>
    grind [skipBlock?, skipItem?, skipDescItem?, framesAfter_eq_rest_of_skipPart?]

@[local grind →]
theorem after_eq_rest_of_skip?_eq_some {z z' : Zipper ι} (h : z.skip? = some z') :
    z.after = z'.rest := by
  have := after_eq_rest_of_skipBlock?_skipDescItem?_skipItem? (ι := ι)
  rcases z with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    grind [skip?, framesAfter_eq_rest_of_skipPart?]

@[local grind →]
theorem exists_rest_eq_of_down?_eq_some {z z' : Zipper ι} (h : z.down? = some z') :
    ∃ pre, z.rest = z.focus.id :: pre ++ z'.rest := by
  rcases z with ⟨⟨⟩, _⟩ | ⟨b, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨_, term, _⟩, _⟩ <;> (try cases b)
  case descItem => exact ⟨term.toList.flatMap Inline.ids, by grind [down?, firstBlock?]⟩
  all_goals exact ⟨[], by grind [down?, firstBlock?]⟩

public theorem exists_rest_eq_of_next?_eq_some {z z' : Zipper ι} (h : z.next? = some z') :
    ∃ pre, z.rest = z.focus.id :: pre ++ z'.rest := by
  have : z.down? = some z' ∨ z.skip? = some z' := by grind [next?, Option.or_eq_some_iff]
  rcases this with h | h
  · exact exists_rest_eq_of_down?_eq_some h
  · exact ⟨z.focus.ids.tail, by grind [Node.ids_eq_cons]⟩

@[local grind →]
theorem rest_suffix_of_next? {z z' : Zipper ι} (h : z.next? = some z') : z'.rest <:+ z.rest :=
  let ⟨pre, hpre⟩ := exists_rest_eq_of_next?_eq_some h
  ⟨z.focus.id :: pre, by simp [hpre]⟩

theorem rest_suffix_of_nextN {n : Nat} {z z' : Zipper ι} (h : z.nextN n = some z') :
    z'.rest <:+ z.rest := by
  fun_induction nextN n z generalizing z' with grind [List.IsSuffix.trans]

theorem focus_id_mem_rest {z : Zipper ι} : z.focus.id ∈ z.rest := by
  rw [rest, Node.ids_eq_cons]
  simp

/--
When the root part has no duplicate node IDs, the nodes that moving forward in document order
reaches after different numbers of steps have different node IDs.
-/
public theorem focus_id_ne_of_nextN {z y z' : Zipper ι} {m n : Nat} (hnd : z.root.ids.Nodup)
    (hm : z.nextN m = some y) (hn : z.nextN n = some z') (hmn : m < n) :
    y.focus.id ≠ z'.focus.id := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by grind⟩
  rw [nextN_add, hm, Option.bind_some, nextN_succ'] at hn
  obtain ⟨y1, hy1, hk⟩ : ∃ y1, y.next? = some y1 ∧ y1.nextN k = some z' := by grind
  let ⟨pre, hpre⟩ := exists_rest_eq_of_next?_eq_some hy1
  have hnd' : y.rest.Nodup :=
    hnd.sublist ((rest_suffix_of_nextN hm).trans rest_suffix_root_ids).sublist
  rw [hpre, List.cons_append, List.nodup_cons] at hnd'
  intro heq
  apply hnd'.1
  have := (rest_suffix_of_nextN hk).subset (focus_id_mem_rest (z := z'))
  simp [heq, this]

/-- The focus has no duplicate node IDs when the root part has none. -/
public theorem nodup_focus_ids {z : Zipper ι} (h : z.root.ids.Nodup) : z.focus.ids.Nodup :=
  h.sublist ((List.prefix_append _ _).sublist.trans rest_suffix_root_ids.sublist)

/-! # Replacing the Focus -/

theorem exists_ids_plugFrames (frames : List (PartFrame ι)) :
    ∃ pre, ∀ p : Part ι, (plugFrames p frames).ids = pre ++ (p.ids ++ framesAfter frames) := by
  induction frames with
  | nil => exact ⟨[], fun p => by simp [framesAfter]⟩
  | cons f frames ih =>
    let ⟨pre, h⟩ := ih
    refine ⟨pre ++ f.id :: (f.blocks.toList.flatMap Block.ids ++ f.left.toList.flatMap Part.ids),
      fun p => ?_⟩
    rw [plugFrames_cons, h, PartFrame.plug, Part.ids]
    simp [framesAfter]

end Zipper

section

open Zipper

mutual
  theorem BlockCtx.exists_ids_plug :
      (ctx : BlockCtx ι) → ∃ pre, ∀ b : Block ι, (ctx.plug b).ids = pre ++ (b.ids ++ ctx.after)
    | .part id title metadata left right subParts frames => by
      let ⟨pre, h⟩ := exists_ids_plugFrames (ι := ι) frames
      exact ⟨pre ++ id :: left.toList.flatMap Block.ids, fun b => by
        rw [BlockCtx.plug, h, Part.ids]; simp [BlockCtx.after]⟩
    | .blockquote id left right ctx => by
      let ⟨pre, h⟩ := BlockCtx.exists_ids_plug ctx
      exact ⟨pre ++ id :: left.toList.flatMap Block.ids, fun b => by
        rw [BlockCtx.plug, h]; simp [Block.ids, BlockCtx.after]⟩
    | .directive id name args left right ctx => by
      let ⟨pre, h⟩ := BlockCtx.exists_ids_plug ctx
      exact ⟨pre ++ id :: left.toList.flatMap Block.ids, fun b => by
        rw [BlockCtx.plug, h]; simp [Block.ids, BlockCtx.after]⟩
    | .item id left right ctx => by
      let ⟨pre, h⟩ := ItemCtx.exists_ids_plug ctx
      exact ⟨pre ++ id :: left.toList.flatMap Block.ids, fun b => by
        rw [BlockCtx.plug, h]; simp [Item.ids, BlockCtx.after]⟩
    | .descItem id term left right ctx => by
      let ⟨pre, h⟩ := DescItemCtx.exists_ids_plug ctx
      exact ⟨pre ++ id :: (term.toList.flatMap Inline.ids ++ left.toList.flatMap Block.ids),
        fun b => by rw [BlockCtx.plug, h]; simp [DescItem.ids, BlockCtx.after]⟩

  theorem ItemCtx.exists_ids_plug : (ctx : ItemCtx ι (BlockCtx ι)) →
      ∃ pre, ∀ i : Item ι, (ctx.plug i).ids = pre ++ (i.ids ++ ctx.after)
    | .mk ordered listId left right ctx => by
      let ⟨pre, h⟩ := BlockCtx.exists_ids_plug ctx
      exact ⟨pre ++ listId :: left.toList.flatMap Item.ids, fun i => by
        rw [ItemCtx.plug, h]
        cases ordered <;> simp [listBlock, Block.ids_ul, Block.ids_ol, ItemCtx.after]⟩

  theorem DescItemCtx.exists_ids_plug : (ctx : DescItemCtx ι (BlockCtx ι)) →
      ∃ pre, ∀ i : DescItem ι, (ctx.plug i).ids = pre ++ (i.ids ++ ctx.after)
    | .mk listId left right ctx => by
      let ⟨pre, h⟩ := BlockCtx.exists_ids_plug ctx
      exact ⟨pre ++ listId :: left.toList.flatMap DescItem.ids, fun i => by
        rw [DescItemCtx.plug, h]; simp [Block.ids_dl, DescItemCtx.after]⟩
end

end

namespace Zipper

/--
Replacing the focus with a node replaces the focus's node IDs among the root part's with the node's,
and keeps the node IDs before and after them.
-/
public theorem exists_ids_root_of_replaceFocus? {z z' : Zipper ι} {n : Node ι}
    (h : z.replaceFocus? n = some z') :
    ∃ pre post,
      z.root.ids = pre ++ (z.focus.ids ++ post) ∧ z'.root.ids = pre ++ (n.ids ++ post) := by
  match z, n with
  | .part ⟨p, frames⟩, .part q =>
    cases h
    let ⟨pre, hpre⟩ := exists_ids_plugFrames (ι := ι) frames
    exact ⟨pre, framesAfter frames, by simp [hpre, focus, Node.ids], by simp [hpre, Node.ids]⟩
  | .block ⟨b, ctx⟩, .block c =>
    cases h
    let ⟨pre, hpre⟩ := ctx.exists_ids_plug
    exact ⟨pre, ctx.after, by simp [hpre, focus, Node.ids], by simp [hpre, Node.ids]⟩
  | .item ⟨i, ctx⟩, .item j =>
    cases h
    let ⟨pre, hpre⟩ := ctx.exists_ids_plug
    exact ⟨pre, ctx.after, by simp [hpre, focus, Node.ids], by simp [hpre, Node.ids]⟩
  | .descItem ⟨i, ctx⟩, .descItem j =>
    cases h
    let ⟨pre, hpre⟩ := ctx.exists_ids_plug
    exact ⟨pre, ctx.after, by simp [hpre, focus, Node.ids], by simp [hpre, Node.ids]⟩
  | .part _, .block _ | .part _, .item _ | .part _, .descItem _ | .block _, .part _
  | .block _, .item _ | .block _, .descItem _ | .item _, .part _ | .item _, .block _
  | .item _, .descItem _ | .descItem _, .part _ | .descItem _, .block _
  | .descItem _, .item _ => simp [replaceFocus?] at h

/-! # Moving Down and Back -/

attribute [local grind →] up?_eq_some_of_child?_eq_some

@[local grind →]
theorem root_eq_of_lastChild?_eq_some {z c : Zipper ι} (h : z.lastChild? = some c) :
    c.root = z.root := by
  grind [lastChild?]

@[simp, grind =]
public theorem root_lastDescendant {z : Zipper ι} : z.lastDescendant.root = z.root := by
  fun_induction lastDescendant z with grind

@[grind →]
public theorem root_eq_of_prev?_eq_some {z p : Zipper ι} (h : z.prev? = some p) :
    p.root = z.root := by
  grind [prev?, left?]

public theorem isSome_child? {z : Zipper ι} {i : Nat} (h : i < z.focus.children.size) :
    (z.child? i).isSome := by
  rcases z with ⟨⟨⟩, _⟩ | ⟨b, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ <;> (try cases b) <;>
    grind [child?, atIndex?, focus, Node.children]

public theorem getElem?_children_of_child?_eq_some {z c : Zipper ι} {i : Nat}
    (h : z.child? i = some c) : z.focus.children[i]? = some c.focus := by
  grind

theorem childCount_eq_size_children {z : Zipper ι} : z.childCount = z.focus.children.size := by
  rcases z with _ | ⟨b, _⟩ | _ | _ <;> (try cases b) <;> simp [childCount, focus, Node.children]

public theorem back?_children_of_lastChild?_eq_some {z c : Zipper ι} (h : z.lastChild? = some c) :
    z.focus.children.back? = some c.focus := by
  grind [lastChild?, childCount_eq_size_children, getElem?_children_of_child?_eq_some]

public theorem isSome_lastChild? {z : Zipper ι} (h : 0 < z.focus.children.size) :
    z.lastChild?.isSome := by
  grind [lastChild?, childCount_eq_size_children, isSome_child?]

public theorem isSome_up?_of_child?_eq_some {z c : Zipper ι} {i : Nat}
    (h : z.child? i = some c) : c.up?.isSome := by
  grind

public theorem isSome_up?_of_lastChild?_eq_some {z c : Zipper ι} (h : z.lastChild? = some c) :
    c.up?.isSome := by
  grind [lastChild?, isSome_up?_of_child?_eq_some]

public theorem isSome_prev?_of_isSome_up? {z : Zipper ι} (h : z.up?.isSome) : z.prev?.isSome := by
  grind [prev?]

/--
Moving to the node before the last node in a focus, or before that node's own last node, succeeds.
-/
public theorem isSome_prev?_of_bind_lastChild?_eq_some {o : Option (Zipper ι)} {m : Zipper ι}
    (h : o.bind lastChild? = some m) {p : Prop} [Decidable p] (hl : p → m.lastChild?.isSome) :
    (if hp : p then m.lastChild?.get (hl hp) else m).prev?.isSome := by
  grind [isSome_prev?_of_isSome_up?, isSome_up?_of_lastChild?_eq_some]

public theorem focus_eq_of_replaceFocus?_eq_some {z z' : Zipper ι} {n : Node ι}
    (h : z.replaceFocus? n = some z') : z'.focus = n := by
  cases z <;> cases n <;> grind [replaceFocus?, focus]

theorem root_eq_of_foldlM_child?_eq_some {path : List Nat} {y z : Zipper ι}
    (h : path.foldlM child? y = some z) : z.root = y.root := by
  induction path generalizing y with grind

/-- Going to a path in a surface document gives a zipper whose root part is that document. -/
@[grind →]
public theorem root_eq_of_goto_eq_some {doc : Part ι} {path : List Nat} {z : Zipper ι}
    (h : goto doc path = some z) : z.root = doc := by
  grind [goto, start, root_part, plugFrames_nil, root_eq_of_foldlM_child?_eq_some]

end Zipper

end VersoGen.Doc
