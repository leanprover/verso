/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Doc.Basic

set_option doc.verso true

/-!
A zipper over surface documents, which the edit pass uses to visit and edit nodes. Besides its
focus, the zipper keeps the context that leads back to the root part, so that an edit at the focus
gives the whole edited document. The zipper's traversal visits nodes in document order.
-/

namespace VersoGen.Doc

open SurfaceDoc

attribute [local grind →] Array.sizeOf_lt_of_mem Array.mem_of_getElem?

/-- A part with the sub-part on the zipper's path to the focus taken out. -/
public structure PartFrame (ι : Type) where
  id : ι
  title : String
  metadata : Array (String × String)
  blocks : Array (Block ι)
  /-- The sub-parts before the one taken out. -/
  left : Array (Part ι)
  /-- The sub-parts after the one taken out. -/
  right : Array (Part ι)
deriving Inhabited

/-- The part, with {name}`p` in the place of the sub-part that was taken out. -/
@[simp] def PartFrame.plug (f : PartFrame ι) (p : Part ι) : Part ι :=
  { f with
    subParts := f.left ++ #[p] ++ f.right }

/--
The context of a list item: whether the list is ordered, the list's node ID, the items before and
after the item, and the list's context, of type {name}`α`.
-/
public structure ItemCtx (ι α : Type) where
  ordered : Bool
  listId : ι
  left : Array (Item ι)
  right : Array (Item ι)
  ctx : α
deriving Inhabited

/--
The context of a description list item: the list's node ID, the items before and after it and the
list's context, of type {name}`α`.
-/
public structure DescItemCtx (ι α : Type) where
  listId : ι
  left : Array (DescItem ι)
  right : Array (DescItem ι)
  ctx : α
deriving Inhabited

/--
The context of a block: the blocks before and after it, the node that contains them, and that
node's context.

The first argument of each constructor is the ID of the node that contains the blocks.
-/
public inductive BlockCtx (ι : Type) where
  /-- In a part's blocks. The frames lead from the part's parent to the root part. -/
  | part (id : ι) (title : String) (metadata : Array (String × String))
      (left right : Array (Block ι)) (subParts : Array (Part ι)) (frames : List (PartFrame ι))
  | blockquote (id : ι) (left right : Array (Block ι)) (ctx : BlockCtx ι)
  | directive (id : ι) (name args : String) (left right : Array (Block ι)) (ctx : BlockCtx ι)
  | item (id : ι) (left right : Array (Block ι)) (ctx : ItemCtx ι (BlockCtx ι))
  | descItem (id : ι) (term : Array (Inline ι)) (left right : Array (Block ι))
      (ctx : DescItemCtx ι (BlockCtx ι))

public instance [Inhabited ι] : Inhabited (BlockCtx ι) := ⟨.part default "" #[] #[] #[] #[] []⟩

def listBlock (ordered : Bool) (id : ι) (items : Array (Item ι)) : Block ι :=
  if ordered then .ol id items else .ul id items

/-- The root part, with {name}`p` in the place that the frames describe. -/
def plugFrames (p : Part ι) (frames : List (PartFrame ι)) : Part ι :=
  frames.foldl (fun p f => f.plug p) p

mutual
  /-- The root part, with {name}`b` in the place that the context describes. -/
  @[simp] def BlockCtx.plug (b : Block ι) : BlockCtx ι → Part ι
    | .part id title metadata left right subParts frames =>
      plugFrames { id, title, metadata, blocks := left ++ #[b] ++ right, subParts } frames
    | .blockquote id left right ctx => BlockCtx.plug (.blockquote id (left ++ #[b] ++ right)) ctx
    | .directive id name args left right ctx =>
      BlockCtx.plug (.directive id name args (left ++ #[b] ++ right)) ctx
    | .item id left right ctx => ItemCtx.plug ⟨id, left ++ #[b] ++ right⟩ ctx
    | .descItem id term left right ctx => DescItemCtx.plug ⟨id, term, left ++ #[b] ++ right⟩ ctx

  /-- The root part, with {name}`i` in the place that the context describes. -/
  @[simp] def ItemCtx.plug (i : Item ι) : ItemCtx ι (BlockCtx ι) → Part ι
    | .mk ordered listId left right ctx =>
      BlockCtx.plug (listBlock ordered listId (left ++ #[i] ++ right)) ctx

  /-- The root part, with {name}`i` in the place that the context describes. -/
  @[simp] def DescItemCtx.plug (i : DescItem ι) : DescItemCtx ι (BlockCtx ι) → Part ι
    | .mk listId left right ctx => BlockCtx.plug (.dl listId (left ++ #[i] ++ right)) ctx
end

public structure PartZipper (ι : Type) where
  focus : Part ι
  /-- The frames from the part's parent to the root part. -/
  frames : List (PartFrame ι)
deriving Inhabited

public structure BlockZipper (ι : Type) where
  focus : Block ι
  ctx : BlockCtx ι
deriving Inhabited

public structure ItemZipper (ι : Type) where
  focus : Item ι
  ctx : ItemCtx ι (BlockCtx ι)
deriving Inhabited

public structure DescItemZipper (ι : Type) where
  focus : DescItem ι
  ctx : DescItemCtx ι (BlockCtx ι)
deriving Inhabited

/-- A surface document with a focused part, block, list item or description list item. -/
public inductive Zipper (ι : Type) where
  | part (z : PartZipper ι)
  | block (z : BlockZipper ι)
  | item (z : ItemZipper ι)
  | descItem (z : DescItemZipper ι)
deriving Inhabited

namespace Zipper

/-- A zipper focused on the root part. -/
public def start (doc : Part ι) : Zipper ι := .part ⟨doc, []⟩

/-- The root part, with the focus in its place. -/
public def root : Zipper ι → Part ι
  | .part ⟨p, frames⟩ => plugFrames p frames
  | .block ⟨b, ctx⟩ => ctx.plug b
  | .item ⟨i, ctx⟩ => ctx.plug i
  | .descItem ⟨i, ctx⟩ => ctx.plug i

public def focus : Zipper ι → Node ι
  | .part z => .part z.focus
  | .block z => .block z.focus
  | .item z => .item z.focus
  | .descItem z => .descItem z.focus

/-- The zipper focused on the first block of {name}`blocks`, with the given context for it. -/
def firstBlock? (blocks : Array (Block ι)) (ctx : Array (Block ι) → BlockCtx ι) :
    Option (Zipper ι) :=
  blocks[0]?.map fun b => .block ⟨b, ctx (blocks.extract 1)⟩

/-- Moves to the first node in the focus. -/
def down? : Zipper ι → Option (Zipper ι)
  | .part ⟨p, frames⟩ =>
    match p.blocks[0]? with
    | some b =>
      some (.block ⟨b, .part p.id p.title p.metadata #[] (p.blocks.extract 1) p.subParts frames⟩)
    | none =>
      p.subParts[0]?.map fun s =>
        .part ⟨s, { p with left := #[], right := p.subParts.extract 1 } :: frames⟩
  | .block ⟨b, ctx⟩ =>
    match b with
    | .blockquote id bs => firstBlock? bs (.blockquote id #[] · ctx)
    | .directive id name args bs => firstBlock? bs (.directive id name args #[] · ctx)
    | .ul id items => items[0]?.map fun i => .item ⟨i, .mk false id #[] (items.extract 1) ctx⟩
    | .ol id items => items[0]?.map fun i => .item ⟨i, .mk true id #[] (items.extract 1) ctx⟩
    | .dl id items => items[0]?.map fun i => .descItem ⟨i, .mk id #[] (items.extract 1) ctx⟩
    | _ => none
  | .item ⟨⟨id, bs⟩, ctx⟩ => firstBlock? bs (.item id #[] · ctx)
  | .descItem ⟨⟨id, term, bs⟩, ctx⟩ => firstBlock? bs (.descItem id term #[] · ctx)

/-- Moves from a part to the first following sibling of it or of one of the parts it is in. -/
def skipPart? (p : Part ι) : List (PartFrame ι) → Option (Zipper ι)
  | [] => none
  | f :: frames =>
    match f.right[0]? with
    | some r =>
      some (.part ⟨r, { f with left := f.left.push p, right := f.right.extract 1 } :: frames⟩)
    | none => skipPart? (f.plug p) frames

mutual
  /-- Moves from a block to the first following sibling of it or of one of the nodes it is in. -/
  def skipBlock? (b : Block ι) : BlockCtx ι → Option (Zipper ι)
    | .part id title metadata left right subParts frames =>
      match right[0]? with
      | some r =>
        some (.block ⟨r, .part id title metadata (left.push b) (right.extract 1) subParts frames⟩)
      | none =>
        let blocks := left.push b
        match subParts[0]? with
        | some s =>
          let frame : PartFrame ι :=
            { id, title, metadata, blocks, left := #[], right := subParts.extract 1 }
          some (.part ⟨s, frame :: frames⟩)
        | none => skipPart? { id, title, metadata, blocks, subParts } frames
    | .blockquote id left right ctx =>
      match right[0]? with
      | some r => some (.block ⟨r, .blockquote id (left.push b) (right.extract 1) ctx⟩)
      | none => skipBlock? (.blockquote id (left.push b)) ctx
    | .directive id name args left right ctx =>
      match right[0]? with
      | some r => some (.block ⟨r, .directive id name args (left.push b) (right.extract 1) ctx⟩)
      | none => skipBlock? (.directive id name args (left.push b)) ctx
    | .item id left right ctx =>
      match right[0]? with
      | some r => some (.block ⟨r, .item id (left.push b) (right.extract 1) ctx⟩)
      | none => skipItem? ⟨id, left.push b⟩ ctx
    | .descItem id term left right ctx =>
      match right[0]? with
      | some r => some (.block ⟨r, .descItem id term (left.push b) (right.extract 1) ctx⟩)
      | none => skipDescItem? ⟨id, term, left.push b⟩ ctx

  /--
  Moves from a list item to the first following sibling of it or of one of the nodes it is in.
  -/
  def skipItem? (i : Item ι) : ItemCtx ι (BlockCtx ι) → Option (Zipper ι)
    | .mk ordered listId left right ctx =>
      match right[0]? with
      | some r => some (.item ⟨r, .mk ordered listId (left.push i) (right.extract 1) ctx⟩)
      | none => skipBlock? (listBlock ordered listId (left.push i)) ctx

  /--
  Moves from a description list item to the first following sibling of it or of one of the nodes it
  is in.
  -/
  def skipDescItem? (i : DescItem ι) : DescItemCtx ι (BlockCtx ι) → Option (Zipper ι)
    | .mk listId left right ctx =>
      match right[0]? with
      | some r => some (.descItem ⟨r, .mk listId (left.push i) (right.extract 1) ctx⟩)
      | none => skipBlock? (.dl listId (left.push i)) ctx
end

/-- Moves to the first following sibling of the focus or of one of the nodes it is in. -/
def skip? : Zipper ι → Option (Zipper ι)
  | .part ⟨p, frames⟩ => skipPart? p frames
  | .block ⟨b, ctx⟩ => skipBlock? b ctx
  | .item ⟨i, ctx⟩ => skipItem? i ctx
  | .descItem ⟨i, ctx⟩ => skipDescItem? i ctx

/-- Moves to the next node in document order. -/
public def next? (z : Zipper ι) : Option (Zipper ι) := z.down? <|> z.skip?

/-- Moves {lit}`n` nodes forward in document order. -/
@[expose] public def nextN : Nat → Zipper ι → Option (Zipper ι)
  | 0, z => some z
  | n + 1, z => (nextN n z).bind next?

/-- The number of nodes directly in the focus. -/
def childCount : Zipper ι → Nat
  | .part ⟨p, _⟩ => p.blocks.size + p.subParts.size
  | .block ⟨b, _⟩ =>
    match b with
    | .ul _ items | .ol _ items => items.size
    | .dl _ items => items.size
    | .blockquote _ bs | .directive (blocks := bs) .. => bs.size
    | _ => 0
  | .item ⟨i, _⟩ => i.blocks.size
  | .descItem ⟨i, _⟩ => i.blocks.size

/-- The zipper focused on {name}`xs`'s element at {name}`i`, with the context made from the rest. -/
def atIndex? (xs : Array α) (i : Nat) (zip : α → Array α → Array α → Zipper ι) :
    Option (Zipper ι) :=
  xs[i]?.map fun x => zip x (xs.extract 0 i) (xs.extract (i + 1))

/--
Moves to the node at index {name}`i` of the nodes directly in the focus. A part's blocks come before
its sub-parts.
-/
public def child? (z : Zipper ι) (i : Nat) : Option (Zipper ι) :=
  match z with
  | .part ⟨p, frames⟩ =>
    if i < p.blocks.size then
      atIndex? p.blocks i fun b l r =>
        .block ⟨b, .part p.id p.title p.metadata l r p.subParts frames⟩
    else
      atIndex? p.subParts (i - p.blocks.size) fun s l r =>
        .part ⟨s, { p with left := l, right := r } :: frames⟩
  | .block ⟨b, ctx⟩ =>
    match b with
    | .blockquote id bs => atIndex? bs i fun b l r => .block ⟨b, .blockquote id l r ctx⟩
    | .directive id name args bs =>
      atIndex? bs i fun b l r => .block ⟨b, .directive id name args l r ctx⟩
    | .ul id items => atIndex? items i fun x l r => .item ⟨x, .mk false id l r ctx⟩
    | .ol id items => atIndex? items i fun x l r => .item ⟨x, .mk true id l r ctx⟩
    | .dl id items => atIndex? items i fun x l r => .descItem ⟨x, .mk id l r ctx⟩
    | _ => none
  | .item ⟨⟨id, bs⟩, ctx⟩ => atIndex? bs i fun b l r => .block ⟨b, .item id l r ctx⟩
  | .descItem ⟨⟨id, term, bs⟩, ctx⟩ =>
    atIndex? bs i fun b l r => .block ⟨b, .descItem id term l r ctx⟩

/-- Moves to the focus's parent, the node that contains the focus. -/
public def up? : Zipper ι → Option (Zipper ι)
  | .part ⟨_, []⟩ => none
  | .part ⟨p, f :: frames⟩ => some (.part ⟨f.plug p, frames⟩)
  | .block ⟨b, ctx⟩ =>
    match ctx with
    | .part id title metadata left right subParts frames =>
      some (.part ⟨{ id, title, metadata, blocks := left ++ #[b] ++ right, subParts }, frames⟩)
    | .blockquote id left right ctx =>
      some (.block ⟨.blockquote id (left ++ #[b] ++ right), ctx⟩)
    | .directive id name args left right ctx =>
      some (.block ⟨.directive id name args (left ++ #[b] ++ right), ctx⟩)
    | .item id left right ctx => some (.item ⟨⟨id, left ++ #[b] ++ right⟩, ctx⟩)
    | .descItem id term left right ctx =>
      some (.descItem ⟨⟨id, term, left ++ #[b] ++ right⟩, ctx⟩)
  | .item ⟨i, .mk ordered listId left right ctx⟩ =>
    some (.block ⟨listBlock ordered listId (left ++ #[i] ++ right), ctx⟩)
  | .descItem ⟨i, .mk listId left right ctx⟩ =>
    some (.block ⟨.dl listId (left ++ #[i] ++ right), ctx⟩)

noncomputable def contextSize : Zipper ι → Nat
  | .part ⟨_, frames⟩ => sizeOf frames
  | .block ⟨_, ctx⟩ => sizeOf ctx
  | .item ⟨_, ctx⟩ => sizeOf ctx
  | .descItem ⟨_, ctx⟩ => sizeOf ctx

@[local grind →]
theorem contextSize_lt_of_up?_eq_some {z parent : Zipper ι} (h : z.up? = some parent) :
    parent.contextSize < z.contextSize := by
  rcases z with ⟨_, _ | _⟩ | ⟨_, ctx⟩ | ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ <;> (try cases ctx) <;>
    grind [up?, contextSize]

/-- The index of the focus among the children of its parent. -/
public def indexInParent : Zipper ι → Nat
  | .part ⟨_, []⟩ => 0
  | .part ⟨_, f :: _⟩ => f.blocks.size + f.left.size
  | .block ⟨_, ctx⟩ =>
    match ctx with
    | .part (left := left) .. | .blockquote (left := left) .. | .directive (left := left) ..
    | .item (left := left) .. | .descItem (left := left) .. => left.size
  | .item ⟨_, ctx⟩ => ctx.left.size
  | .descItem ⟨_, ctx⟩ => ctx.left.size

public def lastChild? (z : Zipper ι) : Option (Zipper ι) :=
  if z.childCount == 0 then none else z.child? (z.childCount - 1)

@[local grind →]
theorem sizeOf_focus_lt_of_child? {z c : Zipper ι} {i : Nat} (h : z.child? i = some c) :
    sizeOf c.focus < sizeOf z.focus := by
  rcases z with ⟨⟨⟩, _⟩ | ⟨b, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ <;> (try cases b) <;>
    grind [child?, atIndex?, focus]

/--
Moves to the last node in the focus in document order, or stays at a focus without children.
-/
public def lastDescendant (z : Zipper ι) : Zipper ι :=
  match _h : z.lastChild? with
  | some z' => lastDescendant z'
  | none => z
termination_by sizeOf z.focus
decreasing_by grind [lastChild?]

/-- Moves to the focus's previous sibling. -/
def left? (z : Zipper ι) : Option (Zipper ι) := do
  let i := z.indexInParent
  if i == 0 then none else (← z.up?).child? (i - 1)

/--
Moves to the node before the focus in document order, from which {name}`next?` returns to the focus.
-/
public def prev? (z : Zipper ι) : Option (Zipper ι) :=
  match z.left? with
  | some z' => some z'.lastDescendant
  | none => z.up?

/-- The indices of the nodes that lead from the root part to the focus. -/
public def indexPath (z : Zipper ι) : List Nat :=
  match _h : z.up? with
  | some parent => parent.indexPath ++ [z.indexInParent]
  | none => []
termination_by z.contextSize
decreasing_by grind

/-- Moves to the node at a path of indices from the root part. -/
public def goto (doc : Part ι) (path : List Nat) : Option (Zipper ι) :=
  path.foldlM child? (start doc)

/--
The zipper with its focus replaced by a node of the same kind, or {name}`none` for another kind.
-/
public def replaceFocus? (z : Zipper ι) (n : Node ι) : Option (Zipper ι) :=
  match z, n with
  | .part z, .part p => some (.part { z with focus := p })
  | .block z, .block b => some (.block { z with focus := b })
  | .item z, .item i => some (.item { z with focus := i })
  | .descItem z, .descItem i => some (.descItem { z with focus := i })
  | _, _ => none

public def inDirective (z : Zipper ι) : Bool :=
  match _h : z.up? with
  | some parent => parent.focus matches .block (.directive ..) || parent.inDirective
  | none => false
termination_by z.contextSize
decreasing_by grind
