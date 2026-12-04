/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Doc.Basic
import all VersoGen.Doc.Basic
import VersoGen.List

set_option doc.verso true

/-! The node IDs of surface documents as lists in document order, and theorems about them. -/

namespace VersoGen.Doc.SurfaceDoc

attribute [local grind →] Array.sizeOf_lt_of_mem
attribute [local grind! .] ItemOf.sizeOf_blocks_lt DescItemOf.sizeOf_blocks_lt

/-! # The Lists of Node IDs -/

/-- The node IDs of an inline and of the inlines in it, in document order. -/
@[expose] public def Inline.ids : Inline ι → List ι
  | .text id _ | .image id .. | .code id _ | .footnote id _ => [id]
  | .emph id c | .bold id c | .link id c _ | .role id _ _ c => id :: c.toList.flatMap Inline.ids
decreasing_by all_goals grind

@[expose] public def Line.ids (l : Line ι) : List ι := [l.id]

/-- The node IDs of a block and of everything in it, in document order. -/
@[expose] public def Block.ids : Block ι → List ι
  | .para id c | .footnoteDef id _ c => id :: c.toList.flatMap Inline.ids
  | .ul id items | .ol id items =>
    id :: items.toList.flatMap fun i => i.id :: i.blocks.toList.flatMap Block.ids
  | .dl id items =>
    id :: items.toList.flatMap fun i =>
      i.id :: (i.term.toList.flatMap Inline.ids ++ i.blocks.toList.flatMap Block.ids)
  | .blockquote id bs | .directive id _ _ bs => id :: bs.toList.flatMap Block.ids
  | .code id _ _ lines => id :: lines.toList.flatMap Line.ids
  | .command id .. | .linkDef id .. => [id]
decreasing_by all_goals grind

/-- The node IDs of a list item and of the blocks in it, in document order. -/
@[expose] public def Item.ids (i : Item ι) : List ι := i.id :: i.blocks.toList.flatMap Block.ids

/-- The node IDs of a description list item, of its term and of its blocks, in document order. -/
@[expose] public def DescItem.ids (i : DescItem ι) : List ι :=
  i.id :: (i.term.toList.flatMap Inline.ids ++ i.blocks.toList.flatMap Block.ids)

/-- The node IDs of a part and of everything in it, in document order. -/
@[expose] public def Part.ids (p : Part ι) : List ι :=
  p.id :: (p.blocks.toList.flatMap Block.ids ++ p.subParts.toList.flatMap Part.ids)
decreasing_by cases p; grind

/-- The node IDs of a node and of everything in it, in document order. -/
@[expose] public def Node.ids : Node ι → List ι
  | .part p => p.ids
  | .block b => b.ids
  | .item i => i.ids
  | .descItem i => i.ids

theorem Inline.ids_emph {id : ι} {c : Array (Inline ι)} :
    (Inline.emph id c).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Inline.ids]

theorem Inline.ids_bold {id : ι} {c : Array (Inline ι)} :
    (Inline.bold id c).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Inline.ids]

theorem Inline.ids_link {id : ι} {c : Array (Inline ι)} {url : LinkTarget} :
    (Inline.link id c url).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Inline.ids]

theorem Inline.ids_role {id : ι} {name : String} {args : String} {c : Array (Inline ι)} :
    (Inline.role id name args c).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Inline.ids]

theorem Inline.ids_text {id : ι} {s : String} : (Inline.text id s).ids = [id] := by
  rw [Inline.ids]

theorem Block.ids_para {id : ι} {c : Array (Inline ι)} :
    (Block.para id c).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Block.ids]

theorem Block.ids_footnoteDef {id : ι} {label : String} {c : Array (Inline ι)} :
    (Block.footnoteDef id label c).ids = id :: c.toList.flatMap Inline.ids := by
  rw [Block.ids]

theorem Block.ids_blockquote {id : ι} {bs : Array (Block ι)} :
    (Block.blockquote id bs).ids = id :: bs.toList.flatMap Block.ids := by
  rw [Block.ids]

theorem Block.ids_directive {id : ι} {name args : String} {bs : Array (Block ι)} :
    (Block.directive id name args bs).ids = id :: bs.toList.flatMap Block.ids := by
  rw [Block.ids]

theorem Block.ids_code {id : ι} {name args : String} {lines : Array (Line ι)} :
    (Block.code id name args lines).ids = id :: lines.toList.flatMap Line.ids := by
  rw [Block.ids]

@[simp]
public theorem Line.flatMap_ids {ls : List (Line ι)} : ls.flatMap Line.ids = ls.map Line.id := by
  rw [List.map_eq_flatMap]
  rfl

theorem Block.ids_command {id : ι} {name args : String} :
    (Block.command id name args).ids = [id] := by
  rw [Block.ids]

theorem Block.ids_linkDef {id : ι} {label url : String} :
    (Block.linkDef id label url).ids = [id] := by
  rw [Block.ids]

theorem Part.ids_eq {p : Part ι} :
    p.ids = p.id :: (p.blocks.toList.flatMap Block.ids ++ p.subParts.toList.flatMap Part.ids) := by
  rw [Part.ids]

theorem Part.ids_mk {id : ι} {title : String} {metadata : Array (String × String)}
    {blocks : Array (Block ι)} {subParts : Array (Part ι)} :
    (Part.mk id title metadata blocks subParts).ids =
      id :: (blocks.toList.flatMap Block.ids ++ subParts.toList.flatMap Part.ids) :=
  Part.ids_eq

theorem Block.ids_ul {id : ι} {items : Array (Item ι)} :
    (Block.ul id items).ids = id :: items.toList.flatMap Item.ids := by
  rw [Block.ids]
  rfl

theorem Block.ids_ol {id : ι} {items : Array (Item ι)} :
    (Block.ol id items).ids = id :: items.toList.flatMap Item.ids := by
  rw [Block.ids]
  rfl

theorem Block.ids_dl {id : ι} {items : Array (DescItem ι)} :
    (Block.dl id items).ids = id :: items.toList.flatMap DescItem.ids := by
  rw [Block.ids]
  rfl

/-! # The Children of Nodes -/

@[simp, grind =]
public theorem Node.children_part {p : Part ι} :
    (Node.part p).children = p.blocks.map .block ++ p.subParts.map .part := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_ul {id : ι} {items : Array (Item ι)} :
    (Node.block (.ul id items)).children = items.map .item := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_ol {id : ι} {items : Array (Item ι)} :
    (Node.block (.ol id items)).children = items.map .item := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_dl {id : ι} {items : Array (DescItem ι)} :
    (Node.block (.dl id items)).children = items.map .descItem := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_blockquote {id : ι} {bs : Array (Block ι)} :
    (Node.block (.blockquote id bs)).children = bs.map .block := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_directive {id : ι} {name args : String} {bs : Array (Block ι)} :
    (Node.block (.directive id name args bs)).children = bs.map .block := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_item {i : Item ι} : (Node.item i).children = i.blocks.map .block := by
  simp [Node.children]

@[simp, grind =]
public theorem Node.children_descItem {i : DescItem ι} :
    (Node.descItem i).children = i.blocks.map .block := by
  simp [Node.children]

public theorem Node.sizeOf_lt_of_mem_children [SizeOf ι] {n c : Node ι} (h : c ∈ n.children) :
    sizeOf c < sizeOf n := by
  rcases n with p | b | ⟨⟩ | ⟨⟩
  · cases p; grind
  · cases b <;> grind [Node.children]
  all_goals grind

public theorem Node.sizeOf_lt_of_mem_zipIdx_children [SizeOf ι] {n c : Node ι} {i : Nat}
    (h : (c, i) ∈ n.children.zipIdx) : sizeOf c < sizeOf n :=
  Node.sizeOf_lt_of_mem_children (Array.fst_mem_of_mem_zipIdx h)

public theorem Node.ids_eq_cons {n : Node ι} : n.ids = n.id :: n.ids.tail := by
  rcases n with _ | b | _ | _ <;> (try cases b) <;>
    simp [Node.ids, Node.id, Part.ids, Block.ids, Block.id, Item.ids, DescItem.ids]

public theorem Inline.ids_eq_cons {x : Inline ι} : x.ids = x.id :: x.ids.tail := by
  cases x <;> simp [Inline.ids, Inline.id]

public theorem Node.children_flatMap_ids_suffix {n : Node ι} :
    n.children.toList.flatMap Node.ids <:+ n.ids := by
  rcases n with p | b | i | i
  · exact ⟨[p.id], by rw [Node.ids, Part.ids]; simp [Node.children, Node.ids, List.flatMap_map]⟩
  · cases b <;> simp [Node.children, Node.ids, Block.ids_ul, Block.ids_ol, Block.ids_dl,
      Block.ids, List.flatMap_map, List.suffix_cons]
  · exact ⟨[i.id], by simp [Node.children, Node.ids, Item.ids, List.flatMap_map]⟩
  · exact ⟨i.id :: i.term.toList.flatMap Inline.ids,
      by simp [Node.children, Node.ids, DescItem.ids, List.flatMap_map]⟩

public theorem Node.nodup_map_id_of_nodup_flatMap_ids {ns : List (Node ι)}
    (h : (ns.flatMap Node.ids).Nodup) : (ns.map Node.id).Nodup :=
  nodup_map_of_nodup_flatMap (fun n => by rw [Node.ids_eq_cons]; simp) h

public theorem Inline.nodup_map_id_of_nodup_flatMap_ids {xs : List (Inline ι)}
    (h : (xs.flatMap Inline.ids).Nodup) : (xs.map Inline.id).Nodup :=
  nodup_map_of_nodup_flatMap (fun x => by rw [Inline.ids_eq_cons]; simp) h

public theorem Node.nodup_map_id_children {n : Node ι} (h : n.ids.Nodup) :
    (n.children.toList.map Node.id).Nodup :=
  Node.nodup_map_id_of_nodup_flatMap_ids (h.sublist Node.children_flatMap_ids_suffix.sublist)

/-! # Replacing Node IDs Follows the Lists -/

theorem flatMap_mapM_of_forall_mem [Monad m] [LawfulMonad m] {xs : Array α} {g : α → m β}
    {h : β → List γ} {k : α → List δ} {f : δ → m γ}
    (hall : ∀ x ∈ xs, h <$> g x = (k x).mapM f) :
    (fun ys => ys.toList.flatMap h) <$> xs.mapM g = (xs.toList.flatMap k).mapM f := by
  rcases xs with ⟨xs⟩
  simp only [List.mem_toArray] at hall
  rw [Array.mapM_eq_mapM_toList]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    let ⟨hx, hxs⟩ := List.forall_mem_cons.1 hall
    simp [List.flatMap_cons, List.mapM_append, ← hx, ← ih hxs, List.mapM_cons]

theorem map_mapM_of_forall_mem [Monad m] [LawfulMonad m] {xs : Array α} {g : α → m β}
    {h : β → α} (hall : ∀ x ∈ xs, h <$> g x = (fun _ => x) <$> g x) :
    Array.map h <$> xs.mapM g = (fun _ => xs) <$> xs.mapM g := by
  rcases xs with ⟨xs⟩
  simp only [List.mem_toArray] at hall
  rw [Array.mapM_eq_mapM_toList]
  suffices hl : List.map h <$> xs.mapM g = (fun _ => xs) <$> xs.mapM g by
    simpa [Functor.map_map] using congrArg (List.toArray <$> ·) hl
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hall
    let ⟨hx, hxs⟩ := hall
    calc List.map h <$> List.mapM g (x :: xs)
        = (h <$> g x) >>= fun a => (a :: ·) <$> (List.map h <$> xs.mapM g) := by
          simp [List.mapM_cons, Functor.map_map]
      _ = ((fun _ => x) <$> g x) >>= fun a => (a :: ·) <$> ((fun _ => xs) <$> xs.mapM g) := by
          rw [hx, ih hxs]
      _ = _ := by simp [List.mapM_cons, Functor.map_map]

theorem map_map_mapM_of_forall_mem [Monad m] [LawfulMonad m] {xs : Array α} {g : α → m β}
    {h : β → α} (hall : ∀ x ∈ xs, h <$> g x = (fun _ => x) <$> g x) {F : Array α → γ} :
    (fun ys => F (ys.map h)) <$> xs.mapM g = (fun _ => F xs) <$> xs.mapM g := by
  rw [← Functor.map_map (Array.map h) F, map_mapM_of_forall_mem hall, Functor.map_map]

variable [Monad m] [LawfulMonad m]

public theorem Inline.ids_mapIdsM {f : α → m β} {x : Inline α} :
    Inline.ids <$> x.mapIdsM f = x.ids.mapM f := by
  fun_induction Inline.mapIdsM f x <;>
    simp only [Array.mapM_subtype, Array.unattach_attach, bind_pure_comp, map_bind,
      Functor.map_map, Inline.ids, List.mapM_cons, List.mapM_nil, map_pure]
  all_goals rw [← flatMap_mapM_of_forall_mem ‹∀ x ∈ _, _›]; simp [Functor.map_map]

public theorem Line.ids_mapIdsM {f : α → m β} {l : Line α} :
    Line.ids <$> l.mapIdsM f = l.ids.mapM f := by
  simp [Line.ids, Line.mapIdsM]

theorem item_ids_mapIdsM_of_forall_mem {f : α → m β} {i : Item α}
    (ih : ∀ b ∈ i.blocks, Block.ids <$> b.mapIdsM f = b.ids.mapM f) :
    (fun (x : Item β) => x.id :: x.blocks.toList.flatMap Block.ids) <$>
        (do let a ← f i.id; ItemOf.mk a <$> i.blocks.mapM (Block.mapIdsM f)) =
      (i.id :: i.blocks.toList.flatMap Block.ids).mapM f := by
  simp only [List.mapM_cons, ← flatMap_mapM_of_forall_mem ih]
  simp [Functor.map_map]

theorem descItem_ids_mapIdsM_of_forall_mem {f : α → m β} {i : DescItem α}
    (ih : ∀ b ∈ i.blocks, Block.ids <$> b.mapIdsM f = b.ids.mapM f) :
    (fun (x : DescItem β) =>
          x.id :: (x.term.toList.flatMap Inline.ids ++ x.blocks.toList.flatMap Block.ids)) <$>
        (do
          let a ← f i.id
          let t ← i.term.mapM (Inline.mapIdsM f)
          DescItemOf.mk a t <$> i.blocks.mapM (Block.mapIdsM f)) =
      (i.id :: (i.term.toList.flatMap Inline.ids ++ i.blocks.toList.flatMap Block.ids)).mapM f := by
  simp only [List.mapM_cons, List.mapM_append, ← flatMap_mapM_of_forall_mem ih,
    ← flatMap_mapM_of_forall_mem (fun x _ => Inline.ids_mapIdsM (x := x))]
  simp [Functor.map_map]

public theorem Block.ids_mapIdsM {f : α → m β} {b : Block α} :
    Block.ids <$> b.mapIdsM f = b.ids.mapM f := by
  fun_induction Block.mapIdsM f b <;>
    simp only [Array.mapM_subtype, Array.unattach_attach, bind_pure_comp, map_bind,
      Functor.map_map, Block.ids, List.mapM_cons, List.mapM_nil, map_pure]
  case case2 _ items ih | case3 _ items ih =>
    rw [← flatMap_mapM_of_forall_mem
      (fun x hx => item_ids_mapIdsM_of_forall_mem (ih x.id x.blocks hx))]
    simp [Functor.map_map]
  case case4 _ items ih =>
    rw [← flatMap_mapM_of_forall_mem
      (fun x hx => descItem_ids_mapIdsM_of_forall_mem (ih x.id x.term x.blocks hx))]
    simp [Functor.map_map]
  all_goals
    first
    | rw [← flatMap_mapM_of_forall_mem ‹∀ b ∈ _, _›]
    | rw [← flatMap_mapM_of_forall_mem (fun x _ => Inline.ids_mapIdsM (x := x))]
    | rw [← flatMap_mapM_of_forall_mem (fun x _ => Line.ids_mapIdsM (l := x))]
    | skip
    simp [Functor.map_map]

theorem Item.ids_mapIdsM {f : α → m β} {i : Item α} :
    Item.ids <$> Item.mapIdsM f i = i.ids.mapM f := by
  simp only [Item.ids, Item.mapIdsM, List.mapM_cons,
    ← flatMap_mapM_of_forall_mem (fun b _ => Block.ids_mapIdsM (b := b))]
  simp [Functor.map_map, Item.ids]

theorem DescItem.ids_mapIdsM {f : α → m β} {i : DescItem α} :
    DescItem.ids <$> DescItem.mapIdsM f i = i.ids.mapM f := by
  simp only [DescItem.ids, DescItem.mapIdsM, List.mapM_cons, List.mapM_append,
    ← flatMap_mapM_of_forall_mem (fun b _ => Block.ids_mapIdsM (b := b)),
    ← flatMap_mapM_of_forall_mem (fun x _ => Inline.ids_mapIdsM (x := x))]
  simp [Functor.map_map, DescItem.ids]

public theorem Part.ids_mapIdsM {f : α → m β} {p : Part α} :
    Part.ids <$> p.mapIdsM f = p.ids.mapM f := by
  fun_induction Part.mapIdsM f p with
  | case1 id title metadata blocks subParts ih =>
    simp only [Part.ids, List.mapM_cons, List.mapM_append, ← flatMap_mapM_of_forall_mem ih,
      ← flatMap_mapM_of_forall_mem (fun b _ => Block.ids_mapIdsM (b := b))]
    simp [Functor.map_map, Part.ids]

public theorem Node.ids_mapIdsM {f : α → m β} {n : Node α} :
    Node.ids <$> n.mapIdsM f = n.ids.mapM f := by
  cases n <;> simp [Node.mapIdsM, Node.ids, ← Part.ids_mapIdsM, ← Block.ids_mapIdsM,
    ← Item.ids_mapIdsM, ← DescItem.ids_mapIdsM, Functor.map_map]

/-! # Erasing Replaced Node IDs -/

theorem Inline.eraseIds_mapIdsM {f : Unit → m β} {x : Inline Unit} :
    (fun y => Id.run (y.mapIdsM fun _ => pure ())) <$> x.mapIdsM f =
      (fun _ => x) <$> x.mapIdsM f := by
  fun_induction Inline.mapIdsM f x <;>
    simp only [Array.mapM_subtype, Array.unattach_attach, bind_pure_comp, map_bind,
      Functor.map_map, Inline.mapIdsM, Id.run_map, Id.run_pure, pure_bind, Array.idRun_mapM]
  case case4 _ _ t ih => rw [map_map_mapM_of_forall_mem (F := (link () · t)) ih]
  all_goals first
    | rfl
    | rw [map_map_mapM_of_forall_mem ‹∀ x ∈ _, _›]

theorem item_eraseIds_mapIdsM_of_forall_mem {f : Unit → m β} {i : Item Unit}
    (ih : ∀ b ∈ i.blocks, (fun y => Id.run (y.mapIdsM fun _ => pure ())) <$> b.mapIdsM f =
      (fun _ => b) <$> b.mapIdsM f) :
    (fun (x : Item β) =>
          ({ id := (), blocks := x.blocks.map fun y => Id.run (y.mapIdsM fun _ => pure ()) } :
            Item Unit)) <$>
        (do let a ← f i.id; ItemOf.mk a <$> i.blocks.mapM (Block.mapIdsM f)) =
      (fun _ => i) <$> (do let a ← f i.id; ItemOf.mk a <$> i.blocks.mapM (Block.mapIdsM f)) := by
  simp only [map_bind, Functor.map_map]
  rw [map_map_mapM_of_forall_mem (F := ItemOf.mk ()) ih]

theorem descItem_eraseIds_mapIdsM_of_forall_mem {f : Unit → m β} {i : DescItem Unit}
    (ih : ∀ b ∈ i.blocks, (fun y => Id.run (y.mapIdsM fun _ => pure ())) <$> b.mapIdsM f =
      (fun _ => b) <$> b.mapIdsM f) :
    (fun (x : DescItem β) =>
          ({ id := (), term := x.term.map fun y => Id.run (y.mapIdsM fun _ => pure ()),
             blocks := x.blocks.map fun y => Id.run (y.mapIdsM fun _ => pure ()) } :
            DescItem Unit)) <$>
        (do
          let a ← f i.id
          let t ← i.term.mapM (fun x => Inline.mapIdsM f x)
          DescItemOf.mk a t <$> i.blocks.mapM (Block.mapIdsM f)) =
      (fun _ => i) <$>
        (do
          let a ← f i.id
          let t ← i.term.mapM (fun x => Inline.mapIdsM f x)
          DescItemOf.mk a t <$> i.blocks.mapM (Block.mapIdsM f)) := by
  simp only [map_bind, Functor.map_map]
  refine congrArg (f i.id >>= ·) (funext fun _ => ?_)
  let E := fun (y : Inline β) => Id.run (y.mapIdsM fun _ => pure ())
  let K := fun (t : Array (Inline Unit)) =>
    (fun (bs : Array (Block β)) => DescItemOf.mk () t
      (bs.map fun y => Id.run (y.mapIdsM fun _ => pure ()))) <$>
      i.blocks.mapM (Block.mapIdsM f)
  calc i.term.mapM (fun x => Inline.mapIdsM f x) >>= (fun t => K (t.map E))
      = (Array.map E <$> i.term.mapM (fun x => Inline.mapIdsM f x)) >>= K := by
        rw [bind_map_left]
    _ = ((fun _ => i.term) <$> i.term.mapM (fun x => Inline.mapIdsM f x)) >>= K := by
        rw [map_mapM_of_forall_mem (fun x _ => Inline.eraseIds_mapIdsM (x := x))]
    _ = _ := by
        rw [bind_map_left, map_map_mapM_of_forall_mem (F := DescItemOf.mk () i.term) ih]

theorem Block.eraseIds_mapIdsM {f : Unit → m β} {b : Block Unit} :
    (fun y => Id.run (y.mapIdsM fun _ => pure ())) <$> b.mapIdsM f =
      (fun _ => b) <$> b.mapIdsM f := by
  fun_induction Block.mapIdsM f b <;>
    simp only [Array.mapM_subtype, Array.unattach_attach, bind_pure_comp, map_bind,
      Functor.map_map, Block.mapIdsM, Line.mapIdsM, Id.run_map, Id.run_pure, Id.run_bind,
      pure_bind, Array.idRun_mapM]
  case case2 _ _ ih | case3 _ _ ih =>
    rw [map_map_mapM_of_forall_mem
      (fun x hx => item_eraseIds_mapIdsM_of_forall_mem (ih x.id x.blocks hx))]
  case case4 _ _ ih =>
    rw [map_map_mapM_of_forall_mem
      (fun x hx => descItem_eraseIds_mapIdsM_of_forall_mem (ih x.id x.term x.blocks hx))]
  case case7 _ name args _ =>
    rw [map_map_mapM_of_forall_mem (F := code () name args) (fun x _ => by simp)]
  all_goals first
    | rfl
    | rw [map_map_mapM_of_forall_mem ‹∀ x ∈ _, _›]
    | rw [map_map_mapM_of_forall_mem (fun x _ => Inline.eraseIds_mapIdsM (x := x))]

theorem Part.eraseIds_mapIdsM {f : Unit → m β} {p : Part Unit} :
    Part.eraseIds <$> p.mapIdsM f = (fun _ => p) <$> p.mapIdsM f := by
  fun_induction Part.mapIdsM f p with
  | case1 id title metadata blocks subParts ih =>
    simp only [Part.eraseIds, Part.mapIdsM, Array.mapM_subtype, Array.unattach_attach,
      bind_pure_comp, map_bind, Functor.map_map, Id.run_map, Id.run_bind, pure_bind,
      Array.idRun_mapM]
    refine congrArg (f id >>= ·) (funext fun _ => ?_)
    let E := fun (y : Block β) => Id.run (y.mapIdsM fun _ => pure ())
    let K := fun (bs : Array (Block Unit)) =>
      (fun (ps : Array (Part β)) => Part.mk () title metadata bs
        (ps.map fun y => Id.run (y.mapIdsM fun _ => pure ()))) <$>
        subParts.mapM (Part.mapIdsM f)
    calc blocks.mapM (fun x => Block.mapIdsM f x) >>= (fun bs => K (bs.map E))
        = (Array.map E <$> blocks.mapM (fun x => Block.mapIdsM f x)) >>= K := by
          rw [bind_map_left]
      _ = ((fun _ => blocks) <$> blocks.mapM (fun x => Block.mapIdsM f x)) >>= K := by
          rw [map_mapM_of_forall_mem (fun b _ => Block.eraseIds_mapIdsM (b := b))]
      _ = _ := by
          rw [bind_map_left, map_map_mapM_of_forall_mem (F := Part.mk () title metadata blocks)
            (h := fun (y : Part β) => Id.run (y.mapIdsM fun _ => (pure () : Id Unit))) ih]

/-! # Assigning Node IDs -/

theorem mapM_nextId_run {xs : List α} {n : NodeId} :
    (xs.mapM fun _ => nextId).run n = (List.range' n xs.length, n + xs.length) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have hnext : nextId.run n = (n, n + 1) := rfl
    simp only [List.mapM_cons, bind_pure_comp, StateT.run_bind, StateT.run_map, hnext, ih]
    exact Prod.ext rfl (show n + 1 + xs.length = _ by grind)

/--
Assigning node IDs to a part, starting from {name}`n`, gives its nodes the consecutive node IDs from
{name}`n` on, in document order.
-/
@[simp]
public theorem Part.ids_assignIds {d : Part Unit} {n : NodeId} :
    (d.assignIds.run' n).ids = List.range' n d.ids.length := by
  have h := congrArg (fun x => Id.run (x.run n)) (Part.ids_mapIdsM (f := fun _ => nextId) (p := d))
  simp only [StateT.run_map, Id.run_map, mapM_nextId_run] at h
  exact congrArg Prod.fst h

@[simp]
public theorem Part.assignIds_run_snd {d : Part Unit} {n : NodeId} :
    (d.assignIds.run n).2 = n + d.ids.length := by
  have h := congrArg (fun x => Id.run (x.run n)) (Part.ids_mapIdsM (f := fun _ => nextId) (p := d))
  simp only [StateT.run_map, Id.run_map, mapM_nextId_run] at h
  exact congrArg Prod.snd h

/-- Erasing the node IDs that were assigned to a part gives back the part. -/
@[simp]
public theorem Part.eraseIds_assignIds {d : Part Unit} {n : NodeId} :
    (d.assignIds.run' n).eraseIds = d := by
  have h := congrArg (fun x => Id.run (x.run' n))
    (Part.eraseIds_mapIdsM (f := fun _ => nextId) (p := d))
  simp only [StateT.run'_eq, StateT.run_map, Id.run_map, Functor.map_map] at h
  exact h

end VersoGen.Doc.SurfaceDoc
