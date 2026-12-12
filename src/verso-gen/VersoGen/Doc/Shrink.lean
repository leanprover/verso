/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Plausible.Shrinkable
public import VersoGen.Doc.Basic

set_option doc.verso true

namespace VersoGen.Doc

open SurfaceDoc Plausible

attribute [local grind →] Array.sizeOf_lt_of_mem
attribute [local grind! .] ItemOf.sizeOf_blocks_lt DescItemOf.sizeOf_blocks_lt

/--
The arrays that an array shrinks to: one element removed, or one element replaced by a result of
{name}`shrinkElem` for it.
-/
def shrinkArrayAttach (xs : Array α) (shrinkElem : (x : α) → x ∈ xs → List α) :
    List (Array α) := Id.run do
  let mut out := #[]
  for h : i in 0...xs.size do
    out := out.push (xs.eraseIdx i)
    for y in shrinkElem xs[i] (Array.getElem_mem _) do
      out := out.push (xs.set i y)
  return out.toList

public def shrinkArray (shrinkElem : α → List α) (xs : Array α) : List (Array α) :=
  shrinkArrayAttach xs fun x _ => shrinkElem x

/-- With the next lemma, lets functions that recurse through {name}`shrinkArray` terminate. -/
@[wf_preprocess] theorem shrinkArray_wfParam {xs : Array α} {f : α → List α} :
    shrinkArray f (wfParam xs) = shrinkArray f xs.attach.unattach := by
  simp [wfParam]

@[wf_preprocess] theorem shrinkArray_unattach {xs : Array α} {f : α → List α} :
    shrinkArray f xs.attach.unattach = shrinkArrayAttach xs fun x h =>
      binderNameHint x f <| binderNameHint h () <| f (wfParam x) := by
  simp only [shrinkArray, wfParam, binderNameHint]
  rw [Array.unattach_attach]

public def shrinkInline (inl : Inline ι) : List (Inline ι) :=
  match inl with
  | .emph id c => c.toList ++ (shrinkArray shrinkInline c).map (.emph id)
  | .bold id c => c.toList ++ (shrinkArray shrinkInline c).map (.bold id)
  | .link id c t => c.toList ++ (shrinkArray shrinkInline c).map (.link id · t)
  | .role id name args c => c.toList ++ (shrinkArray shrinkInline c).map (.role id name args)
  | _ => []
termination_by inl

public instance : Shrinkable (Inline ι) := ⟨shrinkInline⟩

public def shrinkBlock (b : Block ι) : List (Block ι) :=
  b.innerBlocks.toList ++
  match b with
  | .para id c =>
    shrinkArray shrinkInline c |>.filterMap fun c =>
      if c.isEmpty then none else some (.para id c)
  | .ul id items =>
    shrinkArray (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · })) items
      |>.map (.ul id)
  | .ol id items =>
    shrinkArray (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · })) items
      |>.map (.ol id)
  | .dl id items =>
    shrinkArray (fun i => (shrinkArray shrinkBlock i.blocks).map ({ i with blocks := · })) items
      |>.map (.dl id)
  | .blockquote id bs => shrinkArray shrinkBlock bs |>.map (.blockquote id)
  | .directive id name args bs => shrinkArray shrinkBlock bs |>.map (.directive id name args)
  | .code id name args lines => shrinkArray (fun _ => []) lines |>.map (.code id name args)
  | .footnoteDef id label c => shrinkArray shrinkInline c |>.map (.footnoteDef id label)
  | .linkDef id label url =>
    let params := Shrinkable.shrink label |>.flatMap (fun lbl =>
      Shrinkable.shrink url |>.map (lbl, ·))
    params.map fun (lbl, u) => .linkDef id lbl u
  | _ => []
termination_by b
decreasing_by all_goals grind

public instance : Shrinkable (Block ι) := ⟨shrinkBlock⟩

public def shrinkPart (p : Part ι) : List (Part ι) :=
  p.subParts.toList ++
  (shrinkArray shrinkBlock p.blocks).map ({ p with blocks := · }) ++
  (shrinkArray shrinkPart p.subParts).map ({ p with subParts := · })
termination_by p
decreasing_by cases p; grind

public instance : Shrinkable (Part ι) := ⟨shrinkPart⟩

public def shrinkNode : Node ι → List (Node ι)
  | .part p => (shrinkPart p).map .part
  | .block b => (shrinkBlock b).map .block
  | .item i => (shrinkArray shrinkBlock i.blocks).map fun bs => .item { i with blocks := bs }
  | .descItem i =>
    (shrinkArray shrinkBlock i.blocks).map fun bs => .descItem { i with blocks := bs }

public instance : Shrinkable (Node ι) := ⟨shrinkNode⟩
