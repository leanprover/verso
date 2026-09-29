/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

set_option doc.verso true

/-!
Preprocessing lemmas for well-founded recursion through higher-order functions of Lean's library.
Each pair has the form of Lean's own pairs for {name}`Array.map`: the first lemma attaches the
membership proofs, and the second passes them to the function argument.
-/

namespace VersoGen.WfPreprocess

/-- Attaches membership proofs to an array that {name}`Array.mapIdx` traverses. -/
@[wf_preprocess] public theorem mapIdx_wfParam {xs : Array α} {f : Nat → α → β} :
    (wfParam xs).mapIdx f = xs.attach.unattach.mapIdx f := by
  simp [wfParam]

/-- Passes the membership proofs of an array to the function argument of {name}`Array.mapIdx`. -/
@[wf_preprocess] public theorem mapIdx_unattach {P : α → Prop} {xs : Array (Subtype P)}
    {f : Nat → α → β} :
    xs.unattach.mapIdx f = xs.mapIdx fun i ⟨x, h⟩ =>
      binderNameHint i f <| binderNameHint x (f i) <| binderNameHint h () <| f i (wfParam x) := by
  apply Array.ext <;> simp [wfParam]
