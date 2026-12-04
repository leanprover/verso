/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Doc.Elab.Incremental
import all Verso.Doc.Elab.Incremental

set_option doc.verso true

namespace Verso.Doc.Elab.Incremental

/-!
Lemmas about {name}`agreeingPrefix`: it is at most the size of both arrays, the children before it
agree, and the children at it, when both exist, don't.
-/

@[local grind! .]
theorem agreeingPrefix_go_le_old (agree : α → β → Bool) (old : Array α) (new : Array β) (i : Nat)
    (h : i ≤ old.size) : agreeingPrefix.go agree old new i ≤ old.size := by
  fun_induction agreeingPrefix.go agree old new i <;> grind

@[local grind! .]
theorem agreeingPrefix_go_le_new (agree : α → β → Bool) (old : Array α) (new : Array β) (i : Nat)
    (h : i ≤ new.size) : agreeingPrefix.go agree old new i ≤ new.size := by
  fun_induction agreeingPrefix.go agree old new i <;> grind

theorem agreeingPrefix_go_agree (agree : α → β → Bool) (old : Array α) (new : Array β) (i j : Nat)
    (hij : i ≤ j) (hj : j < agreeingPrefix.go agree old new i) (ho : j < old.size)
    (hn : j < new.size) : agree old[j] new[j] := by
  fun_induction agreeingPrefix.go agree old new i <;> grind

local grind_pattern agreeingPrefix_go_agree => agreeingPrefix.go agree old new i, old[j]

@[local grind! .]
theorem agreeingPrefix_go_disagree (agree : α → β → Bool) (old : Array α) (new : Array β)
    (i : Nat) (ho : agreeingPrefix.go agree old new i < old.size)
    (hn : agreeingPrefix.go agree old new i < new.size) :
    agree old[agreeingPrefix.go agree old new i] new[agreeingPrefix.go agree old new i] = false := by
  fun_induction agreeingPrefix.go agree old new i <;> grind

/-- The prefix that {name}`agreeingPrefix` measures is no longer than the old children. -/
@[simp, grind! .]
public theorem agreeingPrefix_le_old (agree : α → β → Bool) (old : Array α) (new : Array β) :
    agreeingPrefix agree old new ≤ old.size := by
  grind [agreeingPrefix]

/-- The prefix that {name}`agreeingPrefix` measures is no longer than the new children. -/
@[simp, grind! .]
public theorem agreeingPrefix_le_new (agree : α → β → Bool) (old : Array α) (new : Array β) :
    agreeingPrefix agree old new ≤ new.size := by
  grind [agreeingPrefix]

/--
Every new child in the prefix that {name}`agreeingPrefix` measures agrees with the old child at its
position.
-/
public theorem agree_of_lt_agreeingPrefix (agree : α → β → Bool) (old : Array α) (new : Array β)
    (j : Nat) (hj : j < agreeingPrefix agree old new) :
    agree (old[j]'(by grind)) (new[j]'(by grind)) := by
  grind [agreeingPrefix]

grind_pattern agree_of_lt_agreeingPrefix => agreeingPrefix agree old new, old[j]

/--
The prefix is the longest on which the children agree: the first child after it disagrees with the
old child at its position, when both exist.
-/
@[grind! .]
public theorem agreeingPrefix_disagree (agree : α → β → Bool) (old : Array α) (new : Array β)
    (ho : agreeingPrefix agree old new < old.size) (hn : agreeingPrefix agree old new < new.size) :
    agree old[agreeingPrefix agree old new] new[agreeingPrefix agree old new] = false := by
  grind [agreeingPrefix]
