/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Random.Basic
import all VersoGen.Random.Basic
import VersoGen.Plausible.Lemmas
public import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Random

open Lean.Order Std.WP Plausible

/-- A chance of 0 percent gives false. -/
@[spec]
public theorem chance_spec {percent : Nat} (Q : Bool → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ b s n, (percent = 0 → b = false) → Q b s n⦄ chance percent ⦃Q; ⊤⦄ := by
  vcgen [chance] with finish

theorem runWithSeed_eq_of_run_eq_ok [Inhabited α] {g : Gen α} {seed : Nat} {a : α}
    {s : ULift StdGen} (h : (StateT.run g ⟨mkStdGen seed⟩).run ⟨0⟩ = .ok (a, s)) :
    runWithSeed g seed = a := by
  simp only [runWithSeed, runRandWith_eq, ReaderT.run_bind, h]
  rfl

theorem runWithSeed_eq_of_run_eq_error [Inhabited α] {g : Gen α} {seed : Nat} {e : GenError}
    (h : (StateT.run g ⟨mkStdGen seed⟩).run ⟨0⟩ = .error e) :
    runWithSeed g seed = default := by
  simp only [runWithSeed, runRandWith_eq, ReaderT.run_bind, h]
  rfl

public theorem runWithSeed_of_triple [Inhabited α] {g : Gen α} {P : α → Prop} {seed : Nat}
    (hdefault : P default) (h : ⦃⌜True⌝⦄ g ⦃fun a => ⌜P a⌝; ⊤⦄) : P (runWithSeed g seed) := by
  have hwp := h.le_wp ⟨mkStdGen seed⟩ ⟨0⟩ (by simp)
  cases hrun : (StateT.run g ⟨mkStdGen seed⟩).run ⟨0⟩ <;>
    grind [runWithSeed_eq_of_run_eq_ok, runWithSeed_eq_of_run_eq_error, of_wp_of_run_eq_ok]

public theorem runWithSeed_of_triple_of_ok [Inhabited α] {g : Gen α} {P : α → Prop} {seed : Nat}
    (h : ⦃⌜True⌝⦄ g ⦃fun a => ⌜P a⌝; ⊥⦄) : P (runWithSeed g seed) := by
  have hwp := h.le_wp ⟨mkStdGen seed⟩ ⟨0⟩ (by simp)
  cases hrun : (StateT.run g ⟨mkStdGen seed⟩).run ⟨0⟩ <;>
    grind [runWithSeed_eq_of_run_eq_ok, of_wp_of_run_eq_ok, of_wp_of_run_eq_error]
