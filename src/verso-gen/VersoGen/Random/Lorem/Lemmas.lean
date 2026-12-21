/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Random.Lorem
import all VersoGen.Random.Lorem
public import VersoGen.Plausible.Lemmas
public import Std.WP

set_option doc.verso true

namespace VersoGen.Random

open Lean.Order Std.WP Plausible

public theorem loremGen_spec {α : Type} (x : LoremGen α)
    (Q : α → LoremState → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ _ => ∀ a l g r, Q a l g r⦄ x ⦃Q; ⊤⦄ :=
  ⟨fun l g r h => by
    rw [StateT.wp_apply_eq]
    exact wp_gen_of_forall _ _ g r fun (a : α × LoremState) g r => h a.1 a.2 g r⟩

@[spec]
public theorem withIds_spec {α : Type} {assign : StateM Nat α}
    (Q : α → LoremState → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ _ => ∀ a l g r, Q a l g r⦄ LoremGen.withIds assign ⦃Q; ⊤⦄ :=
  loremGen_spec _ Q

@[spec]
public theorem ofStateFn_spec {α : Type} {f : LoremState × StdGen → α × LoremState × StdGen}
    (Q : α → LoremState → ULift StdGen → ULift Nat → Prop) :
    ⦃fun l g r => ∀ a l' g', f (l, g.down) = (a, l', g') → Q a l' ⟨g'⟩ r⦄
      LoremGen.ofStateFn f ⦃Q; ⊤⦄ :=
  ⟨fun l g r h => by
    rw [StateT.wp_apply_eq, wp_gen_apply]
    exact h _ _ _ rfl⟩

public theorem triple_run' {α : Type} {x : LoremGen α} {P : α → Prop}
    (h : ⦃fun _ _ _ => True⦄ x ⦃fun a _ _ _ => P a; ⊤⦄) (l : LoremState) :
    ⦃⌜True⌝⦄ x.run' l ⦃fun a => ⌜P a⌝; ⊤⦄ :=
  ⟨fun g r _ => by
    apply MonadicWP.wp_le_wp_map (m := Gen) Prod.fst (x.run l) (fun a => ⌜P a⌝) ⊤
    simpa using h.le_wp l g r trivial⟩

public theorem runFrom_of_triple {α : Type} {x : LoremGen α} {P : α → Prop}
    (h : ⦃fun _ _ _ => True⦄ x ⦃fun a _ _ _ => P a; ⊤⦄) {s : LoremState × StdGen}
    {a : α} {s' : LoremState × StdGen} (hrun : x.runFrom s = .ok (a, s')) : P a := by
  have hwp := h.le_wp s.1 ⟨s.2⟩ ⟨0⟩ trivial
  rw [StateT.wp_apply_eq] at hwp
  simp only [LoremGen.runFrom] at hrun
  split at hrun <;> grind [of_wp_of_run_eq_ok]
