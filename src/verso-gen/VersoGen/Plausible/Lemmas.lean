/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Plausible.Gen
public import Std.WP
import all Plausible.Random
import all Plausible.Gen

set_option doc.verso true

/-!
Facts about Plausible's generators and random computations that Plausible doesn't provide.
-/

namespace VersoGen.Random

open Lean.Order Std.WP Plausible

@[grind =]
public theorem whileInvariant_mk_apply_gen {α : Type}
    {inv : Bool → α → ULift StdGen → ULift Nat → Prop} {exit : Bool} {a : α} {s : ULift StdGen}
    {r : ULift Nat} :
    WhileInvariant.mk inv exit a s r = inv exit a s r :=
  rfl

public theorem wp_gen_apply {α : Type} (x : Gen α) (Q : α → ULift StdGen → ULift Nat → Prop)
    (E : GenError → Prop) (s : ULift StdGen) (r : ULift Nat) :
    wp x Q E s r = pushExcept (fun a => Q a.1 a.2 r) E ((StateT.run x s).run r) := by
  simp only [StateT.wp_apply_eq, ReaderT.wp_apply_eq, Except.wp_apply_eq]

public theorem of_wp_of_run_eq_ok {α : Type} {x : Gen α}
    {Q : α → ULift StdGen → ULift Nat → Prop} {E : GenError → Prop} {s s' : ULift StdGen}
    {r : ULift Nat} {a : α} (hwp : wp x Q E s r) (hrun : (StateT.run x s).run r = .ok (a, s')) :
    Q a s' r := by
  rwa [wp_gen_apply, hrun, pushExcept_ok] at hwp

public theorem of_wp_of_run_eq_error {α : Type} {x : Gen α}
    {Q : α → ULift StdGen → ULift Nat → Prop} {E : GenError → Prop} {s : ULift StdGen}
    {r : ULift Nat} {e : GenError} (hwp : wp x Q E s r) (hrun : (StateT.run x s).run r = .error e) :
    E e := by
  rwa [wp_gen_apply, hrun, pushExcept_error] at hwp

public theorem wp_gen_of_forall {α : Type} (x : Gen α) (Q : α → ULift StdGen → ULift Nat → Prop)
    (s : ULift StdGen) (r : ULift Nat) (h : ∀ a s r, Q a s r) : wp x Q ⊤ s r := by
  rw [wp_gen_apply]
  cases (StateT.run x s).run r <;> simp [pushExcept_ok, pushExcept_error, h]

theorem run_elements_eq_ok {α : Type} {xs : List α} {pos : 0 < xs.length} (s : ULift StdGen)
    (r : ULift Nat) : ∃ a ∈ xs, ∃ s', (StateT.run (Gen.elements xs pos) s).run r = .ok (a, s') := by
  refine ⟨_, ?_, _, rfl⟩
  exact List.getElem_mem _

theorem run_choose_eq_ok {lo hi : Nat} {h : lo ≤ hi} (s : ULift StdGen) (r : ULift Nat) :
    ∃ a s', (StateT.run (Gen.choose Nat lo hi h) s).run r = .ok (a, s') :=
  ⟨_, _, rfl⟩

@[spec]
public theorem elements_spec_of_ok {α : Type} {xs : List α} {pos : 0 < xs.length}
    (Q : α → ULift StdGen → ULift Nat → Prop) (E : GenError → Prop) :
    ⦃fun _ _ => ∀ a ∈ xs, ∀ s r, Q a s r⦄ Gen.elements xs pos ⦃Q; E⦄ := by
  refine ⟨fun s r hQ => ?_⟩
  let ⟨a, ha, s', hrun⟩ := run_elements_eq_ok (pos := pos) s r
  rw [wp_gen_apply, hrun, pushExcept_ok]
  exact hQ a ha s' r

@[spec]
public theorem choose_spec_of_ok {lo hi : Nat} {h : lo ≤ hi}
    (Q : {a // lo ≤ a ∧ a ≤ hi} → ULift StdGen → ULift Nat → Prop)
    (E : GenError → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ Gen.choose Nat lo hi h ⦃Q; E⦄ := by
  refine ⟨fun s r hQ => ?_⟩
  let ⟨a, s', hrun⟩ := run_choose_eq_ok (h := h) s r
  rw [wp_gen_apply, hrun, pushExcept_ok]
  exact hQ a s' r

@[spec]
public theorem oneOfWithDefault_spec {α : Type} {d : Gen α} {gs : List (Gen α)}
    (Q : α → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ Gen.oneOfWithDefault d gs ⦃Q; ⊤⦄ :=
  ⟨fun s r h => wp_gen_of_forall _ Q s r h⟩

@[spec]
public theorem permutationOf_spec {α : Type} {xs : List α}
    (Q : {ys // xs.Perm ys} → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ Gen.permutationOf xs ⦃Q; ⊤⦄ :=
  ⟨fun s r h => wp_gen_of_forall _ Q s r h⟩

/--
The specification of a {name}`Gen` program lifted into {name}`Gen` by {name}`monadLift`, which
elaboration inserts in {lit}`pickEdit`.
-/
@[spec]
public theorem monadLift_gen_spec {α : Type} (x : Gen α)
    (Q : α → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ (monadLift x : Gen α) ⦃Q; ⊤⦄ :=
  ⟨fun s r h => wp_gen_of_forall _ Q s r h⟩

public theorem runRandWith_eq {m : Type → Type} [Monad m] {α : Type} {seed : Nat} {cmd : RandT m α} :
    runRandWith seed cmd = cmd.run (ULift.up <| mkStdGen seed) >>= fun p => pure p.1 := by
  simp only [runRandWith]
