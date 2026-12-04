/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.WP

set_option doc.verso true

/-!
Facts about Lean's {name}`Option` that Lean doesn't provide, with the specifications that let
{tactic}`vcgen` verify programs in {name}`Option`.
-/

namespace VersoGen

open Lean.Order Std.WP

public theorem of_guard_eq_some {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  simp_all [guard]

namespace Option

@[spec]
public theorem some_spec {a : α} {Q : α → Prop} {E : Unit → Prop} : ⦃Q a⦄ (some a) ⦃Q; E⦄ :=
  ⟨by simp [Option.wp_apply_eq]⟩

@[spec]
public theorem none_spec {Q : α → Prop} {E : Unit → Prop} : ⦃E ()⦄ (none : Option α) ⦃Q; E⦄ :=
  ⟨by simp [Option.wp_apply_eq]⟩

@[spec]
public theorem failure_spec {Q : α → Prop} {E : Unit → Prop} :
    ⦃E ()⦄ (failure : Option α) ⦃Q; E⦄ :=
  ⟨by simp [Option.wp_apply_eq, failure]⟩

@[spec]
public theorem guard_spec {p : Prop} [Decidable p] {Q : Unit → Prop} {E : Unit → Prop} :
    ⦃(p → Q ()) ∧ (¬p → E ())⦄ (guard p : Option Unit) ⦃Q; E⦄ :=
  ⟨by by_cases hp : p <;> simp [Option.wp_apply_eq, guard, hp, failure]⟩

public theorem triple_self {x : Option α} {Q : α → Prop} {E : Unit → Prop} :
    ⦃(∀ a, x = some a → Q a) ∧ (x = none → E ())⦄ x ⦃Q; E⦄ :=
  ⟨by cases h : x <;> simp_all [Option.wp_apply_eq]⟩

@[spec]
public theorem getElem?_spec [GetElem? coll idx elem valid] {xs : coll} {i : idx}
    {Q : elem → Prop} {E : Unit → Prop} :
    ⦃(∀ a, xs[i]? = some a → Q a) ∧ (xs[i]? = none → E ())⦄ xs[i]? ⦃Q; E⦄ :=
  triple_self

@[spec]
public theorem map_spec {x : Option α} {f : α → β} {Q : β → Prop} {E : Unit → Prop} :
    ⦃(∀ a, x = some a → Q (f a)) ∧ (x = none → E ())⦄ x.map f ⦃Q; E⦄ :=
  ⟨by cases x <;> simp_all [Option.wp_apply_eq]⟩

@[elab_as_elim]
public theorem of_eq_some_of_triple {P : α → Prop} {x : Option α} {a : α} (h : x = some a)
    (hx : ⦃True⦄ x ⦃P; ⊤⦄) : P a := by
  subst h
  simpa [Option.wp_apply_eq] using hx.le_wp trivial

public theorem exists_eq_some_of_triple {x : Option α} {P : α → Prop} (hx : ⦃True⦄ x ⦃P⦄) :
    ∃ a, x = some a ∧ P a := by
  have := hx.le_wp trivial
  cases x <;> simp_all [Option.wp_apply_eq] <;> trivial

end Option

end VersoGen
