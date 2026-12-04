/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.WP

set_option doc.verso true

/-!
Facts about Lean's {name}`Except` that Lean doesn't provide, with the specifications that let
{tactic}`vcgen` verify programs in {name}`Except`.
-/

namespace VersoGen.Except

open Lean.Order Std.WP

public theorem triple_self {x : Except ε α} {Q : α → Prop} {E : ε → Prop} :
    ⦃(∀ a, x = .ok a → Q a) ∧ (∀ e, x = .error e → E e)⦄ x ⦃Q; E⦄ :=
  ⟨by cases h : x <;> simp_all [Except.wp_apply_eq]⟩

/-- Lets {tactic}`vcgen` discharge a panic that isn't reached. -/
@[spec]
public theorem panic_spec {inst : Inhabited (Except ε α)} {mod decl msg : String}
    {line col : Nat} {Q : α → Prop} {E : ε → Prop} :
    ⦃False⦄ @panicWithPosWithDecl _ inst mod decl line col msg ⦃Q; E⦄ :=
  ⟨fun hf => hf.elim⟩

public theorem exists_map_eq_ok_iff {f : α → β} {x : Except ε α} :
    (∃ r, f <$> x = .ok r) ↔ ∃ r, x = .ok r := by
  cases x <;> simp [Functor.map, Except.map]

@[elab_as_elim]
public theorem of_eq_ok_of_triple {P : α → Prop} {x : Except ε α} {a : α} (h : x = .ok a)
    (hx : ⦃True⦄ x ⦃P; ⊤⦄) : P a := by
  subst h
  simpa [Except.wp_apply_eq] using hx.le_wp trivial

public theorem exists_eq_ok_of_triple {x : Except ε α} {P : α → Prop} (hx : ⦃True⦄ x ⦃P⦄) :
    ∃ a, x = .ok a ∧ P a := by
  have := hx.le_wp trivial
  cases x <;> simp_all [Except.wp_apply_eq] <;> trivial

end VersoGen.Except
