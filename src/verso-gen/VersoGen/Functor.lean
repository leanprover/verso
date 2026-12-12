/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

set_option doc.verso true

/-!
Facts about Lean's {name}`Functor` that Lean doesn't provide.
-/

namespace VersoGen

public theorem discard_map {f : Type u → Type v} [Functor f] [LawfulFunctor f] {α β : Type u}
    (x : f α) (g : α → β) : Functor.discard (g <$> x) = Functor.discard x := by
  simp [Functor.discard, map_const]
