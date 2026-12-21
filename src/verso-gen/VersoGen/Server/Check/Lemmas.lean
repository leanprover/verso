/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Server.Check
import all VersoGen.Server.Check
public import VersoGen.Random.Basic.Lemmas
import VersoGen.Plausible.Lemmas

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Server

open Lean Lean.Order Std.WP Plausible VersoGen.Random


@[spec]
theorem indexFrom_spec {lo size : Nat} {h : lo < size}
    (Q : Fin size → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ indexFrom lo size h ⦃Q; ⊤⦄ :=
  ⟨fun s r h => wp_gen_of_forall _ Q s r h⟩

@[spec]
theorem wordStarts_spec {fileMap : FileMap} {lines : Array String.Slice} {first count : Nat} :
    ⦃⌜True⌝⦄ wordStarts fileMap lines first count
      ⦃fun out => ⌜out.size ≤ count ∧ (lines.size ≤ first → out = #[])⌝; ⊤⦄ := by
  vcgen [wordStarts] invariants
  · WhileInvariant.mk fun _ b => ⌜b.1.size ≤ count ∧ (lines.size ≤ first → b.1 = #[])⌝
  · Variant.ofMeasure fun (b : Array Lsp.Position × Nat) => 10 * count - b.2
  · fun _ _ _ => ⊤
  with finish

/-- Choosing the starts of words with any seed gives at most {name}`count` positions. -/
public theorem size_runWithSeed_wordStarts_le {fileMap : FileMap} {lines : Array String.Slice}
    {first count seed : Nat} :
    (runWithSeed (wordStarts fileMap lines first count) seed).size ≤ count :=
  (runWithSeed_of_triple ⟨Nat.zero_le _, fun _ => rfl⟩ wordStarts_spec).1
