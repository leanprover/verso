/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Run
import all VersoGen.Fuzz.Run
import all VersoGen.Random.Basic
import VersoGen.Random.Basic.Lemmas
import VersoGen.Plausible.Lemmas
import all VersoGen.Edit.Script.Lemmas
import all VersoGen.Edit.Script
import VersoGen.Edit.Pass.Lemmas
public import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Fuzz

open Lean Lean.Order Std.WP Plausible VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre
  VersoGen.Random

/--
The number {name}`a` is in the range {name}`r`, or it is the range's lower end when the range is
empty.
-/
public def InRange (r : Std.Rcc Nat) (a : Nat) : Prop :=
  r.lower ≤ a ∧ a ≤ Nat.max r.lower r.upper

public theorem mem_of_inRange {r : Std.Rcc Nat} {a : Nat} (h : InRange r a)
    (hr : r.lower ≤ r.upper) : a ∈ r := by
  grind [InRange, Std.Rcc.mem_iff]

/--
The parameters {name}`params` and the number of edits wanted {name}`edits` are in the ranges of
{name}`g` and of the size {name}`size`, and the reorder chance is that of {name}`g`.
-/
public def ParamsInRanges (g : GenConfig) (size : SizeEntry) (params : Params) (edits : Nat) :
    Prop :=
  InRange size.topLevelBlocks params.sizes.topLevelBlocks ∧ InRange size.parts params.sizes.parts ∧
    InRange g.directiveDepth params.directiveDepth ∧
    InRange g.codeBlockChance params.codeBlockChance ∧
    InRange g.proofWeight params.proofWeight ∧ params.reorderChance = g.reorderChance ∧
    InRange size.edits edits

/-- A size of a mix of sizes with weights is one of the mix's sizes. -/
@[grind →]
public theorem SizeEntry.mem_of_mem_weighted {sizes : List (SizeEntry × Nat)} {e : SizeEntry}
    (h : e ∈ SizeEntry.weighted sizes) : e ∈ sizes.map (·.1) := by
  simp only [SizeEntry.weighted, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨⟨e', w⟩, hmem, -, rfl⟩ := h
  exact List.mem_map_of_mem hmem

attribute [local grind unfold] InRange

@[spec]
theorem randIn_spec {r : Std.Rcc Nat} (Q : Nat → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s n, InRange r a → Q a s n⦄ randIn r ⦃Q; ⊤⦄ := by
  vcgen [randIn] with finish

@[spec]
theorem randSeed_spec (Q : Nat → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s n, Q a s n⦄ randSeed ⦃Q; ⊤⦄ :=
  ⟨fun s n h => wp_gen_of_forall _ Q s n h⟩

/-- The choices {name}`c` fit the configuration {name}`g`. -/
structure ChoicesIn (g : GenConfig) (c : Choices) : Prop where
  profile_mem : c.profile ∈ g.profiles
  size_mem : c.size ∈ g.sizes.map (·.1)
  delay_mem : c.delay ∈ g.delays
  paramsInRanges : ParamsInRanges g c.size c.params c.edits

/-- The generated script {name}`s` fits the genre profile {name}`p` and the choices {name}`c`. -/
def GeneratedFrom (p : GenreProfile) (c : Choices) (s : GeneratedScript) : Prop :=
  (replayDoc s.script.base s.script.recorded).isSome ∧ s.script.edits.size ≤ c.edits ∧
    ((profile? s.script.profile).isSome →
      s.script.profile = p.name ∧ ∃ sd, s.script.provenance = .generated c.params sd c.edits)

@[local grind .]
theorem generatedFrom_generateScript {p : GenreProfile} {c : Choices} (seed : Nat) :
    GeneratedFrom p c (generateScript p c.params seed c.edits c.strategies) := by
  grind [GeneratedFrom, generateScript_replays_and_provenance]

attribute [local grind unfold] ParamsInRanges
attribute [local grind ←] ChoicesIn.mk
attribute [local grind cases] ChoicesIn

/--
Each fuzz run given by {name}`Run.ofSeed` comes from choices that satisfy {name}`ChoicesIn` and a
generated script that satisfies {name}`GeneratedFrom` for them.
-/
theorem exists_of_ofSeed_eq_ok {g : GenConfig} {seed : Nat} {config : Run.Config} {run : Run}
    {o : OutOfFuel} (h : Run.ofSeed g seed config = .ok (run, o)) :
    ∃ c p s, ChoicesIn g c ∧ profile? c.profile = some p ∧ GeneratedFrom p c s ∧
      run.seed? = some seed ∧ run.delay = c.delay ∧ run.config = config.forSize c.size ∧
      run.script = s.script := by
  simp only [Run.ofSeed] at h
  generalize hc : Choices.ofSeed g seed = c at h
  have hchoices : profile? c.profile = none ∨ ChoicesIn g c := by
    rw [← hc, Choices.ofSeed]
    apply runWithSeed_of_triple
      (P := fun (c : Choices) => profile? c.profile = none ∨ ChoicesIn g c) (.inl profile?_empty)
    vcgen with finish
  split at h
  · next p hp =>
    generalize hs : (Id.run _ : GeneratedScript) = s at h
    have hgen : GeneratedFrom p c s := by
      apply Id.of_run_eq_wp hs (GeneratedFrom p c)
      vcgen invariants
      · fun _ _ (r?, _) => ∀ r, r? = some r → GeneratedFrom p c r
      with finish
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨c, p, s, hchoices.resolve_left (by simp [hp]), hp, hgen, rfl, rfl, rfl, rfl⟩
  · cases h

/--
A fuzz run generated from a seed records the seed and has one of the generator's delays. It has one
of the generator's sizes, with the given configuration for that size and at most the largest number
of edits wanted of that size.
-/
public theorem Run.fields_ofSeed {g : GenConfig} {seed : Nat} {config : Run.Config} {run : Run}
    {o : OutOfFuel} (h : Run.ofSeed g seed config = .ok (run, o)) :
    run.seed? = some seed ∧ run.delay ∈ g.delays ∧
      ∃ size ∈ g.sizes.map (·.1), run.config = config.forSize size ∧
        run.script.edits.size ≤ Nat.max size.edits.lower size.edits.upper := by
  obtain ⟨c, p, s, hc, -, hgen, hseed, hdelay, hconfig, hscript⟩ := exists_of_ofSeed_eq_ok h
  have hwanted := hc.paramsInRanges.2.2.2.2.2.2.2
  have hsize := hgen.2.1
  exact ⟨hseed, hdelay ▸ hc.delay_mem, c.size, hc.size_mem, hconfig, by rw [hscript]; omega⟩

/-- The surface documents after each edit of a fuzz run generated from a seed can be computed. -/
public theorem Run.editedDocs_ofSeed {g : GenConfig} {seed : Nat} {config : Run.Config} {run : Run}
    {o : OutOfFuel} (h : Run.ofSeed g seed config = .ok (run, o)) :
    ∃ docs, run.script.editedDocs = .ok docs := by
  obtain ⟨c, p, s, -, -, hgen, -, -, -, hscript⟩ := exists_of_ofSeed_eq_ok h
  apply EditScript.editedDocs_ok
  rw [hscript]
  exact hgen.1

/--
When the genre profile of a fuzz run generated from a seed is known, it is one of the generator's
genre profiles, and the edit script was generated with parameters and a number of edits wanted in
the ranges of the generator and of one of its sizes.
-/
public theorem Run.params_ofSeed {g : GenConfig} {seed : Nat} {config : Run.Config} {run : Run}
    {o : OutOfFuel} (h : Run.ofSeed g seed config = .ok (run, o))
    (hknown : (profile? run.script.profile).isSome) :
    run.script.profile ∈ g.profiles ∧ ∃ size ∈ g.sizes.map (·.1), ∃ params sd ec,
      run.script.provenance = .generated params sd ec ∧ ParamsInRanges g size params ec := by
  have := exists_of_ofSeed_eq_ok h
  grind [GeneratedFrom, name_of_profile?_eq_some]

/--
A fuzz run compares the intermediate states of edit sequences split with the {lit}`typo` strategy
exactly when its configuration compares any intermediate states.
-/
@[simp, grind =]
public theorem Run.comparesStates_typo {run : Run} :
    run.comparesStates .typo = (run.config.intermediateStates != .none) := by
  simp only [Run.comparesStates]

/--
For any splitting strategy other than {lit}`typo`, a fuzz run compares intermediate states exactly
when its configuration compares all of them and its delay is a wait for diagnostics.
-/
@[simp, grind =]
public theorem Run.comparesStates_of_ne {run : Run} {split : TextEdit.SplitStrategy}
    (hs : split ≠ .typo) :
    run.comparesStates split =
      (run.config.intermediateStates == .all && run.delay == .waitForDiagnostics) := by
  cases split
  case typo => exact absurd rfl hs
  all_goals simp only [Run.comparesStates]

end VersoGen.Fuzz
