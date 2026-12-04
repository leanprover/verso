/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Pass
import all VersoGen.Edit.Pass
import all VersoGen.Random.Lorem
import all VersoGen.Doc.Zipper
import all VersoGen.Doc.Zipper.Lemmas
import all VersoGen.Edit.Basic
import VersoGen.Random.Lorem.Lemmas
import VersoGen.Edit.Basic.Lemmas.Basic
import VersoGen.Edit.Basic.Lemmas.Generate
public import Std.WP
import VersoGen.Option

set_option doc.verso true

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre VersoGen.Random Std.WP Lean.Order Plausible

/-! # Replaying Recorded Edits -/

@[simp, grind =]
theorem replayZipper_nil {z : Zipper ι} : replayZipper z [] = some z :=
  rfl

@[simp, grind =]
theorem replayZipper_cons {z : Zipper ι} {e : RecordedEdit ι} {es : List (RecordedEdit ι)} :
    replayZipper z (e :: es) =
      (z.nextN e.steps).bind fun z => (e.edit.apply z).bind (replayZipper · es) :=
  rfl

/--
Replaying the recorded edits of {name}`pass` from any zipper before its start gives the surface
document where it ends.
-/
def ReplaysFrom (pass : Zipper ι → Nat → String.Pos.Raw → σ → PassResult ι σ) : Prop :=
  ∀ {z z₀ : Zipper ι} {steps : Nat} {earliestAllowedChange : String.Pos.Raw} {s : σ},
    z₀.nextN steps = some z →
    let r := pass z steps earliestAllowedChange s
    (replayZipper z₀ r.edits).map Zipper.root = some r.zipper.root

theorem continuePass_replaysFrom {pass} (hpass : ReplaysFrom pass)
    {z z₀ : Zipper ι} {steps : Nat} {earliestAllowedChange : String.Pos.Raw} {s : σ}
    (hz : z₀.nextN steps = some z) :
    let r := continuePass pass z steps earliestAllowedChange s
    (replayZipper z₀ r.edits).map Zipper.root = some r.zipper.root := by
  simp only [continuePass]
  split
  · next z' hnext =>
    exact hpass (by rw [Zipper.nextN_succ, hz, Option.bind_some, hnext])
  · simp [Zipper.root_eq_of_nextN_eq_some hz]

theorem editPassWith_replaysFrom (changeStart : Part ι → Part ι → String.Pos.Raw)
    (choose : Zipper ι → String.Pos.Raw → σ → Option (Edit ι) × σ) (fuel : Nat) :
    ReplaysFrom (editPassWith changeStart choose fuel) := by
  induction fuel with
  | zero =>
    intro z z₀ steps earliestAllowedChange s hz
    simp [editPassWith, Zipper.root_eq_of_nextN_eq_some hz]
  | succ fuel ih =>
    intro z z₀ steps earliestAllowedChange s hz
    simp only [editPassWith]
    split
    · next e z' hedit =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hedit
      obtain ⟨e₀, -, z'', happ, rfl, rfl⟩ := hedit
      simpa [hz, happ] using ih (z₀ := z'') rfl
    · exact continuePass_replaysFrom ih hz

/--
Replaying the edits recorded by an edit pass on the surface document where the pass started gives
the surface document where it ended.
-/
public theorem replayDoc_eq_of_editPassWith (changeStart : Part ι → Part ι → String.Pos.Raw)
    (choose : Zipper ι → String.Pos.Raw → σ → Option (Edit ι) × σ) (fuel : Nat) (doc : Part ι)
    (s : σ) :
    let r := editPassWith changeStart choose fuel (.start doc) 0 0 s
    replayDoc doc r.edits = some r.zipper.root :=
  editPassWith_replaysFrom changeStart choose fuel rfl

@[simp, grind =]
theorem replayZipper_singleton {z : Zipper ι} {e : RecordedEdit ι} :
    replayZipper z [e] = (z.nextN e.steps).bind e.edit.apply := by
  simp

@[grind →]
theorem exists_of_isSome_replayZipper_cons {z : Zipper ι} {e : RecordedEdit ι}
    {es : List (RecordedEdit ι)} (h : (replayZipper z (e :: es)).isSome) :
    ∃ z', (z.nextN e.steps).bind e.edit.apply = some z' := by
  simp only [replayZipper_cons, Option.isSome_bind, Option.any_eq_true] at h
  grind

@[simp, grind =]
theorem replayZipper_append {z : Zipper ι} {es es' : List (RecordedEdit ι)} :
    replayZipper z (es ++ es') = (replayZipper z es).bind (replayZipper · es') := by
  induction es generalizing z with
  | nil => simp [replayZipper]
  | cons e es ih => simp only [List.cons_append, replayZipper_cons, ih, Option.bind_assoc]

public theorem isSome_replayDoc_take {doc : Part ι} {es : List (RecordedEdit ι)} (n : Nat)
    (h : (replayDoc doc es).isSome) : (replayDoc doc (es.take n)).isSome := by
  rw [← List.take_append_drop n es, replayDoc, replayZipper_append] at h
  cases hz : replayZipper (.start doc) (es.take n) <;> simp_all [replayDoc]

/-- {name}`pass` ends at a surface document accepted by {name}`p` whenever it starts at one. -/
def KeepsValid (p : GenreProfile) (pass : Zipper ι → Nat → String.Pos.Raw → σ → PassResult ι σ) :
    Prop :=
  ∀ {z : Zipper ι} {steps : Nat} {earliestAllowedChange : String.Pos.Raw} {s : σ},
    p.valid z.root → p.valid (pass z steps earliestAllowedChange s).zipper.root

theorem continuePass_keepsValid {p : GenreProfile} {pass}
    (hpass : KeepsValid (ι := ι) (σ := σ) p pass) : KeepsValid p (continuePass pass) := by
  intro z steps earliestAllowedChange s hz
  simp only [continuePass]
  split
  · next z' hnext => exact hpass (Zipper.root_eq_of_next?_eq_some hnext ▸ hz)
  · exact hz

theorem editPassWith_keepsValid {p : GenreProfile} {changeStart : Part ι → Part ι → String.Pos.Raw}
    {choose : Zipper ι → String.Pos.Raw → σ → Option (Edit ι) × σ}
    (hchoose : ∀ z earliestAllowedChange s e s' z',
      choose z earliestAllowedChange s = (some e, s') → e.apply z = some z' → p.valid z'.root)
    (fuel : Nat) :
    KeepsValid p (editPassWith changeStart choose fuel) := by
  induction fuel with
  | zero => exact fun hz => hz
  | succ fuel ih =>
    intro z steps earliestAllowedChange s hz
    simp only [editPassWith]
    split
    · next e z' hedit =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hedit
      obtain ⟨e₀, he₀, z'', happ, rfl, rfl⟩ := hedit
      exact ih (hchoose _ _ _ _ _ _ (Prod.ext he₀ rfl) happ)
    · exact continuePass_keepsValid ih hz

set_option experimental.vcgen true in
attribute [local spec] Edit.apply_spec in
open Std.WP in
theorem valid_of_applyEdit_eq_some {p : GenreProfile} {e : Edit ι} {z z' : Zipper ι}
    (h : applyEdit p e z = some z') : p.valid z'.root :=
  Option.of_eq_some_of_triple h (by vcgen [applyEdit] with finish)

/--
An edit pass makes at most as many edits as {name}`f` gives for the state where it starts, when
each edit that {name}`choose` gives lowers {name}`f` by one and no choice raises it.
-/
theorem editPassWith_length_le {changeStart : Part ι → Part ι → String.Pos.Raw}
    {choose : Zipper ι → String.Pos.Raw → σ → Option (Edit ι) × σ} (f : σ → Nat)
    (hchoose : ∀ z earliestAllowedChange s,
      f (choose z earliestAllowedChange s).2 +
        ((choose z earliestAllowedChange s).1.elim 0 fun _ => 1) ≤ f s)
    (fuel : Nat) {z : Zipper ι} {steps : Nat} {earliestAllowedChange : String.Pos.Raw} {s : σ} :
    let r := editPassWith changeStart choose fuel z steps earliestAllowedChange s
    r.edits.length + f r.state ≤ f s := by
  induction fuel generalizing z steps earliestAllowedChange s with
  | zero => simp [editPassWith]
  | succ fuel ih =>
    have hc := hchoose z earliestAllowedChange s
    simp only [editPassWith]
    generalize choose z earliestAllowedChange s = c at hc ⊢
    obtain ⟨e?, s'⟩ := c
    split
    · next e z' hedit =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hedit
      obtain ⟨e₀, rfl, z'', -, rfl, rfl⟩ := hedit
      have := ih (z := z'') (steps := 0) (earliestAllowedChange := changeStart z.root z''.root)
        (s := s')
      simp only [Option.elim_some] at hc
      simp only [List.length_cons]
      omega
    · simp only [continuePass]
      split
      · have := ih (z := ‹_›) (steps := steps + 1) (earliestAllowedChange := earliestAllowedChange)
          (s := s')
        cases e? <;> simp only [Option.elim_none, Option.elim_some] at hc <;> omega
      · cases e? <;> simp only [Option.elim_none, Option.elim_some] at hc <;> simp <;> omega

set_option experimental.vcgen true in
/--
An edit given by {name}`chooseEdit` can be applied with {name}`applyEdit` at the zipper, and it uses
up one of the edits wanted.
-/
@[spec]
theorem chooseEdit_spec {p : GenreProfile} {params : Params} {z : Zipper NodeId}
    {earliestAllowedChange : String.Pos.Raw} {w : Wanted} :
    ⦃fun _ _ _ => True⦄ chooseEdit p params z earliestAllowedChange w
      ⦃fun r _ _ _ => (∀ e, r.1 = some e → (applyEdit p e z).isSome) ∧
        r.2.edits + (r.1.elim 0 fun _ => 1) ≤ w.edits; ⊤⦄ := by
  vcgen [chooseEdit] with finish

theorem editPass_keepsValid {p : GenreProfile} {params : Params} {fuel : Nat} :
    KeepsValid p (editPass p params fuel) := by
  refine editPassWith_keepsValid (fun z eac s e s' z' hchoose happ => ?_) fuel
  obtain ⟨w, s⟩ := s
  dsimp only at hchoose
  split at hchoose
  · next e? w' s'' hrun =>
    cases hchoose
    obtain ⟨z'', hz''⟩ :=
      Option.isSome_iff_exists.1 ((runFrom_of_triple chooseEdit_spec hrun).1 e rfl)
    rw [apply_eq_some_of_applyEdit_eq_some hz'', Option.some.injEq] at happ
    exact happ ▸ valid_of_applyEdit_eq_some hz''
  · cases hchoose

/-- The edit generator's pass makes at most the edits wanted where it starts. -/
theorem editPass_length_le {p : GenreProfile} {params : Params} {fuel : Nat} {z : Zipper NodeId}
    {steps : Nat} {earliestAllowedChange : String.Pos.Raw} {s : Wanted × LoremState × StdGen} :
    (editPass p params fuel z steps earliestAllowedChange s).edits.length ≤ s.1.edits := by
  unfold editPass
  refine Nat.le_trans (Nat.le_add_right _ _) (editPassWith_length_le
    (fun s : Wanted × LoremState × StdGen => s.1.edits) ?_ fuel)
  intro z eac s
  obtain ⟨w, s⟩ := s
  dsimp only
  split
  · next e? w' s'' hrun => exact (runFrom_of_triple chooseEdit_spec hrun).2
  · simp

/--
Generating edits on a surface document that the genre profile accepts ends at a surface document
that the profile accepts.
-/
public theorem generateEdits_valid {p : GenreProfile} {params : Params} {edits : Nat}
    {doc : Part NodeId} :
    ⦃fun _ _ _ => p.valid doc = true⦄ generateEdits p params edits doc
      ⦃fun (x : Part NodeId × List (RecordedEdit NodeId) × Option Nat) _ _ _ =>
        p.valid x.1 = true; ⊤⦄ :=
  ⟨Triple.entails_wp_of_pre (ofStateFn_spec _) fun _ _ _ h _ _ _ hf => by
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    exact editPass_keepsValid h⟩

/--
The recorded edits of {name}`generateEdits` replay from the surface document, and there are at most
{name}`edits` of them.
-/
@[spec]
theorem generateEdits_spec {p : GenreProfile} {params : Params} {edits : Nat}
    {doc : Part NodeId}
    (Q : Part NodeId × List (RecordedEdit NodeId) × Option Nat → LoremState → ULift StdGen →
      ULift Nat → Prop) :
    ⦃fun _ _ r => ∀ doc' recorded outOfFuel s g,
        (replayDoc doc recorded).isSome → recorded.length ≤ edits →
          Q (doc', recorded, outOfFuel) s g r⦄
      generateEdits p params edits doc ⦃Q; ⊤⦄ := by
  refine ⟨Triple.entails_wp_of_pre (ofStateFn_spec Q) fun l g r h x l' g' hf => ?_⟩
  simp only [Prod.mk.injEq] at hf
  obtain ⟨rfl, -⟩ := hf
  exact h _ _ _ _ _ (by simp [replayDoc_eq_of_editPassWith, editPass]) editPass_length_le
