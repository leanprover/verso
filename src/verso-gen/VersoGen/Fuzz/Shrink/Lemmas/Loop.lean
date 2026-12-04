/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink.Lemmas.Basic
import all VersoGen.Fuzz.Shrink.Lemmas.Recording
import VersoGen.Fuzz.Run.Lemmas
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Fuzz

open Std.WP Lean.Order VersoGen.Edit VersoGen.Genre

/-! # The Shrink Loop -/

/--
The fuzz run {name}`r`, executed while shrinking {name}`run`, has the genre profile of {name}`run`,
which accepts its base surface document, and an edit script that replays. It compares only
intermediate states that {name}`run` compares, and those of the {lit}`typo` strategy exactly when
{name}`run` does.
-/
def ExecutedWell (run r : Run) : Prop :=
  r.script.profile = run.script.profile ∧
  (∃ p, profile? r.script.profile = some p ∧ p.valid r.script.base) ∧
  (∃ docs, r.script.editedDocs = .ok docs) ∧ (∃ rep, r.script.replay = .ok rep) ∧
  (∀ split, r.comparesStates split → run.comparesStates split) ∧
  r.comparesStates .typo = run.comparesStates .typo

/--
The invariant of the shrink loop, over its result {name}`res` and the fuzz runs {name}`seen` that it
has executed.
-/
def ShrinkInv (f : Run → Option FailingSequence) (run : Run) (failedAt : FailingSequence)
    (maxAttempts : Nat) (res : ShrinkResult) (seen : Array Run) : Prop :=
  res.attempts ≤ maxAttempts ∧ seen.size = res.attempts ∧ (∀ r ∈ seen, ExecutedWell run r) ∧
  ((res.run = run ∧ res.failedAt = failedAt) ∨ f res.run = some res.failedAt) ∧
  res.run.script.profile = run.script.profile ∧
  (∀ split, res.run.comparesStates split → run.comparesStates split) ∧
  res.run.comparesStates .typo = run.comparesStates .typo

/--
{name}`ShrinkInv` for the early return {name}`ret` if there is one, and otherwise for {name}`res`.
-/
def ShrinkInv.orReturned (f : Run → Option FailingSequence) (run : Run)
    (failedAt : FailingSequence) (maxAttempts : Nat) (ret : Option ShrinkResult)
    (res : ShrinkResult) (seen : Array Run) : Prop :=
  match ret with
  | some r => ShrinkInv f run failedAt maxAttempts r seen
  | none => ShrinkInv f run failedAt maxAttempts res seen

/--
With the genre profile of {name}`run`, {name}`TargetedScript.ofScript` succeeds for the edit script
of the fuzz run of {name}`res`.
-/
def Recordable (run : Run) (res : ShrinkResult) : Prop :=
  ∀ p, profile? run.script.profile = some p → ∃ a, TargetedScript.ofScript p res.run.script = .ok a

theorem recordable_start {run : Run} {p : GenreProfile} {failedAt : FailingSequence}
    (hp : profile? run.script.profile = some p)
    (h : ∀ e, TargetedScript.ofScript p run.script = .error e → False) :
    Recordable run { run, failedAt } := by
  intro p' hp'
  cases hx : TargetedScript.ofScript p run.script <;> grind

theorem Recordable.false_of_ofScript_eq_error {run : Run} {res : ShrinkResult} {p : GenreProfile}
    {e : String} (h : Recordable run res) (hp : profile? run.script.profile = some p)
    (he : TargetedScript.ofScript p res.run.script = .error e) : False := by
  grind [Recordable]

theorem recordable_toRun {run : Run} {res : ShrinkResult} {p : GenreProfile}
    {a : TargetedScript} {s : ShrinkStrategy} {c : Candidate}
    (hp : profile? run.script.profile = some p)
    (hrun : TargetedScript.ofScript p res.run.script = .ok a) (hs : s ∈ strategies)
    (hc : c ∈ s a res.run.delay res.failedAt) :
    ∀ res' : ShrinkResult, res'.run = c.toRun p res.run → Recordable run res' := by
  grind [Recordable, exists_ofScript_toRun hrun hs hc rfl]

theorem recordable_of_run_eq {run : Run} {res res' : ShrinkResult} (h : Recordable run res)
    (he : res'.run = res.run) : Recordable run res' := by
  grind [Recordable]

theorem mem_of_forIn_toList_eq {xs : Array α} {pref suff : List α} {x : α}
    (h : ForIn.toList xs = pref ++ x :: suff) : x ∈ xs := by
  rw [Std.Internal.ForIn.toList_array] at h
  simp [← Array.mem_toList_iff, h]

/-- The measure of the shrink loop's {lit}`while` loops. -/
def shrinkMeasure (maxAttempts attempts : Nat) (flag : Bool) : Nat :=
  2 * (maxAttempts - attempts) + if flag then 1 else 0

/--
The state of the loop over rounds: an early return, the result so far, the tried keys and whether
the round made progress.
-/
abbrev RoundsState := Option ShrinkResult × ShrinkResult × Std.HashSet String × Bool

/--
The state of the loop over steps of one strategy: the state of the loop over rounds, and whether the
last step was kept.
-/
abbrev StepsState := Option ShrinkResult × ShrinkResult × Std.HashSet String × Bool × Bool

abbrev RoundsState.returned (b : RoundsState) : Option ShrinkResult := b.1

abbrev RoundsState.result (b : RoundsState) : ShrinkResult := b.2.1

abbrev RoundsState.progress (b : RoundsState) : Bool := b.2.2.2

abbrev StepsState.returned (b : StepsState) : Option ShrinkResult := b.1

abbrev StepsState.result (b : StepsState) : ShrinkResult := b.2.1

abbrev StepsState.progress (b : StepsState) : Bool := b.2.2.2.1

abbrev StepsState.kept (b : StepsState) : Bool := b.2.2.2.2

/-- The invariant of the loop over rounds. -/
def ShrinkInv.rounds (f : Run → Option FailingSequence) (run : Run) (failedAt : FailingSequence)
    (maxAttempts : Nat) : WhileInvariant RoundsState (Array Run → Prop) :=
  WhileInvariant.mk fun done b s =>
    orReturned f run failedAt maxAttempts b.returned b.result s ∧
      (done = false → b.returned = none) ∧ Recordable run b.result

noncomputable abbrev ShrinkInv.roundsMeasure (maxAttempts : Nat) :
    Variant RoundsState (Array Run → Prop) :=
  Variant.ofMeasure fun b => shrinkMeasure maxAttempts b.result.attempts b.progress

/-- The invariant of the loop over strategies in a round that starts with {name}`res₀`. -/
def ShrinkInv.strategies (f : Run → Option FailingSequence) (run : Run)
    (failedAt : FailingSequence) (maxAttempts : Nat) (res₀ : ShrinkResult) :
    List ShrinkStrategy → List ShrinkStrategy → RoundsState → Array Run → Prop :=
  fun _ suff b s =>
    orReturned f run failedAt maxAttempts b.returned b.result s ∧
      (suff ≠ [] → b.returned = none) ∧
      (b.returned = none → res₀.attempts ≤ b.result.attempts ∧
        (b.progress → res₀.attempts < b.result.attempts)) ∧
      Recordable run b.result

/--
The invariant of the loop over the steps of one strategy, in a round that starts with
{name}`res₀`.
-/
def ShrinkInv.steps (f : Run → Option FailingSequence) (run : Run) (failedAt : FailingSequence)
    (maxAttempts : Nat) (res₀ : ShrinkResult) : WhileInvariant StepsState (Array Run → Prop) :=
  WhileInvariant.mk fun done b s =>
    orReturned f run failedAt maxAttempts b.returned b.result s ∧
      (done = false → b.returned = none) ∧
      (b.returned = none → res₀.attempts ≤ b.result.attempts ∧
        (b.progress → res₀.attempts < b.result.attempts)) ∧
      Recordable run b.result

noncomputable abbrev ShrinkInv.stepsMeasure (maxAttempts : Nat) :
    Variant StepsState (Array Run → Prop) :=
  Variant.ofMeasure fun b => shrinkMeasure maxAttempts b.result.attempts b.kept

/--
The invariant of the loop over the candidates of one step, in a round that starts with {name}`res₀`
and a step that starts with {name}`res₁`.
-/
def ShrinkInv.candidates (f : Run → Option FailingSequence) (run : Run)
    (failedAt : FailingSequence) (maxAttempts : Nat) (res₀ res₁ : ShrinkResult) :
    List Candidate → List Candidate → StepsState → Array Run → Prop :=
  fun _ suff b s =>
    orReturned f run failedAt maxAttempts b.returned b.result s ∧
      (suff ≠ [] → b.returned = none) ∧
      (b.returned = none → res₁.attempts ≤ b.result.attempts ∧
        (b.kept → res₁.attempts < b.result.attempts) ∧
        (b.progress → res₀.attempts < b.result.attempts)) ∧
      Recordable run b.result ∧ (suff ≠ [] → b.result.run = res₁.run)

theorem executedWell_toRun {p : GenreProfile} {run run₀ r : Run} {c : Candidate}
    (h : c.toRun p run = r)
    (hp : profile? run₀.script.profile = some p) (hprof : run.script.profile = run₀.script.profile)
    (hle : ∀ split, run.comparesStates split → run₀.comparesStates split)
    (htypo : run.comparesStates .typo = run₀.comparesStates .typo)
    (hvalid : p.valid c.script.base) : ExecutedWell run₀ r := by
  have := Candidate.editedDocs_toRun h
  have := Candidate.replay_toRun h (by simp [hprof, hp])
  have hle' (split : TextEdit.SplitStrategy) (hs : r.comparesStates split) :
      run₀.comparesStates split := hle split (Candidate.comparesStates_toRun_imp (h ▸ hs))
  subst h
  grind [ExecutedWell, Candidate.toRun_script_base, Candidate.toRun_script_profile,
    Candidate.comparesStates_toRun_typo]

theorem shrinkInv_execute {f : Run → Option FailingSequence} {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res : ShrinkResult} {s : Array Run}
    {p : GenreProfile} {c : Candidate} {r : Run} (hinv : ShrinkInv f run failedAt maxAttempts res s)
    (h : c.toRun p res.run = r)
    (hp : profile? run.script.profile = some p) (hlt : res.attempts < maxAttempts)
    (hvalid : p.valid c.script.base) (res' : ShrinkResult)
    (hatt : res'.attempts = res.attempts + 1)
    (hrun : (res'.run = res.run ∧ res'.failedAt = res.failedAt) ∨
      (res'.run = r ∧ f res'.run = some res'.failedAt)) :
    ShrinkInv f run failedAt maxAttempts res' (s.push r) := by
  let ⟨_, _, _, _, hprof, hle, htypo⟩ := hinv
  have := executedWell_toRun h hp hprof hle htypo hvalid
  grind [ShrinkInv, ExecutedWell]

theorem candidates_of_keep {f : Run → Option FailingSequence} {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res₀ res₁ res : ShrinkResult}
    {cands pref suff : List Candidate} {c : Candidate} {ret : Option ShrinkResult}
    {tried tried' : Std.HashSet String} {progress kept : Bool} {s : Array Run} {p : GenreProfile}
    {a : TargetedScript} {spref ssuff : List ShrinkStrategy} {strat : ShrinkStrategy}
    {k : FailingSequence} (hp : profile? run.script.profile = some p)
    (hof : TargetedScript.ofScript p res₁.run.script = .ok a)
    (hstrat : strategies = spref ++ strat :: ssuff)
    (hcands : ForIn.toList (strat a res₁.run.delay res₁.failedAt) = pref ++ c :: suff)
    (h01 : res₀.attempts ≤ res₁.attempts)
    (hinv : ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁ pref (c :: suff)
      (ret, res, tried, progress, kept) s)
    (hlt : ¬maxAttempts ≤ res.attempts) (hvalid : p.valid c.script.base = true)
    (hf : f (c.toRun p res.run) = some k) :
    ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁ cands []
      (none, { res with
        run := c.toRun p res.run, failedAt := k, attempts := res.attempts + 1,
        steps := res.steps.push c.description }, tried', true, true)
      (s.push (c.toRun p res.run)) := by
  have := recordable_toRun hp hof (by simp [hstrat]) (mem_of_forIn_toList_eq hcands)
  grind [ShrinkInv.candidates, ShrinkInv.orReturned, shrinkInv_execute]

theorem candidates_of_skip {f : Run → Option FailingSequence} {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res₀ res₁ res : ShrinkResult}
    {pref suff : List Candidate} {c : Candidate} {ret : Option ShrinkResult}
    {tried tried' : Std.HashSet String} {progress kept : Bool} {s : Array Run} {p : GenreProfile}
    (hp : profile? run.script.profile = some p)
    (hinv : ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁ pref (c :: suff)
      (ret, res, tried, progress, kept) s)
    (hlt : ¬maxAttempts ≤ res.attempts) (hvalid : p.valid c.script.base = true) :
    ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁ (pref ++ [c]) suff
      (none, { res with attempts := res.attempts + 1 }, tried', progress, kept)
      (s.push (c.toRun p res.run)) := by
  grind [ShrinkInv.candidates, ShrinkInv.orReturned, shrinkInv_execute, recordable_of_run_eq]

open Std.WP in
theorem triple_of_records {f : Run → Option FailingSequence}
    {stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence)}
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r)) (r : Run)
    (Q : Option FailingSequence → Array Run → Prop) :
    ⦃fun s => Q (f r) (s.push r)⦄ stillFailsAt? r ⦃Q; ⊤⦄ :=
  ⟨fun s hs => by simpa [Id.wp_apply_eq, Id.run, hrec] using hs⟩

open Std.WP in
@[spec]
theorem panic_spec (inst : Inhabited (StateM (Array Run) TargetedScript))
    (mod decl msg : String) (line col : Nat) (Q : TargetedScript → Array Run → Prop) :
    ⦃fun _ => False⦄ @panicWithPosWithDecl _ inst mod decl line col msg ⦃Q; ⊤⦄ :=
  ⟨fun _ hf => hf.elim⟩

attribute [local grind unfold] ShrinkInv.rounds ShrinkInv.strategies ShrinkInv.steps
  ShrinkInv.orReturned shrinkMeasure bne
attribute [local grind =] ShrinkInv ExecutedWell

attribute [local grind <=] candidates_of_keep candidates_of_skip
attribute [local grind →] recordable_of_run_eq Recordable.false_of_ofScript_eq_error

local grind_pattern recordable_start =>
  Recordable run { run, failedAt }, TargetedScript.ofScript p run.script

@[local grind =]
theorem ShrinkInv.candidates_iff {f : Run → Option FailingSequence} {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res₀ res₁ : ShrinkResult}
    {pref suff : List Candidate} {b : StepsState} {s : Array Run} :
    ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁ pref suff b s ↔
      ShrinkInv.orReturned f run failedAt maxAttempts b.returned b.result s ∧
        (suff ≠ [] → b.returned = none) ∧
        (b.returned = none → res₁.attempts ≤ b.result.attempts ∧
          (b.kept → res₁.attempts < b.result.attempts) ∧
          (b.progress → res₀.attempts < b.result.attempts)) ∧
        Recordable run b.result ∧ (suff ≠ [] → b.result.run = res₁.run) :=
  Iff.rfl

open Std.WP in
theorem shrinkInv_shrink (f : Run → Option FailingSequence)
    (stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence))
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r))
    (run : Run) (failedAt : FailingSequence) (maxAttempts : Nat) :
    ShrinkInv f run failedAt maxAttempts ((shrink stillFailsAt? run failedAt maxAttempts).run #[]).1
      ((shrink stillFailsAt? run failedAt maxAttempts).run #[]).2 := by
  have hspec := triple_of_records hrec
  generalize h : (shrink stillFailsAt? run failedAt maxAttempts).run #[] = x
  apply StateM.of_run_eq_wp h (fun x => ShrinkInv f run failedAt maxAttempts x.1 x.2)
  vcgen [shrink] invariants
    | inv1 => ShrinkInv.rounds f run failedAt maxAttempts
    | inv2 => ShrinkInv.roundsMeasure maxAttempts
    | inv3 _ res₀ _ _ _ _ _ _ => ShrinkInv.strategies f run failedAt maxAttempts res₀
    | inv4 res₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ShrinkInv.steps f run failedAt maxAttempts res₀
    | inv5 => ShrinkInv.stepsMeasure maxAttempts
    | inv6 res₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res₁ _ _ _ _ _ _ _ _ _ =>
      ShrinkInv.candidates f run failedAt maxAttempts res₀ res₁
  with finish

/--
When a fuzz run's genre profile is known but the target nodes of its edits can't be recorded,
shrinking gives back the fuzz run and its failing sequence with that error, without executing a
candidate.
-/
public theorem shrink_eq_of_ofScript_eq_error [Monad m]
    {stillFailsAt? : Run → m (Option FailingSequence)} {run : Run} {failedAt : FailingSequence}
    {maxAttempts : Nat} {stop : m Bool} {p : GenreProfile} {e : String}
    (hp : profile? run.script.profile = some p) (he : TargetedScript.ofScript p run.script = .error e) :
    shrink stillFailsAt? run failedAt maxAttempts stop =
      pure { run, failedAt, errors := #[s!"the edits' target nodes can't be recorded: {e}"] } := by
  simp only [shrink, hp, he]

/-! # The Results of Shrinking

The theorems below are about {name}`shrink` in a state monad with its default stop signal, which
never asks shrinking to stop. Their oracle appends each executed fuzz run to the state and decides
with a pure function whether it still fails.
-/

/--
With an oracle that records the fuzz runs it executes, shrinking executes at most
{name}`maxAttempts` fuzz runs, one for each attempt that the result counts.
-/
public theorem shrink_attempts_le {f : Run → Option FailingSequence}
    {stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence)}
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r)) {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res : ShrinkResult} {seen : Array Run}
    (h : (shrink stillFailsAt? run failedAt maxAttempts).run #[] = (res, seen)) :
    res.attempts ≤ maxAttempts ∧ seen.size = res.attempts := by
  have := shrinkInv_shrink f stillFailsAt? hrec run failedAt maxAttempts
  grind

/--
With an oracle that records the fuzz runs it executes, the result of shrinking is the original fuzz
run with its failing sequence, or a fuzz run for which the oracle gave the result's failing
sequence.
-/
public theorem shrink_run_eq_or_fails {f : Run → Option FailingSequence}
    {stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence)}
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r)) {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res : ShrinkResult} {seen : Array Run}
    (h : (shrink stillFailsAt? run failedAt maxAttempts).run #[] = (res, seen)) :
    (res.run = run ∧ res.failedAt = failedAt) ∨ f res.run = some res.failedAt := by
  have := shrinkInv_shrink f stillFailsAt? hrec run failedAt maxAttempts
  grind

/--
With an oracle that records the fuzz runs it executes, each fuzz run executed by shrinking has a
known genre profile that accepts its base surface document, and an edit script that replays and
whose surface documents after each edit can be computed.
-/
public theorem shrink_executed {f : Run → Option FailingSequence}
    {stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence)}
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r)) {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res : ShrinkResult} {seen : Array Run}
    (h : (shrink stillFailsAt? run failedAt maxAttempts).run #[] = (res, seen)) :
    ∀ r ∈ seen, (∃ p, profile? r.script.profile = some p ∧ p.valid r.script.base) ∧
      (∃ docs, r.script.editedDocs = .ok docs) ∧ ∃ rep, r.script.replay = .ok rep := by
  have := shrinkInv_shrink f stillFailsAt? hrec run failedAt maxAttempts
  grind

/--
With an oracle that records the fuzz runs it executes, and when the original fuzz run's delay isn't
a wait for diagnostics, each fuzz run executed by shrinking compares the intermediate states of the
same splitting strategies as the original.
-/
public theorem shrink_intermediateStates {f : Run → Option FailingSequence}
    {stillFailsAt? : Run → StateM (Array Run) (Option FailingSequence)}
    (hrec : ∀ r s, (stillFailsAt? r).run s = (f r, s.push r)) {run : Run}
    {failedAt : FailingSequence} {maxAttempts : Nat} {res : ShrinkResult} {seen : Array Run}
    (h : (shrink stillFailsAt? run failedAt maxAttempts).run #[] = (res, seen))
    (hdelay : (run.delay != .waitForDiagnostics) = true) :
    ∀ r ∈ seen, ∀ split, r.comparesStates split = run.comparesStates split := by
  have := shrinkInv_shrink f stillFailsAt? hrec run failedAt maxAttempts
  intro r hr split
  by_cases hs : split = .typo
  · subst hs
    grind
  · have : run.comparesStates split = false := by
      rw [Run.comparesStates_of_ne hs]
      grind [bne]
    grind
