/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Oracle
import VersoGen.Fuzz.Difference.Lemmas
import all VersoGen.Edit.Pass
import all VersoGen.Edit.Pass.Lemmas
import VersoGen.Edit.Basic.Lemmas
import all VersoGen.Edit.Script
import VersoGen.Edit.Script.Lemmas
import VersoGen.Doc.Zipper.Lemmas
import VersoGen.Fuzz.Run.Lemmas
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Fuzz

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre

/-! # Replaying the Rebuilt Edits -/

theorem nextN_sub_eq_of_findTarget_eq_some {t : NodeId} {k n : Nat} {z z' : Zipper NodeId}
    (h : findTarget t z k = some (n, z')) :
    k ≤ n ∧ z.nextN (n - k) = some z' ∧ z'.focus.id = t := by
  fun_induction findTarget t z k generalizing n z' with
  | case1 => cases h; simp_all [Zipper.nextN]
  | case2 z k hid y hy ih =>
    rw [show n - k = (n - (k + 1)) + 1 by grind [ih h], Zipper.nextN_succ']
    grind
  | case3 => grind

@[local grind →]
theorem nextN_eq_of_findTarget_eq_some {t : NodeId} {n : Nat} {z z' : Zipper NodeId}
    (h : findTarget t z = some (n, z')) : z.nextN n = some z' ∧ z'.focus.id = t := by
  simpa using (nextN_sub_eq_of_findTarget_eq_some h).2

attribute [local grind →] apply_eq_some_of_applyEdit_eq_some
attribute [local grind =] Option.bind_eq_bind

theorem replayZipper_push {p : GenreProfile} {base : Part NodeId} {out : Array (ScriptEdit NodeId)}
    {t : NodeId} {z z1 z2 : Zipper NodeId} {e : ScriptEdit NodeId}
    (h : replayZipper (.start base) (out.toList.map fun e => ⟨e.steps, e.edit⟩) = some z)
    (hfind : findTarget t z = some (e.steps, z1)) (happ : applyEdit p e.edit z1 = some z2) :
    replayZipper (.start base) ((out.push e).toList.map fun e => ⟨e.steps, e.edit⟩) = some z2 := by
  obtain ⟨hnext, -⟩ := nextN_eq_of_findTarget_eq_some hfind
  simp [replayZipper_append, h, hnext, apply_eq_some_of_applyEdit_eq_some happ]

open Std.WP in
theorem replayZipper_toEdits_isSome (p : GenreProfile) (a : TargetedScript) :
    (replayZipper (.start a.base)
      ((a.toEdits p).toList.map fun e => ⟨e.steps, e.edit⟩)).isSome := by
  generalize h : a.toEdits p = r
  apply Id.of_run_eq_wp h
    (fun r => (replayZipper (.start a.base) (r.toList.map fun e => ⟨e.steps, e.edit⟩)).isSome)
  vcgen [TargetedScript.toEdits] invariants
  · fun _ _ (z, out) =>
      replayZipper (.start a.base) (out.toList.map fun e => ⟨e.steps, e.edit⟩) = some z
  with finish

/--
The recorded edits of an edit script with a targeted script's base surface document and its rebuilt
edits replay on that document.
-/
public theorem TargetedScript.replayDoc_toEdits_isSome {p : GenreProfile} {a : TargetedScript}
    {s : EditScript NodeId} (hbase : s.base = a.base) (hedits : s.edits = a.toEdits p) :
    (replayDoc s.base s.recorded).isSome := by
  simpa [replayDoc, EditScript.recorded, hbase, hedits] using replayZipper_toEdits_isSome p a

/--
For an edit script with a targeted script's base surface document and its rebuilt edits, the
surface documents after each edit can be computed.
-/
public theorem TargetedScript.editedDocs_toEdits {p : GenreProfile} {a : TargetedScript}
    {s : EditScript NodeId} (hbase : s.base = a.base) (hedits : s.edits = a.toEdits p) :
    ∃ docs, s.editedDocs = .ok docs :=
  EditScript.editedDocs_ok (replayDoc_toEdits_isSome hbase hedits)

@[simp, local grind =]
theorem Candidate.toRun_script_base {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).script.base = c.script.base := rfl

@[simp, local grind =]
theorem Candidate.toRun_script_edits {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).script.edits = c.script.toEdits p := rfl

@[simp, local grind =]
theorem Candidate.toRun_script_profile {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).script.profile = run.script.profile := rfl

@[simp, local grind =]
theorem Candidate.toRun_delay {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).delay = c.delay := rfl

@[simp, local grind =]
theorem Candidate.toRun_config {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).config =
      if c.delay == .waitForDiagnostics && run.delay != .waitForDiagnostics &&
          run.config.intermediateStates == .all then
        { run.config with intermediateStates := .typo } else run.config := rfl

/--
The fuzz run of a shrink candidate compares the intermediate states of the {lit}`typo` strategy
exactly when the original fuzz run does.
-/
@[simp]
theorem Candidate.comparesStates_toRun_typo {p : GenreProfile} {run : Run} {c : Candidate} :
    (c.toRun p run).comparesStates .typo = run.comparesStates .typo := by
  simp only [Run.comparesStates_typo, toRun_config]
  split <;> grind

/--
The fuzz run of a shrink candidate compares only intermediate states that the original fuzz run
compares.
-/
theorem Candidate.comparesStates_toRun_imp {p : GenreProfile} {run : Run} {c : Candidate}
    {split : TextEdit.SplitStrategy} (h : (c.toRun p run).comparesStates split) :
    run.comparesStates split := by
  by_cases hs : split = .typo
  · subst hs
    rwa [comparesStates_toRun_typo] at h
  · simp only [Run.comparesStates_of_ne hs, toRun_config, toRun_delay] at h ⊢
    split at h
    · simp_all
    · grind [bne]

theorem Candidate.editedDocs_toRun {p : GenreProfile} {run r : Run} {c : Candidate}
    (h : c.toRun p run = r) : ∃ docs, r.script.editedDocs = .ok docs := by
  subst h
  exact TargetedScript.editedDocs_toEdits toRun_script_base toRun_script_edits

theorem Candidate.replay_toRun {p : GenreProfile} {run r : Run} {c : Candidate}
    (h : c.toRun p run = r) (hp : (profile? run.script.profile).isSome) :
    ∃ rep, r.script.replay = .ok rep := by
  subst h
  exact (EditScript.exists_replay_eq_ok_iff (by simpa using hp)).2 (editedDocs_toRun rfl)

/-! # The Target Nodes of the Rebuilt Edits -/

/--
The rebuilt edit {name}`o` corresponds to the targeted edit {name}`e` after the rebuilt edits
{name}`before`.
-/
def RebuiltAt (base : Part NodeId) (before : List (ScriptEdit NodeId)) (o : ScriptEdit NodeId)
    (e : TargetedEdit) : Prop :=
  ∃ z z', replayZipper (.start base) (before.map fun e => ⟨e.steps, e.edit⟩) = some z ∧
    z.nextN o.steps = some z' ∧ z'.focus.id = e.target ∧ o.split = e.split ∧
    o.splitSeed = e.splitSeed ∧ o.permuteSeed? = e.permuteSeed?

theorem rebuiltAt_push {base : Part NodeId} {out : Array (ScriptEdit NodeId)}
    {l : List TargetedEdit} {o : ScriptEdit NodeId} {e : TargetedEdit}
    (hlen : l.length = out.size)
    (hall : ∀ i o e, out[i]? = some o → l[i]? = some e → RebuiltAt base (out.toList.take i) o e)
    (hnew : RebuiltAt base out.toList o e) :
    ∀ i o' e', (out.push o)[i]? = some o' → (l ++ [e])[i]? = some e' →
      RebuiltAt base ((out.push o).toList.take i) o' e' := by
  intro i o' e' ho he
  rcases Nat.lt_or_ge i out.size with hi | hi
  · simp only [Array.getElem?_push, List.getElem?_append] at ho he
    grind
  · grind

/--
The invariant of the loop of {name}`TargetedScript.toEdits` after the targeted edits {name}`pref`.
-/
def RebuiltPrefix (a : TargetedScript) (pref : List TargetedEdit) (z : Zipper NodeId)
    (out : Array (ScriptEdit NodeId)) : Prop :=
  ∃ l : List TargetedEdit, l.Sublist pref ∧ l.length = out.size ∧
    replayZipper (.start a.base) (out.toList.map fun e => ⟨e.steps, e.edit⟩) = some z ∧
    ∀ i o e, out[i]? = some o → l[i]? = some e → RebuiltAt a.base (out.toList.take i) o e

@[local grind ←]
theorem rebuiltPrefix_skip {a : TargetedScript} {pref : List TargetedEdit} {cur : TargetedEdit}
    {z : Zipper NodeId} {out : Array (ScriptEdit NodeId)} (h : RebuiltPrefix a pref z out) :
    RebuiltPrefix a (pref ++ [cur]) z out := by
  let ⟨l, hsub, hrest⟩ := h
  exact ⟨l, hsub.trans (List.sublist_append_left _ _), hrest⟩

attribute [local grind =] RebuiltPrefix

@[local grind ←]
theorem rebuiltPrefix_start {a : TargetedScript} :
    RebuiltPrefix a [] (.start a.base) #[] :=
  ⟨[], .slnil, rfl, rfl, by simp⟩

@[local grind <=]
theorem rebuiltPrefix_push {p : GenreProfile} {a : TargetedScript} {pref : List TargetedEdit}
    {cur : TargetedEdit} {z z1 z2 : Zipper NodeId} {out : Array (ScriptEdit NodeId)} {steps : Nat}
    {edit : Edit NodeId} (h : RebuiltPrefix a pref z out)
    (hfind : findTarget cur.target z = some (steps, z1)) (happ : applyEdit p edit z1 = some z2) :
    RebuiltPrefix a (pref ++ [cur]) z2
      (out.push ⟨steps, edit, cur.split, cur.splitSeed, cur.permuteSeed?⟩) := by
  let ⟨l, hsub, hlen, hz, hall⟩ := h
  let ⟨hnext, hid⟩ := nextN_eq_of_findTarget_eq_some hfind
  exact ⟨l ++ [cur], hsub.append (.refl _), by simp [hlen], replayZipper_push hz hfind happ,
    rebuiltAt_push hlen hall ⟨z, z1, hz, hnext, hid, rfl, rfl, rfl⟩⟩

open Std.WP in
/--
Each rebuilt edit is {name}`RebuiltAt` for the targeted edit at the same index of a sublist of the
targeted edits.
-/
theorem TargetedScript.toEdits_rebuiltAt (p : GenreProfile) (a : TargetedScript) :
    ∃ l : List TargetedEdit, l.Sublist a.edits.toList ∧ l.length = (a.toEdits p).size ∧
      ∀ i o e, (a.toEdits p)[i]? = some o → l[i]? = some e →
        RebuiltAt a.base ((a.toEdits p).toList.take i) o e := by
  generalize h : a.toEdits p = r
  apply Id.of_run_eq_wp h (fun r => ∃ l : List TargetedEdit, l.Sublist a.edits.toList ∧
    l.length = r.size ∧
    ∀ i o e, r[i]? = some o → l[i]? = some e → RebuiltAt a.base (r.toList.take i) o e)
  vcgen [TargetedScript.toEdits] invariants
  · fun pref _ (z, out) => RebuiltPrefix a pref z out
  with finish
