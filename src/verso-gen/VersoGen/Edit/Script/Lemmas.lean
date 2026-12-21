/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Script
import all VersoGen.Edit.Script
import all VersoGen.Edit.Pass
import all VersoGen.Edit.Pass.Lemmas
import all VersoGen.Genre.Minimal
import all VersoGen.Genre.Manual
import VersoGen.Plausible.Lemmas
import VersoGen.Array
import VersoGen.Except
import VersoGen.Random.Basic.Lemmas
import VersoGen.Random.Lorem.Lemmas
import VersoGen.TextEdit.Basic.Lemmas
import VersoGen.TextEdit.Permute.Lemmas
import VersoGen.TextEdit.Split.Lemmas
import Std.WP
import all Init.Data.Iterators.Consumers.Monadic.Access

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre VersoGen.Random VersoGen.TextEdit Plausible
  Lean.Order

/--
When {name}`a` is less than {name}`b`, the stream of the numbers from {name}`a` up to but excluding
{name}`b` gives {name}`a` and continues as the stream of the numbers from {name}`a` plus one.
Otherwise it ends at once.
-/
@[local grind =]
public theorem next?_toStream_rco {a b : Nat} :
    Std.Stream.next? (Std.toStream (a...b)) =
      if a < b then some (a, Std.toStream ((a + 1)...b)) else none := by
  simp only [Std.Stream.next?, Std.toStream, Std.Rco.Internal.iter]
  split <;> rename_i heq <;> have := congrArg Subtype.val heq <;>
    simp [Std.IterM.nextAtIdx?, Std.IteratorAccess.nextAtIdx?, Id.run] at this <;>
    grind [Std.IterM.toIter]

@[local grind →]
theorem length_lt_size_of_forIn_toList_eq {xs : Array α} {pref suff : List α} {x : α}
    (h : ForIn.toList xs = pref ++ x :: suff) : pref.length < xs.size := by
  have := congrArg List.length h
  grind

attribute [local grind =] Option.bind_eq_bind
attribute [local grind unfold] EditScript.recorded

open Std.WP in
theorem editedDocs_ok_of_replayZipper [Repr ι] {s : EditScript ι}
    (h : (replayZipper (.start s.base) s.recorded).isSome) :
    ∃ docs, s.editedDocs = .ok docs := by
  refine (Except.exists_eq_ok_of_triple (P := fun _ => True) ?_).imp fun _ h => h.1
  vcgen [EditScript.editedDocs] invariants
  · fun pref _ (z, _, ks) =>
      replayZipper (.start s.base) (pref.map fun e => ⟨e.steps, e.edit⟩) = some z ∧
        ks = Std.toStream (pref.length...s.edits.size)
  with finish

open Std.WP in
public theorem EditScript.size_editedDocs [Repr ι] {s : EditScript ι} {docs : Array (Part ι)}
    (h : s.editedDocs = .ok docs) : docs.size = s.edits.size :=
  Except.of_eq_ok_of_triple h (by
    vcgen [EditScript.editedDocs] invariants
    · fun pref _ (_, out, ks) => out.size = pref.length ∧
        ks = Std.toStream (pref.length...s.edits.size)
    with finish)

open Std.WP in
@[spec]
theorem EditScript.editedDocs_spec [Repr ι] {s : EditScript ι} {Q : Array (Part ι) → Prop}
    {E : String → Prop} :
    ⦃(∀ docs, s.editedDocs = .ok docs → Q docs) ∧ (∀ e, s.editedDocs = .error e → E e)⦄
      s.editedDocs ⦃Q; E⦄ :=
  Except.triple_self

/--
The replacements computed by {name}`EditScript.replay` for an edit between any two texts turn the
first text into the second, so they have LSP edits.
-/
public theorem ScriptEdit.exists_toLspEdits?_eq_some (e : ScriptEdit ι) (before after : String) :
    let reps := runWithSeed (splitReplacements e.split before (textDiff before after)) e.splitSeed
    let reps := match e.permuteSeed? with
      | some seed => permute (runWithSeed (swapsToRandomOrder reps.size) seed) reps
      | none => reps
    ∃ edits, toLspEdits? before reps = some (after, edits) := by
  have happ := applyAll?_splitReplacements_textDiff before after e.split e.splitSeed
  rcases e.permuteSeed? with _ | seed
  · exact TextEdit.exists_toLspEdits?_eq_some happ
  · exact TextEdit.exists_toLspEdits?_eq_some (applyAll?_permute happ)

attribute [local grind →] EditScript.size_editedDocs
attribute [local grind =] Array.length_toList Array.size_zipIdx Array.size_zip Array.size_append
  Array.size_map Array.size_pop
local grind_pattern ScriptEdit.exists_toLspEdits?_eq_some => e.split, textDiff before after

open Std.WP in
/--
When an edit script replays, its genre profile is known and its surface documents after each edit
exist. The replay's texts are the base surface document and those documents, concretized with the
profile, and it has one text after an edit and one edit sequence for each edit.
-/
public theorem EditScript.replay_eq_ok [Repr ι] {s : EditScript ι} {r : Replayed}
    (h : s.replay = .ok r) :
    ∃ p docs, profile? s.profile = some p ∧ s.editedDocs = .ok docs ∧
      r.base = concretizeDocument p s.base ∧ r.afterEdits = docs.map (concretizeDocument p) ∧
      r.afterEdits.size = s.edits.size ∧ r.sequences.size = s.edits.size :=
  Except.of_eq_ok_of_triple h (by
    vcgen [EditScript.replay] invariants
    · fun pref _ seqs => seqs.size = pref.length
    with finish)

attribute [local grind →] EditScript.replay_eq_ok

public theorem EditScript.editedDocs_ok [Repr ι] {s : EditScript ι}
    (h : (replayDoc s.base s.recorded).isSome) : ∃ docs, s.editedDocs = .ok docs :=
  editedDocs_ok_of_replayZipper (by simpa [replayDoc] using h)

open Std.WP in
@[spec]
theorem genDocument_spec {p : GenreProfile} {params : Params}
    (Q : Unidentified.Part × Option Nat → LoremState → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ _ => ∀ a l g r, Q a l g r⦄ genDocument p params ⦃Q; ⊤⦄ :=
  loremGen_spec _ Q

public theorem name_of_profile?_eq_some {name : String} {p : GenreProfile}
    (h : profile? name = some p) : p.name = name := by
  simp only [profile?] at h
  simpa using List.find?_some h

public theorem profile?_empty : profile? "" = none := by
  simp [profile?, profiles, minimalProfile, manualProfile]

@[local grind =]
theorem map_toList_push_mk {edits : Array (ScriptEdit ι)} {r : RecordedEdit ι}
    {split : SplitStrategy} {splitSeed : Nat} {permuteSeed? : Option Nat} :
    (edits.push ⟨r.steps, r.edit, split, splitSeed, permuteSeed?⟩).toList.map
        (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit ι)) =
      edits.toList.map (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit ι)) ++ [r] := by
  simp

@[local grind =]
theorem map_toList_push_permuteSeed {edits : Array (ScriptEdit ι)} {e : ScriptEdit ι}
    {permuteSeed? : Option Nat} :
    (edits.push { e with permuteSeed? }).toList.map
        (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit ι)) =
      edits.toList.map (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit ι)) ++ [⟨e.steps, e.edit⟩] := by
  simp

open Std.WP Plausible in
@[local spec]
theorem chooseSeed_spec (Q : Nat → ULift StdGen → ULift Nat → Prop) :
    ⦃fun _ _ => ∀ a s r, Q a s r⦄ chooseSeed ⦃Q; ⊤⦄ :=
  ⟨fun s r h => wp_gen_of_forall _ Q s r h⟩

open Std.WP in
/--
The recorded edits of a generated edit script replay on its base surface document, and there are at
most as many as wanted. When the script's genre profile is known, it has the name of the genre
profile that the script was generated with. The script's provenance then records the parameters,
the seed and the number of edits wanted.
-/
public theorem generateScript_replays_and_provenance {p : GenreProfile} {params : Params}
    {seed wanted : Nat} {strategies : List SplitStrategy} :
    let s := (generateScript p params seed wanted strategies).script
    (replayDoc s.base s.recorded).isSome ∧ s.edits.size ≤ wanted ∧
      ((profile? s.profile).isSome →
        s.profile = p.name ∧ s.provenance = .generated params seed wanted) := by
  simp only [generateScript, LoremGen.runWithSeed]
  apply runWithSeed_of_triple (P := fun (g : GeneratedScript) =>
    (replayDoc g.script.base g.script.recorded).isSome ∧ g.script.edits.size ≤ wanted ∧
      ((profile? g.script.profile).isSome →
        g.script.profile = p.name ∧ g.script.provenance = .generated params seed wanted))
  · refine ⟨rfl, Nat.zero_le _, fun h => absurd h ?_⟩
    rw [show (default : GeneratedScript).script.profile = "" from rfl, profile?_empty]
    decide
  · apply triple_run'
    vcgen invariants
    · fun pref _ b _ _ _ => b.toList.map (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit NodeId)) = pref
    · fun pref _ b _ _ _ => b.toList.map (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit NodeId)) =
        pref.map (fun e => (⟨e.steps, e.edit⟩ : RecordedEdit NodeId))
    with finish

public theorem EditScript.surfaceDocs_ok [Repr ι] {s : EditScript ι}
    (h : (replayDoc s.base s.recorded).isSome) : ∃ docs, s.surfaceDocs = .ok docs := by
  let ⟨docs, hdocs⟩ := editedDocs_ok h
  exact ⟨_, by simp only [EditScript.surfaceDocs, hdocs]; rfl⟩

public theorem EditScript.surfaceDocs_of_replay_eq_ok [Repr ι] {s : EditScript ι} {r : Replayed}
    (h : s.replay = .ok r) :
    ∃ docs, s.surfaceDocs = .ok docs ∧ docs.size = r.sequences.size + 1 := by
  obtain ⟨p, docs, -, hdocs, -, -, -, hseq⟩ := replay_eq_ok h
  refine ⟨#[s.base] ++ docs, by simp only [EditScript.surfaceDocs, hdocs]; rfl, ?_⟩
  simp [size_editedDocs hdocs, hseq, Nat.add_comm]

/--
When an edit script replays, its surface documents after each edit exist, one for each edit
sequence of the replay.
-/
public theorem EditScript.editedDocs_of_replay_eq_ok [Repr ι] {s : EditScript ι} {r : Replayed}
    (h : s.replay = .ok r) : ∃ docs, s.editedDocs = .ok docs ∧ docs.size = r.sequences.size := by
  grind

theorem getElem?_singleton_append_pop {x : α} {xs : Array α} {i : Nat} (hi : i < xs.size) :
    (#[x] ++ xs.pop)[i]? = (#[x] ++ xs)[i]? := by
  simp only [Array.getElem?_append, Array.size_singleton]
  grind

attribute [local grind =] Array.getElem?_toList Array.getElem?_zipIdx Array.getElem?_zip_eq_some
  Replayed.texts getElem?_singleton_append_pop

open Std.WP in
/--
When an edit script replays, each edit's edit sequence is the LSP edits of the replacements computed
for it, and those replacements turn the text before the edit into the text after it.
-/
public theorem EditScript.toLspEdits?_eq_some_of_replay_eq_ok [Repr ι] {s : EditScript ι}
    {r : Replayed} (h : s.replay = .ok r) {i : Nat} {e : ScriptEdit ι}
    {before after : String} {edits : Array Lean.Lsp.TextEdit} (he : s.edits[i]? = some e)
    (hbefore : r.texts[i]? = some before) (hafter : r.afterEdits[i]? = some after)
    (hedits : r.sequences[i]? = some edits) :
    let reps := runWithSeed (splitReplacements e.split before (textDiff before after)) e.splitSeed
    let reps := match e.permuteSeed? with
      | some seed => permute (runWithSeed (swapsToRandomOrder reps.size) seed) reps
      | none => reps
    toLspEdits? before reps = some (after, edits) := by
  revert he hbefore hafter hedits
  revert i e before after edits
  refine Except.of_eq_ok_of_triple h ?_
  vcgen [EditScript.replay] invariants
  · fun pref _ ys => ys.size = pref.length ∧ ∀ (k : Nat) (e : ScriptEdit ι)
      (before after : String) (y : Array Lean.Lsp.TextEdit),
      pref[k]? = some ((e, before, after), k) → ys[k]? = some y →
      let reps :=
        runWithSeed (splitReplacements e.split before (textDiff before after)) e.splitSeed
      let reps := match e.permuteSeed? with
        | some seed => permute (runWithSeed (swapsToRandomOrder reps.size) seed) reps
        | none => reps
      toLspEdits? before reps = some (after, y)
  with finish

open Std.WP in
/--
An edit script with a known genre profile replays exactly when its surface documents after each
edit can be computed.
-/
public theorem EditScript.exists_replay_eq_ok_iff [Repr ι] {s : EditScript ι}
    (hp : (profile? s.profile).isSome) :
    (∃ r, s.replay = .ok r) ↔ ∃ docs, s.editedDocs = .ok docs := by
  refine ⟨fun ⟨r, hr⟩ => by grind, fun ⟨docs, hdocs⟩ => ?_⟩
  let ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  refine (Except.exists_eq_ok_of_triple (P := fun _ => True) ?_).imp fun _ h => h.1
  vcgen [EditScript.replay] invariants
  · fun _ _ _ => True
  with finish
