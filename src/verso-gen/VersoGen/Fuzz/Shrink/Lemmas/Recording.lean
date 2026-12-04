/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink.Lemmas.Basic
import all VersoGen.Fuzz.Shrink.Lemmas.NodeIds
import all VersoGen.Fuzz.Shrink.Lemmas.RoundTrip
import all VersoGen.Fuzz.Shrink.Lemmas.Strategies
import VersoGen.Edit.Basic.Lemmas
import VersoGen.Except
import VersoGen.Option
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
{name (full := VersoGen.Fuzz.TargetedScript.ofScript)}`TargetedScript.ofScript` succeeds for the
fuzz run of every candidate executed by the shrinker, when it succeeds for the fuzz run from which
the candidate comes.
-/

namespace VersoGen.Fuzz

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre Std.WP

attribute [local grind =] next?_toStream_rco

/-! # The Node IDs of Rebuilt Edits -/

@[spec]
theorem Remap.elem_spec {r : Remap} {i : Nat} {Q : Nat → Prop} {E : Unit → Prop} :
    ⦃(∀ j, r.elem i = some j → Q j) ∧ (r.elem i = none → E ())⦄ r.elem i ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem Remap.range_spec {r : Remap} {s t : Nat} {Q : Nat × Nat → Prop} {E : Unit → Prop} :
    ⦃(∀ st, r.range s t = some st → Q st) ∧ (r.range s t = none → E ())⦄ r.range s t ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem idxOf?_spec [BEq α] {xs : Array α} {a : α} {Q : Nat → Prop} {E : Unit → Prop} :
    ⦃(∀ i, xs.idxOf? a = some i → Q i) ∧ (xs.idxOf? a = none → E ())⦄ xs.idxOf? a ⦃Q; E⦄ :=
  Option.triple_self

attribute [local grind =] SiblingEdit.ids Edit.ids InlineEdit.ids

@[local grind →]
theorem ids_of_remapSibling_eq_some {r : Remap} {o n : Nat} {e e' : SiblingEdit NodeId}
    (h : remapSibling r o n e = some e') : e'.ids = e.ids :=
  Option.of_eq_some_of_triple h (by cases e <;> vcgen [remapSibling] with finish)

@[local grind →]
theorem ids_of_remapContent_eq_some {r : Remap} {e e' : Edit NodeId}
    (h : remapContent r e = some e') : e'.ids = e.ids :=
  Option.of_eq_some_of_triple h (by vcgen [remapContent] with finish)

@[spec]
theorem remapSibling_spec {r : Remap} {o n : Nat} {e : SiblingEdit NodeId}
    {Q : SiblingEdit NodeId → Prop} {E : Unit → Prop} :
    ⦃(∀ e', remapSibling r o n e = some e' → Q e') ∧ (remapSibling r o n e = none → E ())⦄
      remapSibling r o n e ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem remapContent_spec {r : Remap} {e : Edit NodeId} {Q : Edit NodeId → Prop}
    {E : Unit → Prop} :
    ⦃(∀ e', remapContent r e = some e' → Q e') ∧ (remapContent r e = none → E ())⦄
      remapContent r e ⦃Q; E⦄ :=
  Option.triple_self

theorem ids_of_rebuiltEdit_eq_some {e : TargetedEdit} {z : Zipper NodeId} {edit : Edit NodeId}
    (h : rebuiltEdit e z = some edit) : edit.ids = e.edit.ids :=
  Option.of_eq_some_of_triple h (by vcgen [rebuiltEdit] with finish)

/-! # Chains of Edits -/

/--
The zipper after a list of edits from a zipper, or {name}`none` when an edit isn't reached by its
steps, doesn't apply or leaves the concretized text unchanged. A list of edits forms a chain from a
zipper when the result is a zipper.
-/
def chainEnd (p : GenreProfile) : Zipper NodeId → List (ScriptEdit NodeId) → Option (Zipper NodeId)
  | z, [] => some z
  | z, e :: es => do
    let z1 ← z.nextN e.steps
    let z2 ← applyEdit p e.edit z1
    guard (concretizeDocument p z2.root != concretizeDocument p z1.root)
    chainEnd p z2 es

theorem chainEnd_append {p : GenreProfile} {z : Zipper NodeId} {l l' : List (ScriptEdit NodeId)} :
    chainEnd p z (l ++ l') = (chainEnd p z l).bind (chainEnd p · l') := by
  induction l generalizing z with
  | nil => rfl
  | cons e l ih => simp [chainEnd, ih, Option.bind_assoc]

@[spec]
theorem Zipper.nextN_spec {z : Zipper NodeId} {n : Nat} {Q : Zipper NodeId → Prop}
    {E : Unit → Prop} :
    ⦃(∀ z', z.nextN n = some z' → Q z') ∧ (z.nextN n = none → E ())⦄ z.nextN n ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem applyEdit_spec {p : GenreProfile} {e : Edit NodeId} {z : Zipper NodeId}
    {Q : Zipper NodeId → Prop} {E : Unit → Prop} :
    ⦃(∀ z', applyEdit p e z = some z' → Q z') ∧ (applyEdit p e z = none → E ())⦄
      applyEdit p e z ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem chainEnd_spec {p : GenreProfile} {z : Zipper NodeId} {es : List (ScriptEdit NodeId)}
    {Q : Zipper NodeId → Prop} {E : Unit → Prop} :
    ⦃(∀ z', chainEnd p z es = some z' → Q z') ∧ (chainEnd p z es = none → E ())⦄
      chainEnd p z es ⦃Q; E⦄ :=
  Option.triple_self

theorem exists_of_chainEnd_cons {p : GenreProfile} {z : Zipper NodeId} {e : ScriptEdit NodeId}
    {es : List (ScriptEdit NodeId)} (h : (chainEnd p z (e :: es)).isSome) :
    ∃ z1 z2, z.nextN e.steps = some z1 ∧ applyEdit p e.edit z1 = some z2 ∧
      concretizeDocument p z2.root ≠ concretizeDocument p z1.root ∧
      (chainEnd p z2 es).isSome := by
  let ⟨_, h⟩ := Option.isSome_iff_exists.1 h
  rw [chainEnd.eq_2] at h
  exact Option.of_eq_some_of_triple h (by vcgen with finish)

/--
The invariant of the loop of {name}`TargetedScript.toEdits` after the targeted edits {name}`pref`.
-/
def RebuiltChain (p : GenreProfile) (b : TargetedScript) (pref : List TargetedEdit)
    (z : Zipper NodeId) (out : Array (ScriptEdit NodeId)) : Prop :=
  chainEnd p (.start b.base) out.toList = some z ∧
    ∃ l : List TargetedEdit, l.Sublist pref ∧ out.toList.map (·.edit.ids) = l.map (·.edit.ids)

@[local grind ←]
theorem rebuiltChain_skip {p : GenreProfile} {b : TargetedScript} {pref : List TargetedEdit}
    {cur : TargetedEdit} {z : Zipper NodeId} {out : Array (ScriptEdit NodeId)}
    (h : RebuiltChain p b pref z out) : RebuiltChain p b (pref ++ [cur]) z out := by
  grind [RebuiltChain, List.Sublist.trans, List.sublist_append_left]

@[local grind ←]
theorem rebuiltChain_start {p : GenreProfile} {b : TargetedScript} :
    RebuiltChain p b [] (.start b.base) #[] :=
  ⟨rfl, [], .slnil, rfl⟩

@[local grind <=]
theorem rebuiltChain_push {p : GenreProfile} {b : TargetedScript} {pref : List TargetedEdit}
    {cur : TargetedEdit} {z z1 z2 : Zipper NodeId} {out : Array (ScriptEdit NodeId)} {steps : Nat}
    {edit : Edit NodeId} (h : RebuiltChain p b pref z out)
    (hfind : findTarget cur.target z = some (steps, z1)) (hedit : rebuiltEdit cur z1 = some edit)
    (happ : applyEdit p edit z1 = some z2)
    (htext : ¬(concretizeDocument p z2.root == concretizeDocument p z1.root) = true) :
    RebuiltChain p b (pref ++ [cur]) z2
      (out.push ⟨steps, edit, cur.split, cur.splitSeed, cur.permuteSeed?⟩) := by
  let ⟨hz, l, hl, hids⟩ := h
  obtain ⟨hnext, -⟩ := nextN_eq_of_findTarget_eq_some hfind
  have hne : ¬concretizeDocument p z2.root = concretizeDocument p z1.root :=
    fun h => htext (beq_iff_eq.2 h)
  refine ⟨by simp [chainEnd_append, hz, chainEnd, hnext, happ, hne, guard], l ++ [cur],
    hl.append (.refl _), ?_⟩
  simp [hids, ids_of_rebuiltEdit_eq_some hedit]

open Std.WP in
theorem exists_rebuiltChain_toEdits (p : GenreProfile) (b : TargetedScript) :
    ∃ z, RebuiltChain p b b.edits.toList z (b.toEdits p) := by
  generalize h : b.toEdits p = r
  apply Id.of_run_eq_wp h (fun r => ∃ z, RebuiltChain p b b.edits.toList z r)
  vcgen [TargetedScript.toEdits] invariants
  · fun pref _ (z, out) => RebuiltChain p b pref z out
  with finish

theorem isSome_chainEnd_toEdits (p : GenreProfile) (b : TargetedScript) :
    (chainEnd p (.start b.base) (b.toEdits p).toList).isSome := by
  let ⟨_, hz, _⟩ := exists_rebuiltChain_toEdits p b
  simp [hz]

theorem exists_sublist_ids_toEdits (p : GenreProfile) (b : TargetedScript) :
    ∃ l : List TargetedEdit, l.Sublist b.edits.toList ∧
      (b.toEdits p).toList.map (·.edit.ids) = l.map (·.edit.ids) := by
  let ⟨_, _, hids⟩ := exists_rebuiltChain_toEdits p b
  exact hids

/-! # Recording Edit Scripts -/

/--
The invariant of the loop of {name}`TargetedScript.ofScript` after the edits {name}`pref` of
{name}`s`.
-/
def ChainPrefix (p : GenreProfile) (s : EditScript NodeId) (pref : List (ScriptEdit NodeId))
    (z : Zipper NodeId) (r : Std.Iter (α := Std.Rxo.Iterator Nat) Nat) : Prop :=
  chainEnd p (.start s.base) pref = some z ∧ r = Std.toStream (pref.length...s.edits.size)

@[local grind ←]
theorem chainPrefix_start {p : GenreProfile} {s : EditScript NodeId} :
    ChainPrefix p s [] (.start s.base) (Std.toStream (0...s.edits.size)) :=
  ⟨rfl, rfl⟩

@[local grind →]
theorem duplicateId?_eq_none_of_nodup {s : EditScript NodeId} (h : (scriptIds s).Nodup) :
    duplicateId? s = none :=
  duplicateId?_eq_none_iff.2 h

@[local grind →]
theorem chainPrefix_step {p : GenreProfile} {s : EditScript NodeId}
    {pref suff : List (ScriptEdit NodeId)} {cur : ScriptEdit NodeId} {z : Zipper NodeId}
    {r : Std.Iter (α := Std.Rxo.Iterator Nat) Nat}
    (hchain : (chainEnd p (.start s.base) s.edits.toList).isSome)
    (h : ChainPrefix p s pref z r) (hlist : s.edits.toList = pref ++ cur :: suff) :
    ∃ z1 z2, z.nextN cur.steps = some z1 ∧ applyEdit p cur.edit z1 = some z2 ∧
      concretizeDocument p z2.root ≠ concretizeDocument p z1.root ∧
      (Std.Stream.next? r).isSome := by
  let ⟨hz, _⟩ := h
  rw [hlist, chainEnd_append, hz] at hchain
  have := exists_of_chainEnd_cons (by simpa using hchain)
  have := congrArg List.length hlist
  grind [ChainPrefix]

@[local grind <=]
theorem chainPrefix_push {p : GenreProfile} {s : EditScript NodeId}
    {pref : List (ScriptEdit NodeId)} {cur : ScriptEdit NodeId} {z z1 z2 : Zipper NodeId}
    {r r' : Std.Iter (α := Std.Rxo.Iterator Nat) Nat} {k : Nat} (h : ChainPrefix p s pref z r)
    (hr : Std.Stream.next? r = some (k, r')) (hnext : z.nextN cur.steps = some z1)
    (happ : applyEdit p cur.edit z1 = some z2)
    (htext : ¬(concretizeDocument p z2.root == concretizeDocument p z1.root) = true) :
    ChainPrefix p s (pref ++ [cur]) z2 r' := by
  let ⟨hz, hr0⟩ := h
  have hne : concretizeDocument p z2.root ≠ concretizeDocument p z1.root :=
    fun h => htext (beq_iff_eq.2 h)
  exact ⟨by simp [chainEnd_append, hz, chainEnd, hnext, happ, hne, guard], by grind⟩

open Std.WP in
theorem exists_ofScript_eq_ok {p : GenreProfile} {s : EditScript NodeId}
    (hdup : (scriptIds s).Nodup) (hchain : (chainEnd p (.start s.base) s.edits.toList).isSome) :
    ∃ a, TargetedScript.ofScript p s = .ok a := by
  refine (Except.exists_eq_ok_of_triple (P := fun _ => True) ?_).imp fun _ h => h.1
  vcgen [TargetedScript.ofScript] invariants
  · fun pref _ (z, _, r) => ChainPrefix p s pref z r
  with finish

theorem duplicateId?_eq_none_of_ofScript {p : GenreProfile} {s : EditScript NodeId}
    {a : TargetedScript} (h : TargetedScript.ofScript p s = .ok a) : duplicateId? s = none := by
  cases hd : duplicateId? s with
  | none => rfl
  | some i =>
    simp only [TargetedScript.ofScript, hd] at h
    cases h

theorem nodup_ids_of_ofScript {p : GenreProfile} {s : EditScript NodeId} {a : TargetedScript}
    (h : TargetedScript.ofScript p s = .ok a) : a.ids.Nodup := by
  let ⟨hbase, hsize, hrec⟩ := recorded_of_ofScript h
  have hedits : a.edits.toList.map (·.edit) = s.edits.toList.map (·.edit) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, Array.getElem?_toList]
    cases he : s.edits[i]? with
    | none => simp [Array.getElem?_eq_none_iff.1 he, hsize]
    | some e =>
      have hi := (Array.getElem?_eq_some_iff.1 he).1
      let ⟨te, hte⟩ : ∃ te, a.edits[i]? = some te :=
        ⟨_, Array.getElem?_eq_getElem (by rw [hsize]; exact hi)⟩
      obtain ⟨_, _, _, -, -, -, -, -, rfl⟩ := hrec i e te he hte
      simp [hte]
  have hids : a.ids = scriptIds s := by
    simp only [TargetedScript.ids, scriptIds, hbase]
    congr 1
    simpa [List.flatMap_map, Function.comp_def] using congrArg (List.flatMap Edit.ids) hedits
  rw [hids]
  exact duplicateId?_eq_none_iff.1 (duplicateId?_eq_none_of_ofScript h)

theorem flatMap_sublist_flatMap {l l' : List α} (h : l.Sublist l') (f : α → List β) :
    (l.flatMap f).Sublist (l'.flatMap f) := by
  induction h with
  | slnil => simp
  | cons a _ ih => simpa using ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simpa using ih.append_left (f a)

theorem nodup_scriptIds_toEdits {p : GenreProfile} {b : TargetedScript} (hb : b.ids.Nodup)
    {s : EditScript NodeId} (hbase : s.base = b.base) (hedits : s.edits = b.toEdits p) :
    (scriptIds s).Nodup := by
  obtain ⟨l, hl, hids⟩ := exists_sublist_ids_toEdits p b
  have hflat : s.edits.toList.flatMap (·.edit.ids) = l.flatMap (·.edit.ids) := by
    simp only [List.flatMap_def, hedits]
    exact congrArg List.flatten hids
  have hsub : (scriptIds s).Sublist b.ids := by
    simp only [scriptIds, TargetedScript.ids, hbase, hflat]
    exact (flatMap_sublist_flatMap hl _).append_left _
  exact hsub.nodup hb

/--
When the target nodes of a fuzz run's edits can be recorded, so can those of the fuzz run of each
candidate that one of the shrinker's strategies gives for the recorded targeted script.
-/
theorem exists_ofScript_toRun {p : GenreProfile} {run : Run} {a : TargetedScript}
    (hrun : TargetedScript.ofScript p run.script = .ok a) {s : ShrinkStrategy}
    (hs : s ∈ strategies) {delay : Delay} {f : FailingSequence} {c : Candidate}
    (hc : c ∈ s a delay f) {r : Run} (hr : c.toRun p run = r) :
    ∃ a', TargetedScript.ofScript p r.script = .ok a' := by
  have hkeep := keepsIds_of_mem_strategies hs hc
  have hnodup : c.script.ids.Nodup := by grind [KeepsIds, nodup_ids_of_ofScript]
  subst hr
  refine exists_ofScript_eq_ok (nodup_scriptIds_toEdits hnodup Candidate.toRun_script_base
    Candidate.toRun_script_edits) ?_
  simpa using isSome_chainEnd_toEdits p c.script

end VersoGen.Fuzz
