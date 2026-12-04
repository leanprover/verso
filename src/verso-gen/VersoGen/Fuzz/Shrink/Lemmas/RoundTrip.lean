/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink
import all VersoGen.Fuzz.Shrink.Lemmas.Basic
import all VersoGen.Fuzz.Shrink.Lemmas.Remap
import all VersoGen.Fuzz.Shrink.Lemmas.NodeIds
import all VersoGen.Edit.Basic
import VersoGen.Edit.Basic.Lemmas
import all VersoGen.Edit.Basic.Lemmas.NodeIds
import all VersoGen.Edit.Basic.Lemmas.Basic
import all VersoGen.Edit.Pass
import all VersoGen.Edit.Pass.Lemmas
import all VersoGen.Doc.Zipper
import all VersoGen.Doc.Basic
import VersoGen.Doc.Zipper.Lemmas
import VersoGen.Option
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Fuzz

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre

attribute [local grind =] next?_toStream_rco

/-! # Finding Target Nodes Again -/

theorem findTarget_eq_some_of_nextN {t : NodeId} :
    ∀ {n k : Nat} {z z' : Zipper NodeId}, z.nextN n = some z' → z'.focus.id = t →
      (∀ m < n, ∀ y, z.nextN m = some y → y.focus.id ≠ t) →
      findTarget t z k = some (k + n, z')
  | 0, k, z, z', hz, hid, _ => by
    cases hz
    grind [findTarget]
  | n + 1, k, z, z', hz, hid, hbefore => by
    rw [Zipper.nextN_succ'] at hz
    let ⟨y, hy, hrest⟩ := Option.bind_eq_some_iff.1 hz
    have := hbefore 0 (by grind) z rfl
    have := findTarget_eq_some_of_nextN (k := k + 1) hrest hid
      (fun m hm w hw => hbefore (m + 1) (by grind) w (by grind [Zipper.nextN_succ']))
    grind [findTarget]

/-! # Recomputing Indices for the Same Node IDs -/

theorem remapSibling_self {n n' : Node NodeId} {k : Nat} {se : SiblingEdit NodeId}
    (hnd : (n.children.map (·.id)).toList.Nodup) (happ : (se.shift k).apply n = some n') :
    remapSibling ⟨n.children.map (·.id), n.children.map (·.id)⟩ k k se = some se := by
  have helem {j : Nat} (hj : j < n.children.size) := Remap.elem_self hnd (i := j) (by grind)
  cases se <;> simp only [SiblingEdit.shift, SiblingEdit.apply, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at happ
  case insert i c =>
    obtain ⟨_, hg, -⟩ := happ
    simp [remapSibling, Remap.pos_self hnd (i := k + i) (by grind [of_guard_eq_some hg])]
  case delete => split at happ <;> simp_all [remapSibling]
  case wrap start stop c =>
    obtain ⟨_, hg, -⟩ := happ
    have hb := of_guard_eq_some hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp [remapSibling, Remap.range_self hnd hb.1 (by grind), show ¬k + start < k by grind,
      show ¬k + stop < k by grind]
  case deparent i =>
    obtain ⟨_, hget, -⟩ := happ
    simp [remapSibling, helem (j := k + i) (by grind)]
  case reparent i =>
    obtain ⟨_, -, _, hget, -⟩ := happ
    simp [remapSibling, helem (j := k + i) (by grind), helem (j := k + i + 1) (by grind), guard]

theorem remapContent_inlines_self {c c' : Array (Inline NodeId)} {ie : InlineEdit NodeId}
    (hnd : (c.map (·.id)).toList.Nodup) (happ : ie.apply c = some c') :
    remapContent ⟨c.map (·.id), c.map (·.id)⟩ (.inlines ie) = some (.inlines ie) := by
  have helem {j : Nat} (hj : j < c.size) := Remap.elem_self hnd (i := j) (by grind)
  cases ie <;> simp only [InlineEdit.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
  case editText | removeInline => grind [remapContent]
  case insertInline i _ =>
    obtain ⟨_, hg, -⟩ := happ
    simp [remapContent, Remap.pos_self hnd (i := i) (by grind [of_guard_eq_some hg])]
  case wrapInlines start stop _ =>
    obtain ⟨_, hg, -⟩ := happ
    have hb := of_guard_eq_some hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp [remapContent, Remap.range_self hnd hb.1 (by grind)]
  case unwrapInline i => by_cases hi : i < c.size <;> simp_all [remapContent]

section
open Std.WP

attribute [local grind =] contentIds
attribute [local spec] InlineEdit.apply_spec insertAt?_spec

theorem exists_apply_of_applyToNode_inlines {ie : InlineEdit NodeId} {n n' : Node NodeId}
    (h : (Edit.inlines ie).applyToNode n = some n') :
    ∃ c c', contentIds n = c.map (·.id) ∧ ie.apply c = some c' :=
  Option.of_eq_some_of_triple h (by vcgen [Edit.applyToNode] with finish)

theorem exists_lines_of_applyToNode_code {le : LineEdit NodeId} {n n' : Node NodeId}
    (h : (Edit.code le).applyToNode n = some n') :
    ∃ (lines : Array (Line NodeId)), contentIds n = lines.map (·.id) ∧
      le.start + le.count ≤ lines.size :=
  Option.of_eq_some_of_triple h (by vcgen [Edit.applyToNode] with finish)

theorem exists_para_of_apply_reference {re : ReferenceEdit NodeId} {z z' : Zipper NodeId}
    (h : re.apply z = some z') :
    ∃ (c : Array (Inline NodeId)), contentIds z.focus = c.map (·.id) ∧ re.index ≤ c.size :=
  Option.of_eq_some_of_triple h (by vcgen [ReferenceEdit.apply] with finish)

end

theorem rebuiltEdit_sibling_self {z z' : Zipper NodeId} {se : SiblingEdit NodeId}
    {split : TextEdit.SplitStrategy} {splitSeed : Nat} {permuteSeed? : Option Nat}
    (happ : (Edit.sibling se).apply z = some z') (hnd : (indexedIds z (.sibling se)).toList.Nodup) :
    rebuiltEdit ⟨z.focus.id, indexedIds z (.sibling se), .sibling se, split, splitSeed,
      permuteSeed?⟩ z = some (.sibling se) := by
  simp only [Edit.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
  obtain ⟨u, hup, ⟨n', hn'⟩, -, -⟩ := happ
  simp only [indexedIds, hup, Option.map_some, Option.getD_some] at hnd
  have hget := Zipper.getElem?_children_indexInParent hup
  have hidx : (u.focus.children.map (·.id)).idxOf? z.focus.id = some z.indexInParent := by
    have := idxOf?_getElem_of_nodup hnd (k := z.indexInParent) (by grind)
    grind
  simp [rebuiltEdit, indexedIds, hup, hidx, remapSibling_self hnd hn']

theorem rebuiltEdit_code_self {z z' : Zipper NodeId} {le : LineEdit NodeId}
    {split : TextEdit.SplitStrategy} {splitSeed : Nat} {permuteSeed? : Option Nat}
    (happ : (Edit.code le).apply z = some z') (hnd : (indexedIds z (.code le)).toList.Nodup) :
    rebuiltEdit ⟨z.focus.id, indexedIds z (.code le), .code le, split, splitSeed, permuteSeed?⟩ z =
      some (.code le) := by
  simp only [Edit.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
  obtain ⟨n, hn, -⟩ := happ
  let ⟨lines, hids, hle⟩ := exists_lines_of_applyToNode_code hn
  simp only [indexedIds, hids] at hnd
  rcases Nat.eq_zero_or_pos le.count with hz | hpos
  · simp only [rebuiltEdit, indexedIds, hids, remapContent, hz, beq_self_eq_true, ite_true,
      Remap.pos_self hnd (i := le.start) (by grind)]
    rw [← hz]
  · simp [rebuiltEdit, indexedIds, hids, remapContent, Nat.pos_iff_ne_zero.1 hpos,
      Remap.range_self hnd (s := le.start) (t := le.start + le.count) (by grind) (by grind)]

theorem rebuiltEdit_eq_self {z z' : Zipper NodeId} {e : Edit NodeId}
    {split : TextEdit.SplitStrategy} {splitSeed : Nat} {permuteSeed? : Option Nat}
    (happ : e.apply z = some z')
    (hnd : (indexedIds z e).toList.Nodup) :
    rebuiltEdit ⟨z.focus.id, indexedIds z e, e, split, splitSeed, permuteSeed?⟩ z = some e := by
  cases e
  case sibling se => exact rebuiltEdit_sibling_self happ hnd
  case contents se =>
    simp only [Edit.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
    obtain ⟨n', hn', -⟩ := happ
    simp only [indexedIds] at hnd
    simp [rebuiltEdit, indexedIds,
      remapSibling_self (k := 0) hnd (by rw [SiblingEdit.shift_zero]; exact hn')]
  case inlines ie =>
    simp only [Edit.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
    obtain ⟨n, hn, -⟩ := happ
    let ⟨c, c', hids, hc'⟩ := exists_apply_of_applyToNode_inlines hn
    simp only [rebuiltEdit, indexedIds, hids] at hnd ⊢
    exact remapContent_inlines_self hnd hc'
  case code le => exact rebuiltEdit_code_self happ hnd
  case reference re =>
    simp only [Edit.apply] at happ
    let ⟨c, hids, hle⟩ := exists_para_of_apply_reference happ
    simp only [indexedIds, hids] at hnd
    simp [rebuiltEdit, indexedIds, hids, remapContent,
      Remap.pos_self hnd (i := re.index) (by grind)]
  all_goals simp [rebuiltEdit, remapContent]

/-! # Recording and Rebuilding -/

/--
The targeted edit {name}`te` records the edit {name}`e` after the edits {name}`before` on
{name}`base`.
-/
def Recorded (p : GenreProfile) (base : Part NodeId) (before : List (ScriptEdit NodeId))
    (e : ScriptEdit NodeId) (te : TargetedEdit) : Prop :=
  ∃ z z' z'', replayZipper (.start base) (before.map fun e => ⟨e.steps, e.edit⟩) = some z ∧
    z.root.ids.Nodup ∧ z.nextN e.steps = some z' ∧ applyEdit p e.edit z' = some z'' ∧
    concretizeDocument p z''.root ≠ concretizeDocument p z'.root ∧
    te = ⟨z'.focus.id, indexedIds z' e.edit, e.edit, e.split, e.splitSeed, e.permuteSeed?⟩

theorem recorded_push {p : GenreProfile} {base : Part NodeId} {pref : List (ScriptEdit NodeId)}
    {out : Array TargetedEdit} {e : ScriptEdit NodeId} {te : TargetedEdit}
    (hlen : out.size = pref.length)
    (hall : ∀ i e te, pref[i]? = some e → out[i]? = some te → Recorded p base (pref.take i) e te)
    (hnew : Recorded p base pref e te) :
    ∀ i e' te', (pref ++ [e])[i]? = some e' → (out.push te)[i]? = some te' →
      Recorded p base ((pref ++ [e]).take i) e' te' := by
  intro i e' te' he ht
  rcases Nat.lt_or_ge i pref.length with hi | hi
  · simp only [Array.getElem?_push, List.getElem?_append] at he ht
    grind
  · grind

/--
The node IDs of the root part of {name}`z` and of the edits of {name}`s` from index {name}`k` on
have no duplicates.
-/
def NewIds (s : EditScript NodeId) (k : Nat) (z : Zipper NodeId) : Prop :=
  (z.root.ids ++ (s.edits.toList.drop k).flatMap fun e => e.edit.ids).Nodup

theorem nodup_root_ids_of_newIds {s : EditScript NodeId} {k : Nat} {z : Zipper NodeId}
    (h : NewIds s k z) : z.root.ids.Nodup :=
  (List.nodup_append.1 h).1

theorem newIds_start {s : EditScript NodeId} (h : duplicateId? s = none) :
    NewIds s 0 (.start s.base) := by
  simpa [NewIds, scriptIds, Zipper.start] using duplicateId?_eq_none_iff.1 h

theorem newIds_succ {p : GenreProfile} {s : EditScript NodeId} {k : Nat} {e : ScriptEdit NodeId}
    {z z' z'' : Zipper NodeId} (h : NewIds s k z) (he : s.edits[k]? = some e)
    (hnext : z.nextN e.steps = some z') (happ : applyEdit p e.edit z' = some z'') :
    NewIds s (k + 1) z'' := by
  have hdrop : s.edits.toList.drop k = e :: s.edits.toList.drop (k + 1) := by
    grind [List.drop_eq_getElem_cons]
  simp only [NewIds, List.nodup_iff_count, hdrop, List.flatMap_cons, List.count_append] at h ⊢
  intro x
  have := count_ids_applyEdit happ x
  grind

/-- The targeted script {name}`a` records the edit script {name}`s`. -/
def RecordsEdits (p : GenreProfile) (s : EditScript NodeId) (a : TargetedScript) : Prop :=
  a.base = s.base ∧ a.edits.size = s.edits.size ∧ ∀ i e te, s.edits[i]? = some e →
    a.edits[i]? = some te → Recorded p s.base (s.edits.toList.take i) e te

/--
The invariant of the loop of {name}`TargetedScript.ofScript` after the edits {name}`pref` of
{name}`s`.
-/
def RecordsPrefix (p : GenreProfile) (s : EditScript NodeId) (pref : List (ScriptEdit NodeId))
    (z : Zipper NodeId) (out : Array TargetedEdit) (r : Std.Iter (α := Std.Rxo.Iterator Nat) Nat) :
    Prop :=
  replayZipper (.start s.base) (pref.map fun e => ⟨e.steps, e.edit⟩) = some z ∧
    NewIds s pref.length z ∧ out.size = pref.length ∧
    r = Std.toStream (pref.length...s.edits.size) ∧
    ∀ i e te, pref[i]? = some e → out[i]? = some te → Recorded p s.base (pref.take i) e te

@[local grind ←]
theorem recordsPrefix_start {p : GenreProfile} {s : EditScript NodeId}
    (h : ∀ i, duplicateId? s = some i → False) :
    RecordsPrefix p s [] (.start s.base) #[] (Std.toStream (0...s.edits.size)) :=
  ⟨rfl, newIds_start (Option.eq_none_iff_forall_ne_some.2 h), rfl, rfl, by simp⟩

@[local grind →]
theorem recordsEdits_of_recordsPrefix {p : GenreProfile} {s : EditScript NodeId}
    {z : Zipper NodeId} {out : Array TargetedEdit} {r : Std.Iter (α := Std.Rxo.Iterator Nat) Nat}
    (h : RecordsPrefix p s s.edits.toList z out r) :
    RecordsEdits p s { base := s.base, edits := out } := by
  grind [RecordsPrefix, RecordsEdits]

@[local grind →]
theorem isSome_next?_of_recordsPrefix {p : GenreProfile} {s : EditScript NodeId}
    {pref suff : List (ScriptEdit NodeId)} {cur : ScriptEdit NodeId} {z : Zipper NodeId}
    {out : Array TargetedEdit} {r : Std.Iter (α := Std.Rxo.Iterator Nat) Nat}
    (h : RecordsPrefix p s pref z out r)
    (hlist : s.edits.toList = pref ++ cur :: suff) : (Std.Stream.next? r).isSome := by
  have := congrArg List.length hlist
  grind [RecordsPrefix]

@[local grind <=]
theorem recordsPrefix_push {p : GenreProfile} {s : EditScript NodeId}
    {pref suff : List (ScriptEdit NodeId)} {cur : ScriptEdit NodeId} {z z' z'' : Zipper NodeId}
    {out : Array TargetedEdit} {r r' : Std.Iter (α := Std.Rxo.Iterator Nat) Nat} {k : Nat}
    (h : RecordsPrefix p s pref z out r) (hlist : s.edits.toList = pref ++ cur :: suff)
    (hr : Std.Stream.next? r = some (k, r')) (hnext : z.nextN cur.steps = some z')
    (happ : applyEdit p cur.edit z' = some z'')
    (htext : ¬(concretizeDocument p z''.root == concretizeDocument p z'.root) = true) :
    RecordsPrefix p s (pref ++ [cur]) z'' (out.push ⟨z'.focus.id, indexedIds z' cur.edit,
      cur.edit, cur.split, cur.splitSeed, cur.permuteSeed?⟩) r' := by
  let ⟨hz, hnew, hlen, hr0, hall⟩ := h
  have he : s.edits[pref.length]? = some cur := by
    rw [← Array.getElem?_toList, hlist]
    simp
  refine ⟨?_, by simpa using newIds_succ hnew he hnext happ, by simp [hlen], by grind,
    recorded_push hlen hall ⟨_, z', z'', hz, nodup_root_ids_of_newIds hnew, hnext, happ,
      fun h => htext (beq_iff_eq.2 h), rfl⟩⟩
  simp [replayZipper_append, hz, hnext, apply_eq_some_of_applyEdit_eq_some happ]

open Std.WP in
theorem recorded_of_ofScript {p : GenreProfile} {s : EditScript NodeId} {a : TargetedScript}
    (h : TargetedScript.ofScript p s = .ok a) : RecordsEdits p s a := by
  refine Except.of_eq_wp h (fun r => ∀ a, r = .ok a → RecordsEdits p s a) ?_ a rfl
  vcgen [TargetedScript.ofScript] invariants
  · fun pref _ (z, out, r) => RecordsPrefix p s pref z out r
  with finish

attribute [local grind =] RecordsEdits

/-- The invariant of the loop of {name}`TargetedScript.toEdits` after {name}`n` targeted edits. -/
def RebuildsPrefix (s : EditScript NodeId) (n : Nat) (z : Zipper NodeId)
    (out : Array (ScriptEdit NodeId)) : Prop :=
  out.toList = s.edits.toList.take n ∧
    replayZipper (.start s.base) (out.toList.map fun e => ⟨e.steps, e.edit⟩) = some z

@[local grind ←]
theorem rebuildsPrefix_start {s : EditScript NodeId} {a : TargetedScript} (h : a.base = s.base) :
    RebuildsPrefix s 0 (.start a.base) #[] :=
  ⟨rfl, by rw [h]; rfl⟩

@[local grind →]
theorem eq_of_rebuildsPrefix {s : EditScript NodeId} {n : Nat} {z : Zipper NodeId}
    {out : Array (ScriptEdit NodeId)} (h : RebuildsPrefix s n z out) (hn : s.edits.size ≤ n) :
    out = s.edits :=
  Array.toList_inj.1 (by rw [h.1, List.take_of_length_le (by grind)])

theorem rebuildsPrefix_push {p : GenreProfile} {s : EditScript NodeId} {n : Nat}
    {z z' z'' : Zipper NodeId} {out : Array (ScriptEdit NodeId)} {e : ScriptEdit NodeId}
    (h : RebuildsPrefix s n z out) (he : s.edits[n]? = some e) (hnext : z.nextN e.steps = some z')
    (happ : applyEdit p e.edit z' = some z'') : RebuildsPrefix s (n + 1) z'' (out.push e) := by
  have := apply_eq_some_of_applyEdit_eq_some happ
  exact ⟨by simp [h.1, List.take_add_one, he], by simp [replayZipper_append, h.2, hnext, this]⟩

@[local grind →]
theorem rebuilt_of_recorded {p : GenreProfile} {s : EditScript NodeId} {a : TargetedScript}
    {pref suff : List TargetedEdit} {cur : TargetedEdit} {z : Zipper NodeId}
    {out : Array (ScriptEdit NodeId)} (hrec : RecordsEdits p s a)
    (hlist : a.edits.toList = pref ++ cur :: suff) (hinv : RebuildsPrefix s pref.length z out) :
    ∃ e z' z'', s.edits[pref.length]? = some e ∧
      cur = ⟨z'.focus.id, indexedIds z' e.edit, e.edit, e.split, e.splitSeed, e.permuteSeed?⟩ ∧
      z.nextN e.steps = some z' ∧ applyEdit p e.edit z' = some z'' ∧
      findTarget cur.target z = some (e.steps, z') ∧ rebuiltEdit cur z' = some e.edit ∧
      concretizeDocument p z''.root ≠ concretizeDocument p z'.root := by
  obtain ⟨-, hsize, hrec⟩ := hrec
  let ⟨e, he⟩ : ∃ e, s.edits[pref.length]? = some e :=
    Option.isSome_iff_exists.1 (by grind [congrArg List.length hlist])
  have hcur : a.edits[pref.length]? = some cur := by
    rw [← Array.getElem?_toList, hlist]
    simp
  obtain ⟨z₀, z', z'', hz, hdup, hnext, happ, hdiff, rfl⟩ := hrec _ e cur he hcur
  rw [← hinv.1, hinv.2, Option.some.injEq] at hz
  subst hz
  have hnd := nodup_indexedIds (e := e.edit)
    (by rw [Zipper.root_eq_of_nextN_eq_some hnext]; exact hdup)
  have hfirst : ∀ m < e.steps, ∀ y, z.nextN m = some y → y.focus.id ≠ z'.focus.id :=
    fun _ hm _ hy => Zipper.focus_id_ne_of_nextN hdup hy hnext hm
  refine ⟨e, z', z'', he, rfl, hnext, happ, ?_,
    rebuiltEdit_eq_self (apply_eq_some_of_applyEdit_eq_some happ) hnd, hdiff⟩
  simpa using findTarget_eq_some_of_nextN (k := 0) hnext rfl hfirst

@[local grind <=]
theorem rebuildsPrefix_push_of_rebuilt {p : GenreProfile} {s : EditScript NodeId}
    {a : TargetedScript} {pref suff : List TargetedEdit} {cur : TargetedEdit}
    {z z1 z'' : Zipper NodeId} {out : Array (ScriptEdit NodeId)} {steps : Nat} {edit : Edit NodeId}
    (hrec : RecordsEdits p s a) (hlist : a.edits.toList = pref ++ cur :: suff)
    (hinv : RebuildsPrefix s pref.length z out) (hf : findTarget cur.target z = some (steps, z1))
    (hedit : rebuiltEdit cur z1 = some edit) (happ : applyEdit p edit z1 = some z'') :
    RebuildsPrefix s (pref ++ [cur]).length z''
      (out.push ⟨steps, edit, cur.split, cur.splitSeed, cur.permuteSeed?⟩) := by
  obtain ⟨e, z', z₂, he, rfl, hnext, happ', hfind, hre, -⟩ := rebuilt_of_recorded hrec hlist hinv
  obtain ⟨rfl, rfl⟩ : steps = e.steps ∧ z1 = z' := by grind
  obtain rfl : edit = e.edit := by grind
  simpa using rebuildsPrefix_push hinv he hnext happ

open Std.WP in
/--
When the target nodes of an edit script's edits can be recorded, rebuilding the recorded edits for
the script's base surface document gives back the script's edits.
-/
public theorem toEdits_ofScript {p : GenreProfile} {s : EditScript NodeId} {a : TargetedScript}
    (h : TargetedScript.ofScript p s = .ok a) : a.toEdits p = s.edits := by
  have hrec := recorded_of_ofScript h
  generalize hr : a.toEdits p = r
  apply Id.of_run_eq_wp hr (fun r => r = s.edits)
  vcgen [TargetedScript.toEdits] invariants
  · fun pref _ (z, out) => RebuildsPrefix s pref.length z out
  with finish
