/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.TextEdit.Split
import all VersoGen.TextEdit.Split
public import VersoGen.TextEdit.Basic.Lemmas
public import VersoGen.Random.Basic
import VersoGen.TextEdit.String
import VersoGen.Plausible.Lemmas
import VersoGen.Random.Basic.Lemmas
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
The splitting strategies keep the result of replacements: replacements in document order with
positions in the old text, split by any strategy and with any seed, turn the old text into the new
text when they are applied one after the other.
-/

namespace VersoGen.TextEdit

open String Std.WP Lean.Order Plausible VersoGen.Random

/-- The invariant of {name}`splitReplacements`'s loop. -/
def SplitInv (old new : String) (suff : List Replacement) (out : Array Replacement)
    (oldCursor cursor : Pos.Raw) : Prop :=
  ∃ O1 N1 restOld restNew, old = O1 ++ restOld ∧ oldCursor = O1.rawEndPos ∧
    TurnsInto oldCursor restOld suff restNew ∧ new = N1 ++ restNew ∧ cursor = N1.rawEndPos ∧
    applyAll? old out.toList = some (N1 ++ restOld)

/-- The invariant while {name}`splitReplacements` splits one replacement. -/
def SplitStep (old new : String) (suff : List Replacement) (cur : Replacement) (start : Pos.Raw)
    (out : Array Replacement) (T : String) : Prop :=
  ∃ N1 O1 u d rest new', old = O1 ++ u ++ d ++ rest ∧ cur.stop = (O1 ++ u ++ d).rawEndPos ∧
    TurnsInto cur.stop rest suff new' ∧ new = N1 ++ u ++ cur.text ++ new' ∧
    start = (N1 ++ u).rawEndPos ∧ applyAll? old out.toList = some (N1 ++ u ++ T ++ rest)

theorem SplitInv.init {old new : String} {reps : List Replacement} (h : TurnsInto 0 old reps new) :
    SplitInv old new reps #[] 0 0 :=
  ⟨"", "", old, new, by simp, rfl, h, by simp, rfl, by simp⟩

theorem SplitInv.start {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c : Pos.Raw} (h : SplitInv old new (cur :: suff) out oc c) :
    ∃ d, SplitStep old new suff cur ((cur.start.unoffsetBy oc).offsetBy c) out d ∧
      (cur.stop.unoffsetBy cur.start).offsetBy ((cur.start.unoffsetBy oc).offsetBy c) =
        (cur.start.unoffsetBy oc).offsetBy c + d := by
  obtain ⟨O1, N1, _, _, rfl, rfl, ⟨u, d, rest, new', rfl, hs, he, hrest, rfl⟩, rfl, rfl, happ⟩ := h
  refine ⟨d, ⟨N1, O1, u, d, rest, new', by simp only [append_assoc], ?_, hrest,
    by simp only [append_assoc], ?_, ?_⟩, ?_⟩
  · rw [he, hs]; grind_pos
  · rw [hs]; grind_pos
  · simpa only [append_assoc] using happ
  · rw [he, hs]; grind_pos

theorem SplitStep.finish {old new : String} {suff : List Replacement} {cur : Replacement}
    {start : Pos.Raw} {out : Array Replacement}
    (h : SplitStep old new suff cur start out cur.text) :
    SplitInv old new suff out cur.stop (start + cur.text) := by
  obtain ⟨N1, O1, u, d, rest, new', rfl, hstop, hrest, rfl, rfl, happ⟩ := h
  exact ⟨O1 ++ u ++ d, N1 ++ u ++ cur.text, rest, new', rfl, hstop, hrest,
    by simp only [append_assoc], by grind_pos, happ⟩

theorem SplitStep.push {old new : String} {suff : List Replacement} {cur : Replacement}
    {start : Pos.Raw} {out : Array Replacement} {X Y Z : String} {r : Replacement}
    (h : SplitStep old new suff cur start out (X ++ Y ++ Z)) (hs : r.start = start + X)
    (he : r.stop = start + X + Y) :
    SplitStep old new suff cur start (out.push r) (X ++ r.text ++ Z) := by
  obtain ⟨N1, O1, u, d, rest, new', hold, hstop, hrest, hnew, rfl, happ⟩ := h
  have := Replacement.apply?_append (a := N1 ++ u ++ X) (d := Y) (b := Z ++ rest) (by rw [hs]; grind_pos)
    (by rw [he]; grind_pos)
  exact ⟨N1, O1, u, d, rest, new', hold, hstop, hrest, hnew, rfl, by simp_all [append_assoc]⟩

theorem SplitInv.finish {old new : String} {out : Array Replacement} {oc c : Pos.Raw}
    (h : SplitInv old new [] out oc c) : applyAll? old out.toList = some new := by
  grind [SplitInv, TurnsInto]

theorem SplitStep.replace {old new : String} {suff : List Replacement} {cur : Replacement}
    {start : Pos.Raw} {out : Array Replacement} {d : String} {r : Replacement}
    (h : SplitStep old new suff cur start out d) (hs : r.start = start)
    (he : r.stop = start + d) : SplitStep old new suff cur start (out.push r) r.text := by
  have h' := SplitStep.push (X := "") (Z := "") (r := r)
    (by simpa only [empty_append, append_empty] using h) (by rw [hs]; grind_pos)
    (by rw [he]; grind_pos)
  simpa only [empty_append, append_empty] using h'

theorem SplitInv.wholeHunks {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c : Pos.Raw} (h : SplitInv old new (cur :: suff) out oc c) :
    let start := (cur.start.unoffsetBy oc).offsetBy c
    let stop := (cur.stop.unoffsetBy cur.start).offsetBy start
    SplitInv old new suff (out.push { start, stop, text := cur.text }) cur.stop
      (start + cur.text) := by
  let ⟨d, hd, hstop⟩ := h.start
  exact (hd.replace (r := ⟨_, _, cur.text⟩) rfl hstop).finish

theorem SplitInv.garbage {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c : Pos.Raw} {piece : String}
    (h : SplitInv old new (cur :: suff) out oc c) :
    let start := (cur.start.unoffsetBy oc).offsetBy c
    let stop := (cur.stop.unoffsetBy cur.start).offsetBy start
    SplitInv old new suff (((out.push { start, stop := start, text := piece }).push
      { start := start + piece, stop := stop + piece, text := cur.text }).push
      { start, stop := start + piece, text := "" }) cur.stop (start + cur.text) := by
  intro start stop
  let ⟨d, hd, hstop⟩ := h.start
  have h1 := SplitStep.push (X := "") (Y := "") (Z := d) (r := ⟨start, start, piece⟩)
    (by simpa only [empty_append] using hd) (by grind_pos) (by grind_pos)
  have h2 := SplitStep.push (X := piece) (Y := d) (Z := "")
    (r := ⟨start + piece, stop + piece, cur.text⟩)
    (by simpa only [empty_append, append_empty] using h1) rfl
    (by simp only [stop, start]; rw [hstop]; grind_pos)
  have h3 := SplitStep.push (X := "") (Y := piece) (Z := cur.text)
    (r := ⟨start, start + piece, ""⟩) (by simpa only [empty_append, append_empty] using h2)
    (by grind_pos) (by grind_pos)
  simpa only [empty_append] using h3.finish

theorem SplitInv.isValid_start {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c : Pos.Raw} (h : SplitInv old new (cur :: suff) out oc c) :
    cur.start.IsValid old := by
  obtain ⟨O1, _, _, _, rfl, rfl, ⟨u, d, rest, _, rfl, hs, -⟩, -⟩ := h
  exact Pos.Raw.isValid_iff_exists_append.2
    ⟨O1 ++ u, d ++ rest, by simp only [append_assoc], by rw [hs]; grind_pos⟩

theorem applyAll?_insert_remove {t piece : String} {q : Pos.Raw} (hq : q.IsValid t) :
    applyAll? t [⟨q, q, piece⟩, ⟨q, q + piece, ""⟩] = some t := by
  obtain ⟨a, b, rfl, rfl⟩ := Pos.Raw.isValid_iff_exists_append.1 hq
  have hins := Replacement.apply?_append (r := ⟨a.rawEndPos, a.rawEndPos, piece⟩) (d := "")
    (b := b) rfl (by grind_pos)
  have hrem := Replacement.apply?_append (r := ⟨a.rawEndPos, a.rawEndPos + piece, ""⟩)
    (d := piece) (b := b) rfl (by grind_pos)
  simp_all

theorem SplitInv.insert_remove {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c p : Pos.Raw} {piece : String}
    (h : SplitInv old new (cur :: suff) out oc c) (hp : p.IsValid old) (hle : cur.start ≤ p) :
    let typoPos := (p.unoffsetBy cur.start).offsetBy ((cur.start.unoffsetBy oc).offsetBy c)
    SplitInv old new (cur :: suff)
      ((out.push ⟨typoPos, typoPos, piece⟩).push ⟨typoPos, typoPos + piece, ""⟩) oc c := by
  intro typoPos
  obtain ⟨O1, N1, _, _, rfl, rfl, ⟨u, d, rest, new', rfl, hs, he, hrest, rfl⟩, rfl, rfl, happ⟩ :=
    h
  have hv : (p - O1).IsValid (u ++ d ++ rest) := by
    rcases Pos.Raw.isValid_append.1 hp with hv | hv
    · have h0 : p - O1 = 0 := by
        have := hv.le_rawEndPos
        grind [Pos.Raw.ext_iff, Pos.Raw.le_iff, Pos.Raw.byteIdx_sub_string, byteIdx_rawEndPos,
          Pos.Raw.byteIdx_add_string, Pos.Raw.byteIdx_zero]
      rw [h0]
      exact Pos.Raw.isValid_zero
    · exact hv.2
  have hq : typoPos.IsValid (N1 ++ (u ++ d ++ rest)) := by
    have := hv.append_left N1
    rwa [show N1 + (p - O1) = typoPos by
      grind [Pos.Raw.ext_iff, Pos.Raw.le_iff, Pos.Raw.byteIdx_sub_string,
        Pos.Raw.byteIdx_offsetBy, Pos.Raw.byteIdx_unoffsetBy, Pos.Raw.byteIdx_add_string,
        byteIdx_rawEndPos, Pos.Raw.byteIdx_string_add]] at this
  have hpair := applyAll?_insert_remove (piece := piece) hq
  exact ⟨O1, N1, _, _, rfl, rfl, ⟨u, d, rest, new', rfl, hs, he, hrest, rfl⟩, rfl, rfl, by
    simp only [Array.toList_push, List.append_assoc, List.singleton_append, applyAll?_append,
      happ, Option.bind_some, hpair]⟩

theorem le_lineEnd {s : String} {p : Pos.Raw} (hp : p.IsValid s) : p ≤ (lineEnd s p).offset := by
  have hle := hp.le_rawEndPos
  simp only [lineEnd, hle, dite_true]
  exact Pos.Raw.le_trans le_offset_posGE (Pos.le_iff.1 (Pos.le_find _ _))

theorem SplitInv.typo {old new : String} {cur : Replacement} {suff : List Replacement}
    {out : Array Replacement} {oc c : Pos.Raw} {piece : String} {atLineEnd : Bool}
    (h : SplitInv old new (cur :: suff) out oc c) :
    let start := (cur.start.unoffsetBy oc).offsetBy c
    let stop := (cur.stop.unoffsetBy cur.start).offsetBy start
    let pos := ((typoPos old cur.start atLineEnd).unoffsetBy cur.start).offsetBy start
    SplitInv old new suff (((out.push { start := pos, stop := pos, text := piece }).push
      { start := pos, stop := pos + piece, text := "" }).push
      { start, stop, text := cur.text }) cur.stop (start + cur.text) := by
  intro start stop pos
  have hstart := h.isValid_start
  have hp : (typoPos old cur.start atLineEnd).IsValid old ∧
      cur.start ≤ typoPos old cur.start atLineEnd := by
    cases atLineEnd
    · exact ⟨hstart, Pos.Raw.le_refl⟩
    · exact ⟨(lineEnd old cur.start).isValid, le_lineEnd hstart⟩
  exact (h.insert_remove (piece := piece) hp.1 hp.2).wholeHunks

/-- The invariant of the typing strategy's loop. -/
def TypingInv (old new : String) (suff : List Replacement) (cur : Replacement) (start : Pos.Raw)
    (out : Array Replacement) (pos : Pos.Raw) (chunkStart : cur.text.Pos) : Prop :=
  ∃ A B, chunkStart.Splits A B ∧ pos = start + A ∧ SplitStep old new suff cur start out A

theorem SplitInv.typingInv_delete {old new : String} {cur : Replacement}
    {suff : List Replacement} {out : Array Replacement} {oc c : Pos.Raw}
    (h : SplitInv old new (cur :: suff) out oc c) :
    TypingInv old new suff cur ((cur.start.unoffsetBy oc).offsetBy c)
      (out.push ⟨(cur.start.unoffsetBy oc).offsetBy c,
        (cur.stop.unoffsetBy cur.start).offsetBy ((cur.start.unoffsetBy oc).offsetBy c), ""⟩)
      ((cur.start.unoffsetBy oc).offsetBy c) cur.text.startPos := by
  let ⟨d, hd, hstop⟩ := h.start
  exact ⟨"", cur.text, cur.text.splits_startPos, by grind_pos, hd.replace rfl hstop⟩

theorem SplitInv.typingInv_of_not_lt {old new : String} {cur : Replacement}
    {suff : List Replacement} {out : Array Replacement} {oc c : Pos.Raw}
    (h : SplitInv old new (cur :: suff) out oc c)
    (hge : ¬(cur.start.unoffsetBy oc).offsetBy c <
      (cur.stop.unoffsetBy cur.start).offsetBy ((cur.start.unoffsetBy oc).offsetBy c)) :
    TypingInv old new suff cur ((cur.start.unoffsetBy oc).offsetBy c) out
      ((cur.start.unoffsetBy oc).offsetBy c) cur.text.startPos := by
  let ⟨d, hd, hstop⟩ := h.start
  obtain rfl : d = "" := utf8ByteSize_eq_zero_iff.1 (by
    simp only [hstop, Pos.Raw.lt_iff, Pos.Raw.byteIdx_add_string] at hge; grind)
  exact ⟨"", cur.text, cur.text.splits_startPos, by grind_pos, hd⟩

theorem TypingInv.finish {old new : String} {suff : List Replacement} {cur : Replacement}
    {start pos : Pos.Raw} {out : Array Replacement}
    (h : TypingInv old new suff cur start out pos cur.text.endPos) :
    SplitInv old new suff out cur.stop (start + cur.text) := by
  grind [TypingInv, splits_endPos_iff, SplitStep.finish]

theorem TypingInv.chunk {old new : String} {suff : List Replacement} {cur : Replacement}
    {start pos : Pos.Raw} {chunkStart : cur.text.Pos} {out : Array Replacement}
    {n : {a // 1 ≤ a ∧ a ≤ 4}} (h : TypingInv old new suff cur start out pos chunkStart)
    (hne : chunkStart ≠ cur.text.endPos) :
    let chunk := cur.text.extract chunkStart (chunkStart.nextn n.val)
    TypingInv old new suff cur start (out.push { start := pos, stop := pos, text := chunk })
        (pos + chunk) (chunkStart.nextn n.val) ∧
      (cur.text.extract (chunkStart.nextn n.val) cur.text.endPos).length <
        (cur.text.extract chunkStart cur.text.endPos).length := by
  let ⟨A, B, hs, hpos, hstep⟩ := h
  have hs' := hs.nextn n.val
  have hB : B = ofList (B.toList.take n.val) ++ ofList (B.toList.drop n.val) := by
    rw [← ofList_append, List.take_append_drop, ofList_toList]
  have hchunk := extract_eq_of_splits (hB ▸ hs) hs'
  have := SplitStep.push (X := A) (Y := "") (Z := "")
    (r := ⟨pos, pos, ofList (B.toList.take n.val)⟩) (by simpa only [append_empty] using hstep)
    (by grind_pos) (by grind_pos)
  refine ⟨⟨_, _, hs', by grind_pos, by simpa only [append_empty, hchunk] using this⟩, ?_⟩
  rw [Pos.Splits.extract_endPos hs, Pos.Splits.extract_endPos hs']
  grind [hs.eq_endPos_iff, length_ofList, ← length_toList, length_eq_zero_iff]

def typingInvariant (old new : String) (suff : List Replacement) (cur : Replacement)
    (start : Pos.Raw) : WhileInvariant (Array Replacement × Pos.Raw × cur.text.Pos)
      (ULift StdGen → ULift Nat → Prop) :=
  WhileInvariant.mk fun exit (out, pos, chunkStart) =>
    ⌜TypingInv old new suff cur start out pos chunkStart ∧
      (exit = true → chunkStart = cur.text.endPos)⌝

attribute [local grind unfold] typingInvariant
attribute [local grind ←] SplitInv.init SplitInv.wholeHunks SplitInv.garbage SplitInv.typo
  SplitInv.typingInv_delete
attribute [local grind →] SplitInv.finish TypingInv.finish SplitInv.typingInv_of_not_lt
local grind_pattern TypingInv.chunk =>
  TypingInv old new suff cur start out pos chunkStart, Subtype.val n

@[spec]
theorem splitReplacements_spec {old new : String} {s : SplitStrategy} {reps : Array Replacement}
    (h : TurnsInto 0 old reps.toList new) :
    ⦃⌜True⌝⦄ splitReplacements s old reps
    ⦃fun out => ⌜applyAll? old out.toList = some new⌝; ⊥⦄ := by
  vcgen [splitReplacements] invariants
  | inv1 => fun _ suff (out, oldCursor, cursor) => ⌜SplitInv old new suff out oldCursor cursor⌝
  | inv2 cur suff _ _ _ _ _ _ _ _ _ => typingInvariant old new suff cur start
  | inv3 cur _ _ _ _ _ _ _ _ _ _ => Variant.ofMeasure
      fun ((_, _, chunkStart) : Array Replacement × Pos.Raw × cur.text.Pos) =>
        (cur.text.extract chunkStart cur.text.endPos).length
  | inv4 cur suff _ _ _ _ _ _ _ _ _ => typingInvariant old new suff cur start
  | inv5 cur _ _ _ _ _ _ _ _ _ _ => Variant.ofMeasure
      fun ((_, _, chunkStart) : Array Replacement × Pos.Raw × cur.text.Pos) =>
        (cur.text.extract chunkStart cur.text.endPos).length
  with finish

/--
When replacements in document order with positions in the old text turn it into the new text, then
splitting them with any strategy and any seed gives replacements that, applied one after the other,
turn the old text into the new text.
-/
public theorem applyAll?_splitReplacements {old new : String} {reps : Array Replacement}
    (h : TurnsInto 0 old reps.toList new) (s : SplitStrategy) (seed : Nat) :
    applyAll? old (runWithSeed (splitReplacements s old reps) seed).toList = some new :=
  runWithSeed_of_triple_of_ok (splitReplacements_spec h)

/--
The replacements between two texts, split with any strategy and any seed, turn the old text into the
new text when they are applied one after the other.
-/
@[simp]
public theorem applyAll?_splitReplacements_textDiff (old new : String) (s : SplitStrategy)
    (seed : Nat) :
    applyAll? old (runWithSeed (splitReplacements s old (textDiff old new)) seed).toList =
      some new :=
  applyAll?_splitReplacements (turnsInto_textDiff old new) s seed

end VersoGen.TextEdit
