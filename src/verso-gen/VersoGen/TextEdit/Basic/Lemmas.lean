/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.TextEdit.Basic
import all VersoGen.TextEdit.Basic
import all VersoUtil.Diff.Lemmas
import VersoGen.TextEdit.String
import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

/-!
The replacements of {name}`VersoGen.TextEdit.textDiff` are in document order and have positions in
the old text. Made in the old text, they turn it into the new text.
-/

namespace VersoGen.TextEdit

open String Verso.Diff Std.WP

/--
Proves equations of positions that are sums and differences of byte sizes of strings, characters and
slices.
-/
scoped macro "grind_pos" : tactic => `(tactic| grind [Pos.Raw.ext_iff, Pos.Raw.byteIdx_add_string,
  Pos.Raw.byteIdx_add_char, Pos.Raw.byteIdx_add_slide, Pos.Raw.byteIdx_offsetBy,
  Pos.Raw.byteIdx_unoffsetBy, utf8ByteSize_append, utf8ByteSize_empty, utf8ByteSize_singleton,
  Slice.utf8ByteSize_copy, byteIdx_rawEndPos, Pos.Raw.byteIdx_zero, utf8ByteSize_push,
  appendSlice_eq])

@[local grind =]
theorem Pos.Raw.add_append {p : Pos.Raw} {u v : String} : p + (u ++ v) = p + u + v := by
  grind_pos

@[local grind =]
theorem Pos.Raw.add_empty {p : Pos.Raw} : p + "" = p := by
  grind_pos

/-- A replacement applies exactly when its positions are valid and in order. -/
public theorem Replacement.apply?_eq_some_iff {r : Replacement} {s t : String} :
    r.apply? s = some t ↔ ∃ (hstart : r.start.IsValid s) (hstop : r.stop.IsValid s),
      r.start ≤ r.stop ∧ t = s.extract s.startPos (s.pos r.start hstart) ++ r.text ++
        s.extract (s.pos r.stop hstop) s.endPos := by
  rw [apply?]
  split <;> grind

@[simp, grind =]
public theorem applyAll?_cons {text : String} {r : Replacement} {rs : List Replacement} :
    applyAll? text (r :: rs) = (r.apply? text).bind (applyAll? · rs) := by
  simp only [applyAll?, List.foldlM_cons]
  rfl

/--
Replacements {name}`reps` in document order, each with positions in the text before all of them,
turn {name}`old` into {name}`new`. The positions are counted from {name}`off`, the position at which
{name}`old` starts.
-/
@[expose] public def TurnsInto (off : Pos.Raw) (old : String) (reps : List Replacement)
    (new : String) : Prop :=
  match reps with
  | [] => new = old
  | r :: rs => ∃ u d rest new', old = u ++ d ++ rest ∧ r.start = off + u ∧
      r.stop = r.start + d ∧ TurnsInto r.stop rest rs new' ∧ new = u ++ r.text ++ new'

public theorem TurnsInto.append_right {off : Pos.Raw} {x x' y : String} {A : List Replacement}
    (h : TurnsInto off x A x') : TurnsInto off (x ++ y) A (x' ++ y) := by
  induction A generalizing off x x' with grind [TurnsInto, append_assoc]

public theorem TurnsInto.append_left {off : Pos.Raw} {u y y' : String} {B : List Replacement}
    (h : TurnsInto (off + u) y B y') : TurnsInto off (u ++ y) B (u ++ y') := by
  cases B with
  | nil => grind [TurnsInto]
  | cons r rs =>
    let ⟨v, d, rest, new', hold, _⟩ := h
    exists u ++ v, d, rest, new'
    grind [TurnsInto, append_assoc]

public theorem TurnsInto.append {off : Pos.Raw} {x x' y y' : String} {A B : List Replacement}
    (hA : TurnsInto off x A x') (hB : TurnsInto (off + x) y B y') :
    TurnsInto off (x ++ y) (A ++ B) (x' ++ y') := by
  induction A generalizing off x x' with grind [TurnsInto, TurnsInto.append_left, append_assoc]

public theorem TurnsInto.single {off : Pos.Raw} {d : String} {r : Replacement}
    (hs : r.start = off) (he : r.stop = off + d) : TurnsInto off d [r] r.text := by
  exists "", d, "", ""
  grind [TurnsInto, empty_append, append_empty]

public theorem TurnsInto.split {off : Pos.Raw} {old new : String} {A C : List Replacement}
    (h : TurnsInto off old (A ++ C) new) :
    ∃ x y x' y', old = x ++ y ∧ new = x' ++ y' ∧ TurnsInto off x A x' ∧
      TurnsInto (off + x) y C y' := by
  induction A generalizing off old new with
  | nil => exists "", old, "", new
  | cons r rs ih =>
    obtain ⟨u, d, rest, new', rfl, hs, he, hrest, rfl⟩ := h
    obtain ⟨x, y, x', y', rfl, rfl, hx, hy⟩ := ih hrest
    exists u ++ d ++ x, y, u ++ r.text ++ x', y'
    grind [TurnsInto, append_assoc]

/--
Two consecutive replacements are, together with the text between them, one replacement that turns
the same text into the same result.
-/
theorem TurnsInto.merge {off : Pos.Raw} {old new : String} {prev r : Replacement}
    {B : List Replacement} (h : TurnsInto off old (prev :: r :: B) new) :
    ∃ a u rest, old = a ++ u ++ rest ∧ prev.stop = off + a ∧ r.start = off + a + u ∧
      TurnsInto off old ({ prev with stop := r.stop, text := prev.text ++ u ++ r.text } :: B)
        new := by
  obtain ⟨u0, d1, rest1, new1, rfl, hs1, he1, ⟨u1, d2, rest2, new2, rfl, hs2, he2, hB, rfl⟩,
    rfl⟩ := h
  refine ⟨u0 ++ d1, u1, d2 ++ rest2, ?_, ?_, ?_, u0, d1 ++ u1 ++ d2, rest2, new2, ?_⟩ <;>
    grind [append_assoc]

public theorem Replacement.apply?_eq_some_iff_append {r : Replacement} {s t : String} :
    r.apply? s = some t ↔ ∃ a d b, s = a ++ d ++ b ∧ r.start = a.rawEndPos ∧
      r.stop = (a ++ d).rawEndPos ∧ t = a ++ r.text ++ b := by
  rw [apply?_eq_some_iff]
  constructor
  · rintro ⟨hstart, hstop, hle, rfl⟩
    have hP := (s.pos r.start hstart).splits
    have hQ := (s.pos r.stop hstop).splits
    obtain ⟨d, hQd, hPd⟩ := (hP.le_iff_exists_eq_append hQ).1 (Pos.le_iff.2 hle)
    rw [hPd] at hP
    rw [hQd] at hQ
    exact ⟨_, d, _, hP.eq_append.trans append_assoc.symm, hP.offset_eq_rawEndPos,
      hQ.offset_eq_rawEndPos, by rw [Pos.Splits.extract_startPos hP, Pos.Splits.extract_endPos hQ]⟩
  · rintro ⟨a, d, b, rfl, hstart, hstop, rfl⟩
    have h₁ : r.start.IsValid (a ++ d ++ b) := by
      rw [hstart, append_assoc]
      exact Pos.Raw.isValid_rawEndPos.append_right _
    have h₂ : r.stop.IsValid (a ++ d ++ b) := hstop ▸ Pos.Raw.isValid_rawEndPos.append_right _
    have hP : ((a ++ d ++ b).pos r.start h₁).Splits a (d ++ b) := ⟨append_assoc, hstart⟩
    have hQ : ((a ++ d ++ b).pos r.stop h₂).Splits (a ++ d) b := ⟨rfl, hstop⟩
    exact ⟨h₁, h₂, by simp [hstart, hstop, Pos.Raw.le_iff], by
      rw [Pos.Splits.extract_startPos hP, Pos.Splits.extract_endPos hQ]⟩

public theorem Replacement.apply?_append {r : Replacement} {a d b : String}
    (hstart : r.start = a.rawEndPos) (hstop : r.stop = (a ++ d).rawEndPos) :
    r.apply? (a ++ d ++ b) = some (a ++ r.text ++ b) :=
  apply?_eq_some_iff_append.2 ⟨a, d, b, rfl, hstart, hstop, rfl⟩

@[simp, grind =]
public theorem applyAll?_nil {text : String} : applyAll? text [] = some text := by
  simp only [applyAll?, List.foldlM_nil]
  rfl

@[simp, grind =]
public theorem applyAll?_append {text : String} {A B : List Replacement} :
    applyAll? text (A ++ B) = (applyAll? text A).bind (applyAll? · B) := by
  simp only [applyAll?, List.foldlM_append]
  rfl

public theorem applyAll?_reverse_of_turnsInto {pre old new post : String}
    {reps : List Replacement} (h : TurnsInto pre.rawEndPos old reps new) :
    applyAll? (pre ++ old ++ post) reps.reverse = some (pre ++ new ++ post) := by
  induction reps generalizing pre old new with
  | nil => simp_all [TurnsInto]
  | cons r rs ih =>
    obtain ⟨u, d, rest, new', rfl, hs, he, hrest, rfl⟩ := h
    have hstart : r.start = (pre ++ u).rawEndPos := by grind_pos
    have hstop : r.stop = (pre ++ u ++ d).rawEndPos := by grind_pos
    have := ih (pre := pre ++ u ++ d) (hstop ▸ hrest)
    have := Replacement.apply?_append (b := new' ++ post) hstart hstop
    simp_all [append_assoc]

/-! # Characters -/

def originalChars (pref : List (Action × Char)) : String := ofList (pref.filterMap originalElem?)

def editedChars (pref : List (Action × Char)) : String := ofList (pref.filterMap editedElem?)

@[simp] theorem originalChars_nil : originalChars [] = "" := rfl

@[simp] theorem editedChars_nil : editedChars [] = "" := rfl

@[simp] theorem originalChars_append_skip {pref : List (Action × Char)} {c : Char} :
    originalChars (pref ++ [(.skip, c)]) = (originalChars pref).push c := by
  simp [originalChars, ofList_append]

@[simp] theorem originalChars_append_delete {pref : List (Action × Char)} {c : Char} :
    originalChars (pref ++ [(.delete, c)]) = (originalChars pref).push c := by
  simp [originalChars, ofList_append]

@[simp] theorem originalChars_append_insert {pref : List (Action × Char)} {c : Char} :
    originalChars (pref ++ [(.insert, c)]) = originalChars pref := by
  simp [originalChars]

@[simp] theorem editedChars_append_skip {pref : List (Action × Char)} {c : Char} :
    editedChars (pref ++ [(.skip, c)]) = (editedChars pref).push c := by
  simp [editedChars, ofList_append]

@[simp] theorem editedChars_append_delete {pref : List (Action × Char)} {c : Char} :
    editedChars (pref ++ [(.delete, c)]) = editedChars pref := by
  simp [editedChars]

@[simp] theorem editedChars_append_insert {pref : List (Action × Char)} {c : Char} :
    editedChars (pref ++ [(.insert, c)]) = (editedChars pref).push c := by
  simp [editedChars, ofList_append]

@[simp] theorem originalChars_diff {old new : String} :
    originalChars (diff (old.foldl Array.push #[]) (new.foldl Array.push #[])).toList = old := by
  simp [originalChars, filterMap_diff_of_lawfulBEq, foldl_eq_foldl_toList]

@[simp] theorem editedChars_diff {old new : String} :
    editedChars (diff (old.foldl Array.push #[]) (new.foldl Array.push #[])).toList = new := by
  simp [editedChars, filterMap_diff_of_lawfulBEq, foldl_eq_foldl_toList]

/-- The invariant of {name}`charDiff`'s loop after the diff entries {name}`pref`. -/
def CharWalk (base : Pos.Raw) (pref : List (Action × Char)) (out : Array Replacement)
    (pos : Pos.Raw) (cur : Option Replacement) : Prop :=
  let r := cur.getD { start := pos, stop := pos, text := "" }
  ∃ x x' D, TurnsInto base x out.toList x' ∧ originalChars pref = x ++ D ∧
    editedChars pref = x' ++ r.text ∧ r.start = base + x ∧ r.stop = pos ∧ pos = r.start + D

@[local grind ←]
theorem CharWalk.start {base : Pos.Raw} : CharWalk base [] #[] base none :=
  ⟨"", "", "", rfl, rfl, rfl, by grind_pos, rfl, by grind_pos⟩

@[local grind <=]
theorem CharWalk.skip_none {base pos : Pos.Raw} {pref : List (Action × Char)}
    {out : Array Replacement} {c : Char} {cur : Option Replacement}
    (h : CharWalk base pref out pos cur) (hcur : ∀ r, cur = some r → False) :
    CharWalk base (pref ++ [(.skip, c)]) out (pos + c) none := by
  obtain rfl := Option.eq_none_iff_forall_ne_some.2 hcur
  obtain ⟨x, x', D, ht, hO, hN, hs, -, hpos⟩ := h
  obtain rfl : D = "" := utf8ByteSize_eq_zero_iff.1 (by grind_pos)
  exact ⟨x.push c, x'.push c, "", by simpa using ht.append_right (y := singleton c), by simp [hO],
    by simpa using hN,
    by grind_pos, rfl, by grind_pos⟩

@[local grind ←]
theorem CharWalk.skip_some {base pos : Pos.Raw} {pref : List (Action × Char)}
    {out : Array Replacement} {c : Char} {r : Replacement}
    (h : CharWalk base pref out pos (some r)) :
    CharWalk base (pref ++ [(.skip, c)]) (out.push r) (pos + c) none := by
  obtain ⟨x, x', D, ht, hO, hN, hs, he, hpos⟩ := h
  have hr := TurnsInto.single hs (by rw [he, hpos, hs])
  exact ⟨(x ++ D).push c, (x' ++ r.text).push c, "",
    by simpa using (ht.append hr).append_right (y := singleton c), by simp [hO], by simp [hN],
    by grind_pos, rfl, by grind_pos⟩

@[local grind ←]
theorem CharWalk.delete {base pos : Pos.Raw} {pref : List (Action × Char)}
    {out : Array Replacement} {c : Char} {cur : Option Replacement}
    (h : CharWalk base pref out pos cur) :
    let r := cur.getD { start := pos, stop := pos, text := "" }
    CharWalk base (pref ++ [(.delete, c)]) out (pos + c) (some { r with stop := r.stop + c }) := by
  obtain ⟨x, x', D, ht, hO, hN, hs, he, hpos⟩ := h
  exact ⟨x, x', D.push c, ht, by simp [hO], by simpa using hN, hs, by simp [he], by grind_pos⟩

@[local grind ←]
theorem CharWalk.insert {base pos : Pos.Raw} {pref : List (Action × Char)}
    {out : Array Replacement} {c : Char} {cur : Option Replacement}
    (h : CharWalk base pref out pos cur) :
    let r := cur.getD { start := pos, stop := pos, text := "" }
    CharWalk base (pref ++ [(.insert, c)]) out pos (some { r with text := r.text.push c }) := by
  obtain ⟨x, x', D, ht, hO, hN, hs, he, hpos⟩ := h
  exact ⟨x, x', D, ht, by simpa using hO, by simp [hN], hs, he, hpos⟩

@[local grind →]
theorem CharWalk.finish {base pos : Pos.Raw} {old new : String} {out : Array Replacement}
    {cur : Option Replacement}
    (h : CharWalk base (diff (old.foldl Array.push #[]) (new.foldl Array.push #[])).toList out pos
      cur) :
    TurnsInto base old (match cur with | some r => out.push r | none => out).toList new := by
  obtain ⟨x, x', D, ht, hO, hN, hs, he, hpos⟩ := h
  simp only [originalChars_diff, editedChars_diff] at hO hN
  subst hO hN
  cases cur with
  | none =>
    obtain rfl : D = "" := utf8ByteSize_eq_zero_iff.1 (by grind_pos)
    simpa using ht
  | some r => simpa using ht.append (TurnsInto.single hs (by rw [he, hpos, hs]))

theorem turnsInto_charDiff (base : Pos.Raw) (old new : String) :
    TurnsInto base old (charDiff base old new).toList new := by
  generalize h : charDiff base old new = r
  apply Id.of_run_eq_wp h (fun r => TurnsInto base old r.toList new)
  vcgen [charDiff] invariants
  · fun pref _ (out, pos, cur) => CharWalk base pref out pos cur
  with finish

/-! # Lines -/

def originalLines (pref : List (Action × Slice)) : String :=
  String.join ((pref.filterMap originalElem?).map Slice.copy)

def editedLines (pref : List (Action × Slice)) : String :=
  String.join ((pref.filterMap editedElem?).map Slice.copy)

@[simp] theorem originalLines_nil : originalLines [] = "" := join_nil

@[simp] theorem editedLines_nil : editedLines [] = "" := join_nil

@[simp] theorem originalLines_append_skip {pref : List (Action × Slice)} {l : Slice} :
    originalLines (pref ++ [(.skip, l)]) = originalLines pref ++ l.copy := by
  simp [originalLines, join_append, join_cons, join_nil]

@[simp] theorem originalLines_append_delete {pref : List (Action × Slice)} {l : Slice} :
    originalLines (pref ++ [(.delete, l)]) = originalLines pref ++ l.copy := by
  simp [originalLines, join_append, join_cons, join_nil]

@[simp] theorem originalLines_append_insert {pref : List (Action × Slice)} {l : Slice} :
    originalLines (pref ++ [(.insert, l)]) = originalLines pref := by
  simp [originalLines, List.filterMap_cons]

@[simp] theorem editedLines_append_skip {pref : List (Action × Slice)} {l : Slice} :
    editedLines (pref ++ [(.skip, l)]) = editedLines pref ++ l.copy := by
  simp [editedLines, join_append, join_cons, join_nil]

@[simp] theorem editedLines_append_delete {pref : List (Action × Slice)} {l : Slice} :
    editedLines (pref ++ [(.delete, l)]) = editedLines pref := by
  simp [editedLines, List.filterMap_cons]

@[simp] theorem editedLines_append_insert {pref : List (Action × Slice)} {l : Slice} :
    editedLines (pref ++ [(.insert, l)]) = editedLines pref ++ l.copy := by
  simp [editedLines, join_append, join_cons, join_nil]

@[simp] theorem originalLines_diff {old new : String} :
    originalLines (diff (old.splitInclusive '\n').toArray
      (new.splitInclusive '\n').toArray).toList = old := by
  rw [originalLines, (filterMap_diff (fun _ _ => Slice.beq_eq_true_iff) _ _).1,
    Std.Iter.toList_toArray, join_splitInclusive]

@[simp] theorem editedLines_diff {old new : String} :
    editedLines (diff (old.splitInclusive '\n').toArray
      (new.splitInclusive '\n').toArray).toList = new := by
  rw [editedLines, (filterMap_diff (fun _ _ => Slice.beq_eq_true_iff) _ _).2,
    Std.Iter.toList_toArray, join_splitInclusive]

/-- The invariant of {name}`textDiff`'s loop after the diff entries {name}`pref`. -/
def LineWalk (pref : List (Action × Slice)) (out : Array Replacement) (pos : Pos.Raw)
    (hunk : Option (Pos.Raw × String × String)) : Prop :=
  match hunk.getD (pos, "", "") with
  | (start, o, n) => ∃ x x', TurnsInto 0 x out.toList x' ∧ originalLines pref = x ++ o ∧
    editedLines pref = x' ++ n ∧ start = (0 : Pos.Raw) + x ∧ pos = start + o

theorem LineWalk.flush {pref : List (Action × Slice)} {out : Array Replacement} {pos : Pos.Raw}
    {hunk : Option (Pos.Raw × String × String)} (h : LineWalk pref out pos hunk) :
    TurnsInto 0 (originalLines pref)
      (match (generalizing := false) hunk with
        | some (start, o, n) => out ++ charDiff start o n
        | none => out).toList (editedLines pref) ∧
      pos = (0 : Pos.Raw) + originalLines pref := by
  rcases hunk with _ | ⟨start, o, n⟩ <;> obtain ⟨x, x', ht, hO, hN, hs, hpos⟩ := h <;>
    rw [hO, hN]
  · exact ⟨by simpa using ht, by grind_pos⟩
  · exact ⟨by simpa using ht.append (hs ▸ turnsInto_charDiff start o n), by grind_pos⟩

theorem LineWalk.skip {pref : List (Action × Slice)} {out : Array Replacement} {pos : Pos.Raw}
    {hunk : Option (Pos.Raw × String × String)} {l : Slice} (h : LineWalk pref out pos hunk) :
    LineWalk (pref ++ [(.skip, l)])
      (match (generalizing := false) hunk with
        | some (start, o, n) => out ++ charDiff start o n
        | none => out)
      (pos + l) none := by
  let ⟨ht, hpos⟩ := h.flush
  exact ⟨originalLines pref ++ l.copy, editedLines pref ++ l.copy, ht.append_right, by simp,
    by simp, by grind_pos, by grind_pos⟩

theorem LineWalk.delete {pref : List (Action × Slice)} {out : Array Replacement} {pos : Pos.Raw}
    {hunk : Option (Pos.Raw × String × String)} {l : Slice} (h : LineWalk pref out pos hunk) :
    let (start, o, n) := hunk.getD (pos, "", "")
    LineWalk (pref ++ [(.delete, l)]) out (pos + l) (some (start, o ++ l, n)) := by
  rcases hunk with _ | ⟨start, o, n⟩ <;> obtain ⟨x, x', ht, hO, hN, hs, hpos⟩ := h <;>
    exact ⟨x, x', ht, by simp [hO, append_assoc], by simpa using hN, hs, by grind_pos⟩

theorem LineWalk.insert {pref : List (Action × Slice)} {out : Array Replacement} {pos : Pos.Raw}
    {hunk : Option (Pos.Raw × String × String)} {l : Slice} (h : LineWalk pref out pos hunk) :
    let (start, o, n) := hunk.getD (pos, "", "")
    LineWalk (pref ++ [(.insert, l)]) out pos (some (start, o, n ++ l)) := by
  rcases hunk with _ | ⟨start, o, n⟩ <;> obtain ⟨x, x', ht, hO, hN, hs, hpos⟩ := h <;>
    exact ⟨x, x', ht, by simpa using hO, by simp [hN, append_assoc], hs, hpos⟩

/-! # Merging -/

/--
Merging a replacement into the previous one, with the text between them, keeps the result of the
replacements.
-/
@[local grind <=]
theorem TurnsInto.merge_back {old new : String} {out : Array Replacement} {prev r : Replacement}
    {suff : List Replacement} (h : TurnsInto 0 old (out.toList ++ r :: suff) new)
    (hback : out.back? = some prev) :
    let between := old.slice! (old.pos! prev.stop) (old.pos! r.start)
    TurnsInto 0 old
      ((out.pop.push { prev with stop := r.stop, text := prev.text ++ between ++ r.text }).toList ++
        suff) new := by
  intro between
  obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.1 hback
  simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨x, y, x', y', rfl, rfl, hx, hy⟩ := h.split
  obtain ⟨a, u, rest, rfl, hstop, hstart, hm⟩ := hy.merge
  simp only [between, Array.pop_push, Array.toList_push, List.append_assoc, List.cons_append,
    List.nil_append, appendSlice_eq]
  rw [hstop, hstart, show (0 : Pos.Raw) + x + a = (x ++ a).rawEndPos by grind_pos,
    show (x ++ a).rawEndPos + u = (x ++ a ++ u).rawEndPos by grind_pos,
    show x ++ (a ++ u ++ rest) = x ++ a ++ u ++ rest by simp only [append_assoc],
    copy_slice!_pos!]
  simpa only [append_assoc] using hx.append hm

theorem turnsInto_mergeClose {old new : String} {gap : Nat} {reps : Array Replacement}
    (h : TurnsInto 0 old reps.toList new) :
    TurnsInto 0 old (mergeClose old gap reps).toList new := by
  generalize hm : mergeClose old gap reps = m
  apply Id.of_run_eq_wp hm (fun m => TurnsInto 0 old m.toList new)
  vcgen [mergeClose] invariants
  · fun _ suff out => TurnsInto 0 old (out.toList ++ suff) new
  with finish

/-! # Texts -/

theorem LineWalk.finish {pos : Pos.Raw} {old new : String} {out : Array Replacement}
    {hunk : Option (Pos.Raw × String × String)}
    (h : LineWalk (diff (old.splitInclusive '\n').toArray
      (new.splitInclusive '\n').toArray).toList out pos hunk) :
    TurnsInto 0 old (mergeClose old 4
      (match (generalizing := false) hunk with
        | some (start, o, n) => out ++ charDiff start o n
        | none => out)).toList new := by
  simpa using turnsInto_mergeClose h.flush.1

@[local grind ←]
theorem LineWalk.start : LineWalk [] #[] 0 none :=
  ⟨"", "", rfl, by simp, by simp, by grind_pos, by grind_pos⟩

@[local grind ←]
theorem LineWalk.skip_some {pref : List (Action × Slice)} {out : Array Replacement}
    {pos start : Pos.Raw} {o n : String} {l : Slice} (h : LineWalk pref out pos (some (start, o, n))) :
    LineWalk (pref ++ [(.skip, l)]) (out ++ charDiff start o n) (pos + l) none :=
  h.skip

@[local grind <=]
theorem LineWalk.skip_none {pref : List (Action × Slice)} {out : Array Replacement} {pos : Pos.Raw}
    {hunk : Option (Pos.Raw × String × String)} {l : Slice} (h : LineWalk pref out pos hunk)
    (hhunk : ∀ x, hunk = some x → False) :
    LineWalk (pref ++ [(.skip, l)]) out (pos + l) none := by
  obtain rfl := Option.eq_none_iff_forall_ne_some.2 hhunk
  exact h.skip

@[local grind →]
theorem LineWalk.finish_some {pos start : Pos.Raw} {old new o n : String}
    {out : Array Replacement}
    (h : LineWalk (diff (old.splitInclusive '\n').toArray
      (new.splitInclusive '\n').toArray).toList out pos (some (start, o, n))) :
    TurnsInto 0 old (mergeClose old 4 (out ++ charDiff start o n)).toList new :=
  h.finish

@[local grind <=]
theorem LineWalk.finish_none {pos : Pos.Raw} {old new : String} {out : Array Replacement}
    {hunk : Option (Pos.Raw × String × String)}
    (h : LineWalk (diff (old.splitInclusive '\n').toArray
      (new.splitInclusive '\n').toArray).toList out pos hunk)
    (hhunk : ∀ x, hunk = some x → False) :
    TurnsInto 0 old (mergeClose old 4 out).toList new := by
  obtain rfl := Option.eq_none_iff_forall_ne_some.2 hhunk
  exact h.finish

attribute [local grind ←] LineWalk.delete LineWalk.insert

/--
The replacements of {name}`textDiff` are in document order, have positions in the old text, and turn
it into the new text.
-/
public theorem turnsInto_textDiff (old new : String) :
    TurnsInto 0 old (textDiff old new).toList new := by
  generalize h : textDiff old new = r
  apply Id.of_run_eq_wp h (fun r => TurnsInto 0 old r.toList new)
  vcgen [textDiff] invariants
  · fun pref _ (out, pos, hunk) => LineWalk pref out pos hunk
  with finish

/--
The replacements between two texts, applied one after the other from the last to the first, turn the
old text into the new text.
-/
@[simp]
public theorem applyAll?_reverse_textDiff (old new : String) :
    applyAll? old (textDiff old new).toList.reverse = some new := by
  simpa only [empty_append, append_empty] using
    applyAll?_reverse_of_turnsInto (pre := "") (post := "") (turnsInto_textDiff old new)

/-! # LSP Edits -/

@[simp]
public theorem map_fst_toLspEdits? {text : String} {reps : Array Replacement} :
    (toLspEdits? text reps).map Prod.fst = applyAll? text reps.toList := by
  rw [toLspEdits?, ← Array.foldlM_toList]
  generalize reps.toList = l
  generalize (#[] : Array Lean.Lsp.TextEdit) = edits
  induction l generalizing text edits with
  | nil => rfl
  | cons r rs ih => cases h : r.apply? text <;> simp_all <;> rfl

/--
Replacements that apply to a text one after the other have LSP edits, and the text that the
replacements give is the text that comes with those LSP edits.
-/
public theorem exists_toLspEdits?_eq_some {text fin : String} {reps : Array Replacement}
    (h : applyAll? text reps.toList = some fin) :
    ∃ edits, toLspEdits? text reps = some (fin, edits) := by
  have := map_fst_toLspEdits? (text := text) (reps := reps)
  grind [Option.map_eq_some_iff]

end VersoGen.TextEdit
