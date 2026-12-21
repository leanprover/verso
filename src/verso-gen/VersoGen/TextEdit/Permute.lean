/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.TextEdit.Basic

set_option doc.verso true

/-!
Reordering of a sequence of replacements in a way that keeps the text that they give. Two
consecutive replacements are exchanged when neither touches the other, and their positions are
adjusted.
-/

namespace VersoGen.TextEdit

open String.Pos.Raw

/-! # Exchanging Two Replacements -/

/--
Exchanges two consecutive replacements. {name}`first` applies before {name}`second`, whose positions
are in the text that {name}`first` gives. The result applies the second replacement first and then
the first one. The second one's positions are in the text before {name}`first`, and the first one's
positions are in the text that the second one gives. The result is {name}`none` when the two
replacements touch or overlap.
-/
public def swap (first second : Replacement) : Option (Replacement × Replacement) :=
  let firstInsertedStop := first.start + first.text
  if firstInsertedStop < second.start then
    -- The second replacement is after the first one's new text, so before the first one it is
    -- after the first one's stop.
    let back (p : String.Pos.Raw) := (p.unoffsetBy firstInsertedStop).offsetBy first.stop
    some ({ second with start := back second.start, stop := back second.stop }, first)
  else if second.stop < first.start then
    -- The second replacement is before the first one, which moves by the second one's change.
    let shift (p : String.Pos.Raw) :=
      (p.unoffsetBy second.stop).offsetBy (second.start + second.text)
    some (second, { first with start := shift first.start, stop := shift first.stop })
  else none

/-! # Reordering a Sequence -/

/--
Exchanges the replacement at index {name}`i` with the next one using {name}`swap`. The sequence is
unchanged when {name}`swap` refuses the exchange or when there is no next replacement.
-/
def swapAt : (i : Nat) → List Replacement → List Replacement
  | 0, x :: y :: rest =>
    match swap x y with
    | some (y', x') => y' :: x' :: rest
    | none => x :: y :: rest
  | 0, l => l
  | _ + 1, [] => []
  | i + 1, x :: rest => x :: swapAt i rest

/--
Reorders a sequence of replacements by exchanges of consecutive replacements, so that it gives the
same text. Each element of {name}`swaps` is the index of a replacement to exchange with the next one
using {name}`swap`, and the exchanges are made in the order of {name}`swaps`. An exchange that
{name}`swap` refuses is skipped, so replacements that touch or overlap keep their relative order.
-/
public def permute (swaps : List Nat) (reps : Array Replacement) : Array Replacement :=
  (swaps.foldl (fun l i => swapAt i l) reps.toList).toArray
