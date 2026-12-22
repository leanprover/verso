/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoStem.InlineLean.Format

namespace Verso.Tests.VersoStem.Format

open Lean Fmt
open Verso.Stem.InlineLean

/-! Tests for the conversion of formatter documents to another width. -/

def cost : FmtCost where
  failureFallbackPenalty := 0
  overflowCost := 0
  overflowFallbackPenalty := 0
  heightCost := 1
  heightFallbackPenalty := 0

def word : Doc FmtCost := .costing cost (.text "abcdef")

/-- Two words on one line, or on two lines. Both branches share `word`. -/
def sample : Doc FmtCost :=
  .either (.append word (.append (.text " ") word)) (.append word (.append (.newline " ") word))

/-- Whether the first words of the two branches of `d` are the same node. -/
def firstWordsShared (d : Doc τ) : Bool :=
  match d with
  | .either (.append a _) (.append b _) => unsafe ptrEq a b
  | _ => false

def rendering (w W : Nat) (d : Doc (DefaultCost w W)) : Option String :=
  format? w W d (taintedResolution := false) |>.toOption |>.map (·.rendering)

/-! The conversion keeps the sharing of the document. -/

#guard firstWordsShared sample
#guard firstWordsShared (Doc.withWidth 100 200 sample)

/-! At width 100, the converted document renders as the original. -/

#guard rendering 100 200 (Doc.withWidth 100 200 sample) == rendering 100 200 sample
#guard rendering 100 200 sample == some "abcdef abcdef"

/-! At a smaller width, the converted document renders at that width. -/

#guard rendering 8 200 (Doc.withWidth 8 200 sample) == some "abcdef\nabcdef"
