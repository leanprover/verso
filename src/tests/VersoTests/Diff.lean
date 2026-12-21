/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Lean.Util.Diff
import VersoUtil.Diff
import VersoGen.Edit.Script
import VersoGen.Doc.Concretize

set_option doc.verso true

/-!
A test of {name}`Verso.Diff.diff`, the copy of Lean's diff, against Lean's own. A failure means that
the generated LSP edits, and with them the reuse goldens, differ from those made with Lean's diff.
-/

open Errata VersoGen.Doc VersoGen.Edit

namespace Verso.Tests.Diff

def Action.ofLean : Lean.Diff.Action → Verso.Diff.Action
  | .insert => .insert
  | .delete => .delete
  | .skip => .skip

def checkSameAsLean [BEq α] [Hashable α] [Inhabited α] [ToString α] (original edited : Array α)
    (loc : Location := by exact here%) : TestM Unit :=
  let shown (d : Array (Verso.Diff.Action × α)) := d.map fun (act, x) => (act, toString x)
  assertBEq (loc := loc)
    (shown <| (Lean.Diff.diff original edited).map fun (act, x) => (Action.ofLean act, x))
    (shown <| Verso.Diff.diff original edited)

/--
The copy of Lean's diff gives the same actions as {name}`Lean.Diff.diff`. The cases are small
arrays and the lines and characters of generated documents before and after each generated edit.
-/
@[test]
def sameAsLean : Test := do
  result "small cases" do
    checkSameAsLean (#[] : Array Nat) #[]
    checkSameAsLean #[] #[1, 2]
    checkSameAsLean #[1, 2] #[]
    checkSameAsLean #[1, 2, 3] #[1, 2, 3]
    checkSameAsLean #[1, 2, 3] #[4, 5]
    checkSameAsLean #[1, 2, 1, 2, 1] #[2, 1, 2, 2, 1, 1]
    checkSameAsLean #[1, 2, 3, 9] #[1, 2, 4, 5, 9]
    checkSameAsLean #[1, 2, 7, 8, 9] #[1, 2, 9]
  for p in profiles do
    -- The texts before and after each edit of a generated edit script
    let edits (seed : Nat) : TestM (Array (String × String)) := do
      let docs ← IO.ofExcept (generateScript p {} seed 25).script.surfaceDocs
      let texts := docs.map (concretizeDocument p)
      return texts.zip (texts.extract 1)
    result s!"{p.name} lines" do
      for seed in [0:5] do
        for (before, after) in ← edits seed do
          checkSameAsLean (before.splitInclusive '\n').toArray (after.splitInclusive '\n').toArray
    result s!"{p.name} characters" do
      for seed in [0:5] do
        for (before, after) in ← edits seed do
          checkSameAsLean (before.foldl Array.push #[]) (after.foldl Array.push #[])
