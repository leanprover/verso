/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Oracle
import all VersoGen.Fuzz.Oracle

set_option doc.verso true

namespace VersoGen.Fuzz

open Verso.Doc.Concrete (BlockOutline BlockRange)
open Verso.Doc.Concrete.ReuseMeasure (sameChild)
open VersoGen.Genre (GenreProfile)

/--
The position given by {name}`commandStart` is the start of the text or the start of a top-level
block that starts before the edit position.
-/
public theorem commandStart_eq_zero_or_exists {blocks : Array BlockOutline}
    {editPos : String.Pos.Raw} :
    commandStart blocks editPos = 0 ∨
      ∃ b ∈ blocks, ∃ r, b.range? = some r ∧ r.start = commandStart blocks editPos ∧
        r.start < editPos := by
  simp only [commandStart]
  generalize hmax : (Array.max? _ : Option String.Pos.Raw) = m
  cases m <;> grind [Array.max?_eq_some_iff]

/--
Each top-level block that starts before the edit position starts at or before the position given by
{name}`commandStart`.
-/
public theorem le_commandStart {blocks : Array BlockOutline} {editPos : String.Pos.Raw}
    {b : BlockOutline} {r : BlockRange} (hb : b ∈ blocks) (hr : b.range? = some r)
    (hlt : r.start < editPos) : r.start ≤ commandStart blocks editPos := by
  simp only [commandStart]
  generalize hmax : (Array.max? _ : Option String.Pos.Raw) = m
  cases m <;> grind [Array.max?_eq_some_iff, Array.max?_eq_none_iff, Array.filter_eq_empty_iff]

/--
There are no violations by top-level blocks exactly when no top-level block that was elaborated
again has the range of a block of {name}`requiredReusedBlocks`.
-/
theorem blockViolations_eq_empty_iff {before : Array BlockOutline} {editPos : String.Pos.Raw}
    {oneEdit : Bool} {prev diags : Array Server.TextDiagnostic} :
    blockViolations before editPos oneEdit prev diags = #[] ↔
      ∀ b ∈ Server.blocksElaboratedAgain prev diags,
        ∀ r ∈ requiredReusedBlocks before editPos oneEdit,
          ¬(r.startPos = b.startPos ∧ r.stopPos = b.stopPos) := by
  grind [blockViolations, Array.filter_eq_empty_iff, Array.any_eq_true']

/--
There are no violations by children exactly when a trace record unchanged from {name}`prev` reports
each required child with its range and kind. When children are required as
{name}`childViolations` describes, children at a parse error and children that differ in an
intermediate state aren't required, and children are required along the order of elaboration;
otherwise the required children are those of {name}`requiredAcrossStates`.
-/
theorem childViolations_eq_empty_iff {profile : GenreProfile} {before : Array BlockOutline}
    {editPos : String.Pos.Raw}
    {oneEdit waited lspEdit : Bool} {prev diags : Array Server.TextDiagnostic}
    {intermediate : Array (Array Server.TextDiagnostic)} {states : Array (Array Lean.Syntax)}
    {changeEnd? : Option String.Pos.Raw} :
    childViolations profile before editPos oneEdit waited lspEdit prev diags intermediate states
        changeEnd? = #[] ↔
      ∀ r ∈ (if childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags then
          requiredReusedChildren profile before (Server.blocksElaboratedAgain prev diags) editPos
            (excluded := childViolations.excludedChild (childrenAtParseError prev diags editPos)
              (intermediateNodes intermediate))
            (order := childViolations.orderInStates editPos prev diags intermediate changeEnd?)
            (changeEnd? := changeEnd?)
        else requiredAcrossStates profile before prev diags editPos states changeEnd?),
        ∃ c ∈ Server.childrenReused prev diags,
          r.startPos = c.startPos ∧ r.stopPos = c.stopPos ∧ r.kind = c.kind := by
  grind [childViolations, sameChild, Array.filter_eq_empty_iff, Array.any_eq_true']

/--
The reuse oracle finds no violation exactly when no top-level block that was elaborated again has
the range of a block of {name}`requiredReusedBlocks`, there are no violations by children as
{name}`childViolations_eq_empty_iff` states them, Lean reused the commands and tactics of
{name}`leanCodeViolations`, and there are no pieces of extracted syntax or steps of
{name}`extractionViolations`.
-/
theorem reuseViolation?_eq_none_iff {profile : GenreProfile} {text : String}
    {before : Array BlockOutline}
    {editPos : String.Pos.Raw} {oneEdit lspEdit waited : Bool}
    {prev diags : Array Server.TextDiagnostic} {intermediate : Array (Array Server.TextDiagnostic)}
    {states : Array (Array Lean.Syntax)} {changeEnd? : Option String.Pos.Raw} :
    reuseViolation? profile text before editPos oneEdit prev diags lspEdit waited intermediate
        states changeEnd? = none ↔
      (∀ b ∈ Server.blocksElaboratedAgain prev diags,
        ∀ r ∈ requiredReusedBlocks before editPos oneEdit,
          ¬(r.startPos = b.startPos ∧ r.stopPos = b.stopPos)) ∧
      (∀ r ∈ (if childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags then
          requiredReusedChildren profile before (Server.blocksElaboratedAgain prev diags) editPos
            (excluded := childViolations.excludedChild (childrenAtParseError prev diags editPos)
              (intermediateNodes intermediate))
            (order := childViolations.orderInStates editPos prev diags intermediate changeEnd?)
            (changeEnd? := changeEnd?)
        else requiredAcrossStates profile before prev diags editPos states changeEnd?),
        ∃ c ∈ Server.childrenReused prev diags,
          r.startPos = c.startPos ∧ r.stopPos = c.stopPos ∧ r.kind = c.kind) ∧
      leanCodeViolations text before editPos changeEnd? prev diags intermediate
          (getsPreviousCode profile before editPos oneEdit waited lspEdit prev diags intermediate
            states changeEnd?)
          (childViolations.childrenRequired editPos oneEdit waited lspEdit prev diags) = #[] ∧
      extractionViolations profile before editPos oneEdit waited lspEdit prev diags intermediate
        states changeEnd? = #[] := by
  rw [← blockViolations_eq_empty_iff, ← childViolations_eq_empty_iff]
  grind [reuseViolation?, Array.isEmpty_iff]

/-- Every tactic that the reuse oracle requires ends before the edit. -/
theorem stop_lt_of_mem_requiredTactics {cmd : Verso.Doc.Elab.CommandRecord}
    {oldSteps : Array Verso.Doc.Elab.TacticRecord} {edit changeEnd oldEnd newEnd : Nat}
    {errors : Array Nat} {t : Verso.Doc.Elab.TacticRecord}
    (h : t ∈ requiredTactics cmd oldSteps edit changeEnd oldEnd newEnd errors) :
    t.stop < edit := by
  simp only [requiredTactics, Array.mem_filter] at h
  grind

/--
Every child that the reuse oracle requires after an edit sequence that the fuzzer didn't wait
between has a trace record with its range and kind before the sequence.
-/
theorem recorded_of_mem_requiredAcrossStates {profile : GenreProfile} {before : Array BlockOutline}
    {prev diags : Array Server.TextDiagnostic} {editPos : String.Pos.Raw}
    {states : Array (Array Lean.Syntax)} {changeEnd? : Option String.Pos.Raw} {r : BlockOutline}
    (h : r ∈ requiredAcrossStates profile before prev diags editPos states changeEnd?) :
    ∃ d ∈ prev, Server.isBlocksTrace d ∧
      ∃ c ∈ Verso.Doc.Concrete.ReuseMeasure.parseBlockChildTrace d.text,
      r.startPos = c.startPos ∧ r.stopPos = c.stopPos ∧ r.kind = c.kind := by
  grind [requiredAcrossStates, sameChild, Array.any_eq_true']

/-- Without the states of an edit sequence, the reuse oracle requires no child across them. -/
theorem requiredAcrossStates_no_states {profile : GenreProfile} {before : Array BlockOutline}
    {prev diags : Array Server.TextDiagnostic} {editPos : String.Pos.Raw} :
    requiredAcrossStates profile before prev diags editPos #[] = #[] := by
  simp [requiredAcrossStates, keptPath]
