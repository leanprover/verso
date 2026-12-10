/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.CoreM
public import Verso.Doc.Concrete.BlockOutline

set_option doc.verso true

/-!
The trace records of the pieces of extracted syntax and the steps of a directive with extraction.
The trace class `Elab.Verso.extraction` reports one each time a piece is elaborated or a step runs.
A reused piece or step reports its old record again, so the fuzzer's reuse oracle reads from the
records which pieces and steps were reused.
-/

namespace Verso.Doc.Elab

open Lean

/-- The trace record of a piece of extracted syntax or a step of a directive with extraction. -/
public structure ExtractionRecord where
  /--
  The date and time at which the piece was elaborated or the step ran, to the microsecond, as the
  trace records of `Elab.Verso.blocks` give it.
  -/
  elaborated : String
  /-- The place of the piece or step in the order of elaboration, counted from 0. -/
  place : Nat
  /-- The step's number in the directive's list of steps, or {name}`none` for a piece. -/
  step? : Option Nat := none
  /-- The kind of the piece's syntax, or the kind of a null node for a step. -/
  kind : SyntaxNodeKind
  /--
  The byte position of the first character of the piece, or of the directive's opening line for a
  step.
  -/
  start : Nat
  /--
  The byte position after the last character of the piece, or of the directive's opening line for a
  step.
  -/
  stop : Nat
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The prefix of the text of an `Elab.Verso.extraction` trace message. -/
public def extractionTracePrefix : String := "[Elab.Verso.extraction] "

/--
The {name}`ExtractionRecord` that the text of an `Elab.Verso.extraction` trace message gives, or
{name}`none` for any other message.
-/
public def extractionRecord? (msg : String) : Option ExtractionRecord := do
  let value ← msg.dropPrefix? extractionTracePrefix
  (Json.parse value.copy >>= fromJson?).toOption

/--
The text of an `Elab.Verso.extraction` trace message without the time, which differs between two
elaborations. Other messages are unchanged.
-/
public def stripExtractionTime (msg : String) : String :=
  match extractionRecord? msg with
  | some r => extractionTracePrefix ++ (toJson { r with elaborated := "" }).pretty
  | none => msg

/--
Reports the trace record of the piece of extracted syntax {name}`stx`, or of the step number
{name}`step?` of the directive whose opening line is {name}`stx`, at the place {name}`place` in the
order of elaboration.
-/
public def traceExtractionRecord (stx : Syntax) (place : Nat) (step? : Option Nat := none) :
    CoreM Unit := do
  unless ← isTracingEnabledFor `Elab.Verso.extraction do return
  let some range := stx.getRange? | return
  let record : ExtractionRecord := {
    elaborated := ← Concrete.elaborationTime, place, step?, kind := stx.getKind
    start := range.start.byteIdx, stop := range.stop.byteIdx }
  withRef (Syntax.atom (.synthetic range.start range.stop) "") do
    trace[Elab.Verso.extraction] (toJson record).pretty

initialize registerTraceClass `Elab.Verso.extraction
