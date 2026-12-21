/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Language.Lean
public import Verso.Doc.Concrete.BlockOutline

set_option doc.verso true

/-!
The trace records of the Lean commands of a code block, which the trace class
`Elab.Verso.leanCode` reports each time the code block is elaborated. A record says which commands
Lean reused from the code block's previous elaboration and, in the first command that it elaborated
again, which tactics it reused. The fuzzer's reuse oracle reads the records.
-/

namespace Verso.Doc.Elab

open Lean Elab Language

/-- The trace record of a tactic step in a tactic sequence. -/
public structure TacticRecord where
  /-- The kind of the tactic's syntax. -/
  kind : SyntaxNodeKind
  /-- The byte position of the tactic's first character. -/
  start : Nat
  /-- The byte position after the tactic's last character, without the whitespace after it. -/
  stop : Nat
  /--
  Whether Lean reused the tactic's result from the code block's previous elaboration. The tactics of
  a reused command are reused, and those of the commands after the first one that Lean didn't reuse
  aren't. In that first command, a tactic that leaves the metavariable context unchanged counts as
  reused when the tactic before it is reused.
  -/
  reused : Bool
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The trace record of a Lean command of a code block. -/
public structure CommandRecord where
  /--
  The byte position where the command's text starts, which is where the text of the command before
  it ends, or the start of the code.
  -/
  start : Nat
  /--
  The byte position where the command's text ends, after the whitespace and comments that follow
  it. It is where the next command starts, or the end of the command's syntax when that is later,
  which happens after a parse error. Lean reuses a command only when this text and the text before
  it are unchanged.
  -/
  stop : Nat
  /-- Whether Lean reused the command from the code block's previous elaboration. -/
  reused : Bool
  /-- The tactic steps of the command's tactic sequences, at every depth, in source order. -/
  tactics : Array TacticRecord := #[]
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The trace record of the Lean commands of a code block. -/
public structure LeanCodeRecord where
  /--
  The date and time at which the code block was elaborated, to the microsecond, as the trace
  records of `Elab.Verso.blocks` give it. Each elaboration has a record of its own.
  -/
  elaborated : String
  /-- The commands, in order. The last one is the terminal command at the end of the code. -/
  commands : Array CommandRecord
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The prefix of the text of an `Elab.Verso.leanCode` trace message. -/
public def leanCodeTracePrefix : String := "[Elab.Verso.leanCode] "

/--
The {name}`LeanCodeRecord` that the text of an `Elab.Verso.leanCode` trace message gives, or
{name}`none` for any other message.
-/
public def leanCodeRecord? (msg : String) : Option LeanCodeRecord := do
  let value ← msg.dropPrefix? leanCodeTracePrefix
  (Json.parse value.copy >>= fromJson?).toOption

/--
The text of an `Elab.Verso.leanCode` trace message without what differs between two elaborations
that reuse different commands: the time, the tactics, and whether each command was reused. Other
messages are unchanged.
-/
public def stripLeanCodeReuse (msg : String) : String :=
  match leanCodeRecord? msg with
  | some r =>
    let commands := r.commands.map ({ · with reused := false, tactics := #[] })
    leanCodeTracePrefix ++ (toJson { r with elaborated := "", commands }).pretty
  | none => msg

private unsafe def samePtrUnsafe {α : Type} (a b : α) : Bool := ptrEq a b

/-- Whether {name}`a` and {name}`b` are the same object. -/
@[implemented_by samePtrUnsafe]
private opaque samePtr {α : Type} (a b : α) : Bool

/--
The tactic steps of the tactic sequences in {name}`stx`, at every depth, in source order. Steps
without a position in the source are left out.
-/
private partial def tacticSteps (stx : Syntax) : Array Syntax :=
  let steps :=
    if stx.isOfKind ``Parser.Tactic.tacticSeq1Indented then stx[0].getSepArgs
    else if stx.isOfKind ``Parser.Tactic.tacticSeqBracketed then stx[1].getSepArgs
    else #[]
  let here := steps.filter (·.getRange? (canonicalOnly := true) |>.isSome)
  let inner := stx.getArgs.flatMap tacticSteps
  -- A step's own sequences are inside it, so sorting by start keeps source order.
  (here ++ inner).qsort fun a b => a.getPos?.getD 0 < b.getPos?.getD 0

/--
The metavariable context after each tactic of an info tree with original syntax, by the tactic's
kind and range.
-/
private partial def tacticResults :
    InfoTree → Array (SyntaxNodeKind × Syntax.Range × MetavarContext)
  | .context _ t => tacticResults t
  | .node info children =>
    let here := match info with
      | .ofTacticInfo ti =>
        match ti.stx.getHeadInfo, ti.stx.getRange? with
        | .original .., some r => #[(ti.stx.getKind, r, ti.mctxAfter)]
        | _, _ => #[]
      | _ => #[]
    here ++ children.toArray.flatMap tacticResults
  | .hole _ => #[]

/--
The trace records of the tactic steps of the command syntax {name}`stx`. A step is reused when
{name}`reused` is true for its kind and range.
-/
private def tacticRecordsOf (stx : Syntax) (reused : SyntaxNodeKind → Syntax.Range → Bool) :
    Array TacticRecord :=
  tacticSteps stx |>.filterMap fun step => do
    let r ← step.getRange? (canonicalOnly := true)
    let kind := step.getKind
    return { kind, start := r.start.byteIdx, stop := r.stop.byteIdx, reused := reused kind r }

/--
The trace records of the tactic steps of the command {name}`cmd`. A step is reused when the info
tree of the command {name}`old?` has a tactic of the same kind and range with the same metavariable
context after it. A tactic that Lean runs again and that changes the metavariable context has a new
one.
-/
private def tacticRecords (cmd : Language.Lean.CommandParsedSnapshot)
    (old? : Option Language.Lean.CommandParsedSnapshot) : BaseIO (Array TacticRecord) := do
  let new := (← IO.wait cmd.elabSnap.infoTreeSnap.task).infoTree?.map tacticResults |>.getD #[]
  -- The old command's info tree is used when it is finished.
  let old ← match old? with
    | some o =>
      if ← IO.hasFinished o.elabSnap.infoTreeSnap.task then
        pure ((o.elabSnap.infoTreeSnap.task.get.infoTree?.map tacticResults).getD #[])
      else pure #[]
    | none => pure #[]
  return tacticRecordsOf cmd.stx fun kind r =>
    let at? (results : Array (SyntaxNodeKind × Syntax.Range × MetavarContext)) :=
      results.find? fun (k, r', _) => k == kind && r' == r
    match at? new, at? old with
    | some (_, _, m), some (_, _, m') => samePtr m m'
    | _, _ => false

/--
The commands of the previous elaboration that starts with {name}`first`, as far as they are parsed.
-/
private partial def parsedCommands (first : Language.Lean.CommandParsedSnapshot)
    (acc : Array Language.Lean.CommandParsedSnapshot := #[]) :
    BaseIO (Array Language.Lean.CommandParsedSnapshot) := do
  let acc := acc.push first
  match first.nextCmdSnap? with
  | some next => if ← IO.hasFinished next.task then parsedCommands next.task.get acc else return acc
  | none => return acc

/--
Reports the trace record ({name}`LeanCodeRecord`) of the commands {name}`commands` of a code block
in the trace class `Elab.Verso.leanCode`, at the range of the code from {name}`startPos` to
{name}`endPos`.

A command is reused when every command before it was reused and it has the elaboration of the
command at the same place in {name}`old?`. {name}`old?` is the first command of the code block's
previous elaboration. Every command has the records of its tactic steps.
-/
public def traceLeanCodeRecord (startPos endPos : String.Pos.Raw)
    (commands : Array Language.Lean.CommandParsedSnapshot)
    (old? : Option Language.Lean.CommandParsedSnapshot) : CoreM Unit := do
  unless ← isTracingEnabledFor `Elab.Verso.leanCode do return
  let old ← match old? with
    | some first => parsedCommands first
    | none => pure #[]
  let mut records := #[]
  let mut start := startPos
  let mut reusing := true
  for cmd in commands, i in 0...commands.size do
    -- Lean gives a reused command the old command's elaboration snapshot.
    let reused := reusing && old[i]?.any (samePtr ·.elabSnap cmd.elabSnap)
    let tactics ← if reusing && !reused then tacticRecords cmd old[i]?
      else pure (tacticRecordsOf cmd.stx fun _ _ => reused)
    reusing := reused
    -- After a parse error, the command's syntax can reach past the position where the next command
    -- starts, and Lean compares the syntax with its positions to decide whether to reuse it.
    let syntaxStop := match cmd.stx.getTrailingTailPos? with
      | some p => max p start
      | none => start
    let stop := if i + 1 == commands.size then endPos else max cmd.parserState.pos syntaxStop
    records := records.push { start := start.byteIdx, stop := stop.byteIdx, reused, tactics }
    start := stop
  let record : LeanCodeRecord := { elaborated := ← Concrete.elaborationTime, commands := records }
  withRef (Syntax.atom (.synthetic startPos endPos) "") do
    trace[Elab.Verso.leanCode] (toJson record).pretty

initialize registerTraceClass `Elab.Verso.leanCode
