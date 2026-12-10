/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Command
public import Lean.Language.Lean
meta import Lean.Elab.Frontend
public meta import VersoTests.Incremental.DocsCommandSnapshots
public meta import VersoTests.Incremental.Promises

set_option doc.verso true

/-!
The promises with which tests pause the elaboration of a child of a document, and the readers of the
progress that the language server reports during the pause. Test modules import this module to pause
elaboration and read the snapshots of the paused document.
-/

namespace Verso.Tests.Incremental.Progress

open Lean Elab Command Language
open Verso.Tests.Incremental.DocsCommandSnapshots (serverOptions waitForAll)
open Verso.Tests.Incremental.Promises (waitInTime)

/--
The promises of the {lit}`pauseHere` role and the {lit}`pauseAfterChildren` directive: each of them
resolves the first when it pauses and then waits for the second. Neither pauses when the reference
is {name}`none`.
-/
public meta initialize pausePromises : IO.Ref (Option (IO.Promise Unit × IO.Promise Unit)) ←
  IO.mkRef none

/-- Resolves the first promise of {name}`pausePromises` and waits for the second. -/
public meta def pause : IO Unit := do
  if let some (started, resume) ← pausePromises.get then
    started.resolve ()
    discard <| IO.wait resume.result?

/--
The ranges that the language server reports as in progress for the snapshot task {name}`t`.

As in the language server, a finished task contributes the ranges of its children. A child's range
is limited to that of its parent, and a child that inherits its range takes its parent's.
-/
meta partial def inProgress (t : SnapshotTask SnapshotTree) : BaseIO (Array Syntax.Range) := do
  unless ← IO.hasFinished t.task do
    return match t.reportingRange with
      | .some r => #[r]
      | _ => #[]
  t.get.children.flatMapM fun c => inProgress { c with reportingRange :=
    match t.reportingRange, c.reportingRange with
    | .some r, .some r' =>
      let start := max r.start r'.start
      .some { start, stop := max start (min r.stop r'.stop) }
    | _, .some r' => .some r'
    | r, .inherit => r
    | _, _ => .skip }

/--
The ranges in progress for {name}`t`, sorted and with overlapping ranges merged, as the language
server reports them.
-/
public meta def progress (t : SnapshotTask SnapshotTree) : BaseIO (Array Syntax.Range) := do
  let ranges := (← inProgress t).qsort (·.start < ·.start)
  return ranges.foldl (init := #[]) fun rs r => match rs.back? with
    | some last =>
      if last.stop < r.start then rs.push r else rs.pop.push { last with stop := max last.stop r.stop }
    | none => rs.push r

/--
Waits for every snapshot task of the commands from {name}`cmd` on that a parsed command follows.
The elaboration of such a command is done, but its linters can still run, and the language server
shows them as in progress on the command's first line.
-/
meta partial def waitForEarlierCommands (cmd : Language.Lean.CommandParsedSnapshot) : IO Unit := do
  let some next := cmd.nextCmdSnap? | return
  unless ← IO.hasFinished next.task do return
  waitForAll (toSnapshotTree cmd.elabSnap)
  waitForEarlierCommands next.get

/--
The results of {name}`inspect` while Lean elaborates {name}`input`: one during each pause, and a
last one after the elaboration. {name}`inspect` receives the snapshot of the first command.

The {lit}`pauseHere` role, and anything else that reads {name}`pausePromises`, pauses the
elaboration {name}`pauses` times, in the order in which the pauses are reached. During a pause,
{name}`inspect` runs once the commands before the paused one are done.
-/
public meta def whilePaused (input : String) (pauses : Nat)
    (inspect : Lean.Language.Lean.CommandParsedSnapshot → IO α) : CommandElabM (Array α) := do
  let pairs ← (Array.range pauses).mapM fun _ => return (← IO.Promise.new, ← IO.Promise.new)
  pausePromises.set pairs[0]?
  try
    let first ← waitInTime (← Language.Lean.processCommands
      (Parser.mkInputContext input "Input.lean") {} (Command.mkState (← getEnv) {} (← serverOptions)))
    let mut shown := #[]
    for h : i in [0:pairs.size] do
      let (started, resume) := pairs[i]
      discard <| waitInTime started.result? s!"pause {i}"
      waitForEarlierCommands first
      shown := shown.push (← inspect first)
      pausePromises.set pairs[i + 1]?
      resume.resolve ()
    waitForAll (toSnapshotTree first)
    return shown.push (← inspect first)
  finally
    for (_, resume) in pairs do resume.resolve ()
    pausePromises.set none

/-- The lines of {name}`text` that the editor marks as in progress for the ranges {name}`ranges`. -/
public meta def markedLines (ranges : Array Syntax.Range) (text : String) : List Nat :=
  let fileMap := FileMap.ofString text
  let lines := ranges.toList.flatMap fun r =>
    let start := (fileMap.toPosition r.start).line
    List.range' start ((fileMap.toPosition r.stop).line + 1 - start)
  lines.eraseDups
