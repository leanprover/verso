/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import all VersoGen.Server.Basic
import VersoTests.VersoGen.Helpers

set_option doc.verso true

/-!
Tests of the order in which the language server answers requests while it elaborates a document.
A command of a {lit}`lean` block pauses until the test creates a pause file, and the test sends
requests about commands before it. A failure means that a request about finished commands waits
for a later command.
-/

open Lean Lean.Lsp Errata VersoGen.Server

open Verso.Tests.VersoGen (skipped)

namespace Verso.Tests.VersoGen.RequestOrder

/-- Waits until the file {name}`file` exists, for at most {name}`ms` milliseconds. -/
def appears (file : System.FilePath) (ms : Nat) : IO Bool := do
  for _ in 0...(ms / 50) do
    if ← file.pathExists then return true
    IO.sleep 50
  file.pathExists

/--
A document in the manual genre with a {lit}`lean` block that defines {lit}`oak`, followed by a
{lit}`lean` block with a theorem and a command that creates the file {name}`started` and then waits
until the pause file {name}`pauseFile` exists.
-/
def pausedDoc (started pauseFile : System.FilePath) : String :=
  "import VersoManual\nopen Verso.Genre Manual Verso.Stem.InlineLean\n\n#doc (Manual) \"Pauses\" =>\n\n\
  ```lean\ndef oak : Nat := 5\n```\n\n\
  ```lean\ntheorem early : 1 + 1 = 2 := by\n  rfl\n\n\
  #eval show IO Unit from do\n  \
    IO.FS.writeFile " ++ started.toString.quote ++ " \"\"\n  \
    while !(← System.FilePath.pathExists " ++ pauseFile.toString.quote ++ ") do IO.sleep 20\n\
  ```\n"

/--
Tests that the language server answers requests about finished commands while a later command of
the document is paused: a hover on a definition in an earlier {lit}`lean` block, and the proof state
of a theorem before the paused command in the same block.
-/
@[test]
def answeredWhilePaused : Test := do
  if ← skipped then return
  let dir := scratchDir "." "request-order"
  IO.FS.createDirAll dir
  let dir ← IO.FS.realPath dir
  let (started, pauseFile) := (dir / "started", dir / "pause")
  for f in [started, pauseFile] do
    discard <| (IO.FS.removeFile f).toBaseIO
  let text := pausedDoc started pauseFile
  let lines := (text.splitOn "\n").toArray
  let some oakLine := lines.findIdx? (·.startsWith "def oak")
    | failHere "the document defines oak"
  let some rflLine := lines.findIdx? (·.trimAscii.startsWith "rfl")
    | failHere "the document has a proof"
  let answers ← withServer "." #[] fun server => do
    let doc ← server.openDoc (dir / "Pauses.lean") text
    -- The pause file is created however the requests end, so that the server can shut down.
    try
      unless ← appears started 120000 do
        throw <| IO.userError "the paused command didn't start within two minutes"
      let textDocument : TextDocumentIdentifier := { uri := doc.uri }
      let client ← read
      -- The response to a request, or the error as JSON, if it arrives within 30 seconds
      let within (act : ClientM (Except ResponseError Json)) : IO (Option Json) :=
        finishesWithin 30000 do
          match ← act.run client with
          | .ok j => return j
          | .error e => return Json.mkObj [("error", toJson e)]
      let hover ← within <| server.request? "textDocument/hover"
        ({ textDocument, position := ⟨oakLine, 4⟩ } : HoverParams)
      let goal ← within <| server.request? "$/lean/plainGoal"
        ({ textDocument, position := ⟨rflLine, 2⟩ } : PlainGoalParams)
      IO.FS.writeFile pauseFile ""
      doc.wait
      return (hover, goal)
    catch e =>
      IO.FS.writeFile pauseFile ""
      throw e
  let (hover, goal) := answers
  match hover with
  | some h => assertTrue (h.compress.contains "oak : Nat") s!"the hover names oak: {h.compress}"
  | none => failHere "the hover is answered within 30 seconds while the command is paused"
  match goal with
  | some g => assertTrue (g.compress.contains "1 + 1 = 2") s!"the proof state: {g.compress}"
  | none => failHere "the proof state is answered within 30 seconds while the command is paused"
