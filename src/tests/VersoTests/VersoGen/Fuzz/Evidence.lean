/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoGen.Fuzz
import all VersoGen.Fuzz.Execute
import all VersoGen.Server.Basic

set_option doc.verso true

/-!
Tests of the copies of the servers' standard error that the fuzzer keeps after a failed execution.
When a test fails, the copy in the directory of a failed fuzz run can miss the last lines that a
server wrote, or a server can block while it writes to its standard error.
-/

open Lean Errata VersoGen.Server VersoGen.Fuzz

namespace Verso.Tests.VersoGen.Fuzz.Evidence

def evidenceDir : System.FilePath := scratchDir "." "fuzz-evidence"

/--
Runs a Lean program, started with {name}`spawnServer`, that writes {name}`count` copies of
{name}`line` to its standard error and exits at once. The result is what reached the stream given to
{name}`spawnServer` and what reached the file, both read after the process exited.
-/
def runStderrProgram (name line : String) (count : Nat) : IO (ByteArray × ByteArray) := do
  IO.FS.createDirAll evidenceDir
  let program := evidenceDir / s!"{name}.lean"
  let file := evidenceDir / s!"{name}.txt"
  IO.FS.writeFile program s!"def main : IO Unit := do\n  let err ← IO.getStderr\n  \
    for _ in 0...{count} do err.putStr {(line ++ "\n").quote}\n  \
    err.flush\n  IO.Process.exit 0\n"
  let buffer ← IO.mkRef {}
  let (child, copy) ←
    spawnServer { cmd := "lean", args := #["--run", program.toString] } (.ofBuffer buffer) file
  discard child.wait
  IO.ofExcept (← IO.wait copy.task)
  return ((← buffer.get).data, ← IO.FS.readBinFile file)

/--
Tests that the standard error of a server's process reaches both the file and the stream given to
{name}`spawnServer`, also when the process writes more than a pipe takes just before it exits.
-/
@[test]
def stderrCopied : Test := do
  let line := "Moss grows on the north side of the trees."
  let count := 1024 * 1024 / line.utf8ByteSize + 1
  let size := count * (line.utf8ByteSize + 1)
  -- A copy that stops reading leaves the process blocked on a full pipe.
  let some (out, written) ← finishesWithin 60000 (runStderrProgram "stderr-megabyte" line count)
    | failHere "the process exits within a minute"
  assertBEq size out.size
  assertBEq size written.size

/--
Tests that {name}`StderrCopy.finish` waits for the server's last line, or ends the file with a note
when its deadline passes first, and that the file doesn't change after it returns. A line that the
server wrote before the deadline is in the file.
-/
@[test]
def stderrCopyFinished : Test := do
  IO.FS.createDirAll evidenceDir
  let file := evidenceDir / "stderr-open.txt"
  -- The program writes a line, keeps its standard error open for a while, and writes another one.
  -- The deadline starts once the first line is in the file. The result is the file's text after
  -- `StderrCopy.finish` returns and after the program exits.
  let copy (seconds deadline : Nat) : IO (String × String) := do
    let program := evidenceDir / s!"stderr-open-{seconds}.lean"
    IO.FS.writeFile program s!"def main : IO Unit := do\n  let err ← IO.getStderr\n  \
      err.putStrLn \"Leaves fall.\"\n  err.flush\n  IO.sleep {seconds * 1000}\n  \
      err.putStrLn \"Moss grows.\"\n  err.flush\n"
    let (child, copy) ← spawnServer { cmd := "lean", args := #["--run", program.toString] }
      (.ofBuffer (← IO.mkRef {})) file
    let firstLine : IO Bool := return (← IO.FS.readFile file).startsWith "Leaves fall.\n"
    let mut waited := 0
    while !(← firstLine) && waited < 60000 do
      IO.sleep 50
      waited := waited + 50
    unless ← firstLine do throw <| IO.userError "the first line isn't in the file after a minute"
    copy.finish deadline
    let text ← IO.FS.readFile file
    discard child.wait
    IO.ofExcept (← IO.wait copy.task)
    return (text, ← IO.FS.readFile file)
  result "a copy that reaches the end" do
    let (text, after) ← copy 1 20000
    assertBEq "Leaves fall.\nMoss grows.\n" text
    assertBEq text after
  result "a copy that ends before the end" do
    let (text, after) ← copy 6 1000
    assertTrue (text.startsWith "Leaves fall.\n\n[this file ends here" && text.endsWith "]\n") text
    assertTrue (!text.contains "Moss") text
    assertBEq text after

/--
Tests that the directory of a failed fuzz run receives a copy of each server's standard error, with
the given prefix in its name.
-/
@[test]
def evidenceWritten : Test := do
  let cfg : Config := { docPath := evidenceDir / "roots.lean" }
  let dir := evidenceDir / "failure"
  IO.FS.createDirAll evidenceDir
  for role in [ServerRole.reElaborating, .cold] do
    IO.FS.writeFile (cfg.stderrFile role) s!"Roots of the {role.describe} server.\n"
  writeStderrFiles cfg dir "shrunk-"
  for role in [ServerRole.reElaborating, .cold] do
    result role.describe do
      assertBEq s!"Roots of the {role.describe} server.\n"
        (← IO.FS.readFile (dir / s!"shrunk-stderr-{role.describe}.txt"))

/--
Tests that a copy of a file keeps the file's last bytes, up to the limit, after a line that says how
many bytes are left out.
-/
@[test]
def tailCopied : Test := do
  IO.FS.createDirAll evidenceDir
  let src := evidenceDir / "leaves.txt"
  let dst := evidenceDir / "leaves-tail.txt"
  let text := "Leaves turn red in the fall.\nThen they fall.\n"
  -- Copies the tail and checks the count in the first line and the text after it.
  let checkTail (leftOut : Nat) (tail : String) (limit : Nat) : TestM Unit := do
    copyTail src dst limit
    let copied ← IO.FS.readFile dst
    let note := (copied.splitOn "\n").headD ""
    assertTrue ((note.splitOn " ").contains (toString leftOut)) copied
    assertBEq (note ++ "\n" ++ tail) copied
  result "shorter than the limit" do
    IO.FS.writeFile src text
    copyTail src dst (limit := text.utf8ByteSize)
    assertBEq text (← IO.FS.readFile dst)
  result "longer than the limit" do
    IO.FS.writeFile src text
    checkTail 29 "Then they fall.\n" "Then they fall.\n".utf8ByteSize
  result "longer than a block that is read" do
    -- 4000 lines are more than 64 KiB. The last 18 bytes start with the second byte of the 'ü'.
    let line := "Grüße aus dem Wald\n"
    let mut text := ""
    for _ in 0...4000 do text := text ++ line
    IO.FS.writeFile src text
    checkTail (text.utf8ByteSize - "ße aus dem Wald\n".utf8ByteSize) "ße aus dem Wald\n" 18
  result "a limit inside a character" do
    -- The last 18 bytes start with the second of the two bytes of the 'ü'.
    IO.FS.writeFile src "Grüße aus dem Wald\n"
    checkTail 4 "ße aus dem Wald\n" 18
  result "bytes that aren't UTF-8" do
    -- The byte 0xFF becomes the three bytes of U+FFFD, at bytes 5...8 of the copy.
    IO.FS.writeBinFile src ("Moss ".toUTF8 ++ ⟨#[0xFF]⟩ ++ " grows.\n".toUTF8)
    copyTail src dst (limit := 16)
    assertBEq "Moss � grows.\n" (← IO.FS.readFile dst)
    -- The last 10 bytes of the file become 12 bytes of text, so the copy also leaves out the space
    -- and the byte 0xFF.
    checkTail 6 " grows.\n" 10
  result "bytes that aren't UTF-8 before the cut" do
    -- The last 13 bytes of the file become 17 bytes of text, so the copy also leaves out the space
    -- and the byte 0xFF.
    IO.FS.writeBinFile src ("Roots ".toUTF8 ++ ⟨#[0xFF, 0xFE]⟩ ++ " in moss.\n".toUTF8)
    checkTail 7 "� in moss.\n" 13
