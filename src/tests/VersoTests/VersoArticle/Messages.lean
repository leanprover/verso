/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

/-! Helpers for tests that show the messages of building articles. -/

namespace Verso.Tests.VersoArticle

/--
Replaces a message's location, such as {lit}`/path/Rows.lean:12:0:`, with the text of the line that
it refers to, so that expected messages don't change when lines move.
-/
def showLocation (message : String) : IO String := do
  match message.splitOn ":" with
  | file :: line :: _col :: rest =>
    if let some n := line.toNat? then
      if file.endsWith ".lean" then
        let lines := (← IO.FS.readFile file).splitOn "\n"
        return s!"at `{lines[n - 1]?.getD ""}`:" ++ ":".intercalate rest
    pure message
  | _ => pure message
