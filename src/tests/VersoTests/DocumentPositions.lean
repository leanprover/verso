/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import Verso

open Lean Elab Command

namespace Verso.Tests.DocumentPositions

/-! Tests that the tokens of a document command account for every character of its source. -/

/-- The tokens of `stx` that have source positions, in order. -/
partial def tokens (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ _ args => args.foldl (fun acc a => tokens a acc) acc
  | .atom (.original ..) _ | .ident (.original ..) .. => acc.push stx
  | _ => acc

/--
Parses `input` as a command, and reports each place where one token's text and whitespace end and
the next one's begin somewhere else, as well as any text before the first token or after the last.
-/
def gaps (input : String) : CommandElabM (List String) := do
  let stx ←
    match Parser.runParserCategory (← getEnv) `command input with
    | .ok stx => pure stx
    | .error e => throwError e
  let mut gaps := []
  let mut prev : String.Pos.Raw := 0
  for t in tokens stx do
    let .original lead _ trail _ := t.getHeadInfo
      | continue
    if lead.startPos != prev then
      gaps :=
        gaps ++ [s!"{prev.byteIdx}..{lead.startPos.byteIdx}: \
          {repr (prev.extract input lead.startPos)}"]
    prev := trail.stopPos
  if prev != input.rawEndPos then
    gaps := gaps ++ [s!"{prev.byteIdx}..{input.rawEndPos.byteIdx} after the last token"]
  return gaps

-- The whitespace before the closing colons belongs to the last block's token.
/-- info: [] -/
#test_msgs in
#eval gaps "#docs (.none) d \"Doc\" :=\n:::::::\nSome *text*.\n:::::::\n"

-- Blank lines and indentation before the closing colons also belong to it.
/-- info: [] -/
#test_msgs in
#eval gaps "#docs (.none) d \"Doc\" :=\n:::::::\nA paragraph.\n\n* An item\n\n\n  :::::::\n"

-- In an empty document, the whitespace belongs to the opening colons.
/-- info: [] -/
#test_msgs in
#eval gaps "#docs (.none) d \"Doc\" :=\n:::::::\n\n:::::::\n"
