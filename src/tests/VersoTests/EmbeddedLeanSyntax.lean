/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoManual
meta import VersoManual
meta import all Verso.Doc.Lsp

set_option doc.verso true

/-!
Tests semantic tokens for embedded Lean syntax.
-/

namespace Verso.Tests.EmbeddedLeanSyntax

open Lean Elab Command Term
open Verso.Doc

private meta def sourceTexts (stxs : Array Syntax) : Array String :=
  stxs.filterMap fun stx => do
    let text := (← stx.getSubstring? (withLeading := false) (withTrailing := false)).toString
    guard !text.isEmpty
    return text

/-- Elaborates {name}`input` as the rest of a module and logs the source texts it collects. -/
private meta def logCollectedIn (input : String) : CommandElabM Unit := do
  let before := (EmbeddedLeanSyntax.collected (← getEnv)).size
  let st ← IO.processCommandsIncrementally (Parser.mkInputContext input "Input.lean") {}
    (Command.mkState (← getEnv) {} (← getOptions)) none
  let collected := (EmbeddedLeanSyntax.collected st.commandState.env).toArray.extract before
  logInfo m!"{sourceTexts collected}"

/-- Runs {name}`act` within {name}`EmbeddedLeanSyntax.collect` and logs the atoms it collects. -/
private meta def logCollected (act : TermElabM Unit) : TermElabM Unit := do
  let before := (EmbeddedLeanSyntax.collected (← getEnv)).size
  try EmbeddedLeanSyntax.collect act catch _ => pure ()
  let collected := (EmbeddedLeanSyntax.collected (← getEnv)).toArray.extract before
  logInfo m!"{collected.map (·.getAtomVal)}"

/- The commands of a document's `lean` block are collected in order, but not a command outside. -/
/-- info: [def height : Nat := 3, example : height = 3 := rfl] -/
#test_msgs in
run_cmd logCollectedIn "open Verso.Genre Manual InlineLean\n\
  \n\
  theorem grows : True := trivial\n\
  \n\
  #doc (Manual) \"Trees\" =>\n\
  \n\
  ```lean\n\
  def height : Nat := 3\n\
  \n\
  example : height = 3 := rfl\n\
  ```\n"

/- A `verso` term's Lean code is collected in a `def` and lost in an `example`. -/
/-- info: [fun k => k] -/
#test_msgs in
run_cmd logCollectedIn "open Verso.Genre Manual InlineLean Verso.Doc Concrete\n\
  \n\
  def kept : VersoDoc Manual := verso (Manual) \"Kept\"\n  ::::\n  {lean}`fun k => k`\n  ::::\n\
  \n\
  example : VersoDoc Manual := verso (Manual) \"Discarded\"\n  ::::\n  {lean}`Nat.succ`\n  ::::\n"

/- Lean code nested in a `lean` code block is collected in the order of its position. -/
/-- info: [def inner : VersoDoc Manual := verso (Manual) "In"
  ::::
  {lean}`Nat.zero`
  ::::, Nat.zero, def after := 1] -/
#test_msgs in
run_cmd logCollectedIn "open Verso.Genre Manual InlineLean Verso.Doc Concrete\n\
  \n\
  #doc (Manual) \"Trees\" =>\n\
  \n\
  ```lean\n\
  def inner : VersoDoc Manual := verso (Manual) \"In\"\n  ::::\n  {lean}`Nat.zero`\n  ::::\n\
  def after := 1\n\
  ```\n"

/- Syntax saved where the environment is restored afterwards is collected. -/
/-- info: [saved] -/
#test_msgs in
run_elab logCollected <| withoutModifyingEnv <| EmbeddedLeanSyntax.save (mkAtom "saved")

/- Syntax saved before an exception is collected. -/
/-- info: [saved] -/
#test_msgs in
run_elab logCollected do
  EmbeddedLeanSyntax.save (mkAtom "saved")
  throwError "The elaboration stops here."

/- Only the collected syntax that overlaps the requested range gets tokens. -/
/-- info: [theorem] -/
#test_msgs in
run_elab do
  let ictx := Parser.mkInputContext
    "def first := 1\n\ntheorem second : True := trivial\n\nabbrev third := 3\n" "Input.lean"
  let pmctx : Parser.ParserModuleContext := { env := ← getEnv, options := {} }
  let (first, state, _) := Parser.parseCommand ictx pmctx {} {}
  let (second, state, _) := Parser.parseCommand ictx pmctx state {}
  let (third, _, _) := Parser.parseCommand ictx pmctx state {}
  EmbeddedLeanSyntax.collect do
    EmbeddedLeanSyntax.save first
    EmbeddedLeanSyntax.save second
    EmbeddedLeanSyntax.save third
  let toks := Lsp.embeddedLeanTokens ictx.fileMap (second.getPos?.getD 0) second.getTailPos?
    (← getEnv)
  logInfo m!"{toks.map fun tok => tok.range.start.extract ictx.fileMap.source tok.range.stop}"
