/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import all VersoTests.Incremental.DocsCommandSnapshots

set_option doc.verso true

/-!
Tests of where the language server parses the command after a top-level block of a {lit}`#doc`
document. Each top-level block is a Lean command, and the next command is parsed from the end that
the block's command saves. A failure means that the next command starts inside a block or its
trailing whitespace, so that a block is elaborated a second time or parsed from the middle of its
text.
-/

namespace Verso.Tests.Incremental.TopLevelBlockCommands

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabCommandsWithoutSnapshots finishedLines)

/-- Throws an interrupt for a top-level paragraph that starts with "Hail", and rejects the others. -/
@[part_command Lean.Doc.Parser.Block.para]
public meta def interruptingParagraph : PartCommand
  | .para v => do
    if (v.stx.raw.reprint.getD "").trimAscii.startsWith "Hail" then
      throw (.internal interruptExceptionId)
    throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/--
Elaborates the header of the {lit}`#doc` document {name}`input` and then its first top-level block
with a snapshot bundle, as the language server does. Returns whether the block threw an interrupt,
and the command parsed after it.
-/
meta def interruptedBlockAndNext (input : String) : CommandElabM (Bool × Syntax) := do
  let ictx := Parser.mkInputContext input "<doc>"
  withReader ({ · with fileMap := ictx.fileMap, fileName := "<doc>" }) do
  let parse (s : Parser.ModuleParserState) : CommandElabM (Syntax × Parser.ModuleParserState) := do
    let scope := (← get).scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    let (stx, s, _) := Parser.parseCommand ictx pmctx s {}
    return (stx, s)
  let (header, s) ← parse {}
  elabCommand header
  let (block, s) ← parse s
  let new ← IO.Promise.new
  let interrupted ← withReader ({ · with snap? := some { old? := none, new } }) fun ctx st => do
    match ← (elabCommand block ctx st).toBaseIO with
    | .ok () => pure false
    | .error ex => pure ex.isInterrupt
  return (interrupted, (← parse s).1)

/-
After a top-level block of a `#doc` document is interrupted in the language server, the next command
is the block after it. The paragraph about hail throws an interrupt.
-/
/-- info: interrupted true, next command at the paragraph about moss true -/
#test_msgs in
run_cmd withoutModifyingEnv do
  let input := "#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\nHail fell.\n\nMoss spreads.\n"
  let (interrupted, next) ← interruptedBlockAndNext input
  let atMoss := next.getPos? == some (input.find "Moss").offset
  logInfo m!"interrupted {interrupted}, next command at the paragraph about moss {atMoss}"

/-
After an edit that removes a blank line after a top-level block, the block is reused and the next
command is the block after it.
-/
/-- info: next command at the paragraph about leaves true -/
#test_msgs in
run_cmd withoutModifyingEnv do
  let before := "#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\nMoss spreads.\n\n\nLeaves fall.\n"
  let after := "#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\nMoss spreads.\n\nLeaves fall.\n"
  let old ← elabInput before none
  let new ← elabInput after (some old)
  let atLeaves := new.commands.any (·.getPos? == some (after.find "Leaves").offset)
  logInfo m!"next command at the paragraph about leaves {atLeaves}"

/--
Logs the trailing whitespace of the syntax of a top-level paragraph that starts with "Trailing", and
then adds the paragraph to the current part. It rejects the other paragraphs.
-/
@[part_command Lean.Doc.Parser.Block.para]
public meta def logTrailingWhitespaceOfParagraph : PartCommand
  | .para v => do
    unless (v.stx.raw.reprint.getD "").trimAscii.startsWith "Trailing" do throwUnsupportedSyntax
    logInfo m!"{repr (v.stx.raw.getTrailing?.map (·.toString))}"
    PartElabM.elabAndAddBlock (elabBlock ⟨v.stx.raw⟩)
  | _ => throwUnsupportedSyntax

/--
A {lit}`#doc` document with two top-level paragraphs that are followed by whitespace, the second of
which is the document's last block.
-/
meta def paragraphsWithTrailingWhitespace : String :=
  "#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\nTrailing one.\n\n\n\nTrailing two.\n\n"

/-
A part command observes the same syntax of a top-level block of a `#doc` document, trailing
whitespace included, with and without a snapshot bundle.
-/
/--
info: with a snapshot bundle: [some "", some ""]
without a snapshot bundle: [3:0 info: some "", 7:0 info: some ""]
-/
#test_msgs in
run_cmd withoutModifyingEnv do
  let withSnapshots ← finishedLines (← elabInput paragraphsWithTrailingWhitespace none)
  let withoutSnapshots ← elabCommandsWithoutSnapshots paragraphsWithTrailingWhitespace
  logInfo m!"with a snapshot bundle: {withSnapshots.map (·.2)}\n\
    without a snapshot bundle: {withoutSnapshots}"
