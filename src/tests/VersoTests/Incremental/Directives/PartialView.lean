/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Lean.DocString.Parser
import Verso.Doc.PartialDirectiveView

set_option doc.verso true

/-!
Tests of {name}`Verso.Doc.PartialDirectiveView.of` on complete directives and on directives that
parse error recovery left partial.
-/

open Lean Errata Verso.Doc

namespace Verso.Tests.Incremental.Directives.PartialView

/-- Parses the first block of {name}`input` with error recovery. -/
def parseBlock (input : String) : IO Syntax := do
  let env ← mkEmptyEnvironment
  let ictx := Parser.mkInputContext input "<input>"
  let s := (Doc.Parser.blockFn {}).run ictx { env, options := {} } (Parser.getTokenTable env)
    (Parser.mkParserState input)
  let some stx := s.stxStack.toSubarray.toArray[0]? | throw <| .userError "no block"
  return stx

/-- What the view of the first block of {name}`input` says, or {lit}`none` when there's no view. -/
def describe (input : String) : IO String := do
  let some v := PartialDirectiveView.of ⟨← parseBlock input⟩ | return "none"
  let openingLine := match v.openingLine with
    | .named name args => s!"name {name.getId}, {args.size} arguments"
    | .nameMissing => "name missing"
  let closer := if v.closer?.isSome then "closer present" else "closer missing"
  return s!"{openingLine}, {v.content.size} blocks, {closer}"

/-- Tests the view of each shape of directive that parse error recovery yields. -/
@[test]
def partialDirectiveViewShapes : Test := do
  result "complete" do
    assertBEq "name note, 1 arguments, 2 blocks, closer present"
      (← describe ":::note \"Oaks\"\nLeaves fall.\n\nMoss grows.\n:::\n")
  result "closer missing" do
    assertBEq "name note, 1 arguments, 2 blocks, closer missing"
      (← describe ":::note \"Oaks\"\nLeaves fall.\n\nMoss grows.\n")
  -- The role `{x}` without contents is an error that ends the directive's syntax before its closing
  -- delimiter.
  result "closer cut off by a parse error in the contents" do
    assertBEq "name note, 1 arguments, 1 blocks, closer missing"
      (← describe ":::note \"Oaks\"\nLeaves fall {x}\n:::\n")
  -- The `{` after the name is an error on the opening line.
  result "name missing" do
    assertBEq "name missing, 1 blocks, closer missing" (← describe ":::note {oak\nLeaves fall.\n")
  result "named argument without a value" do
    assertBEq "name note, 2 arguments, 1 blocks, closer present"
      (← describe ":::note \"Oaks\" (tree := \nLeaves fall.\n:::\n")
  result "not a directive" do
    assertBEq "none" (← describe "Leaves fall.\n")
