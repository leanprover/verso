/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.DocString.Syntax

set_option doc.verso true

namespace Verso.Doc

open Lean Lean.Doc

/-- The name and the arguments on the opening line of a directive. -/
public inductive PartialDirectiveView.OpeningLine where
  /-- The name and the arguments, which parse error recovery may have left incomplete. -/
  | named (name : Ident) (args : TSyntaxArray ``Parser.arg)
  /-- Parse error recovery discarded the name and the arguments. -/
  | nameMissing

/-- A view of a directive's syntax, also of one that parse error recovery left partial. -/
public structure PartialDirectiveView where
  /-- The original syntax. -/
  stx : TSyntax ``Parser.block
  /-- The opening run of colons. -/
  opener : TSyntax ``Parser.directiveDelimiter
  /-- The name and the arguments, or their absence. -/
  openingLine : PartialDirectiveView.OpeningLine
  /-- The blocks that the directive contains. -/
  content : TSyntaxArray ``Parser.block
  /-- The closing run of colons, or {name}`none` when parse error recovery left it out. -/
  closer? : Option (TSyntax ``Parser.directiveDelimiter)

namespace PartialDirectiveView

/-- The arguments on the opening line, which are empty when the name is missing. -/
public def OpeningLine.args : OpeningLine → TSyntaxArray ``Parser.arg
  | .named _ args => args
  | .nameMissing => #[]

/-- The view of {name}`stx`, or {name}`none` if it isn't a directive. -/
public def of (stx : TSyntax ``Parser.block) : Option PartialDirectiveView :=
  match stx.raw with
  | .node _ ``Parser.Block.directive #[opener, name, args, content, closer] => do
    let closer? ←
      if closer.isOfKind ``Parser.directiveDelimiter then pure (some ⟨closer⟩)
      else if closer.isMissing then pure none
      else none
    view opener name args content closer?
  | .node _ ``Parser.Block.directive #[opener, name, args, content] =>
    view opener name args content none
  | _ => none
where
  view (opener name args content : Syntax)
      (closer? : Option (TSyntax ``Parser.directiveDelimiter)) : Option PartialDirectiveView := do
    guard (opener.isOfKind ``Parser.directiveDelimiter)
    let openingLine ←
      if name.isIdent then pure (.named ⟨name⟩ (args.getArgs.map (⟨·⟩)))
      else if name.isMissing && args.getNumArgs == 0 then pure .nameMissing
      else none
    return { stx, opener := ⟨opener⟩, openingLine, content := content.getArgs.map (⟨·⟩), closer? }

/--
The ranges of the delimiters of the directive {name}`stx`: the opening one, and the closing one
when the directive has it. They are empty when {name}`stx` isn't a directive.
-/
public def delimiterRanges (stx : Syntax) : Array Syntax.Range :=
  match of ⟨stx⟩ with
  | some v =>
    let delimiters := #[v.opener.raw] ++ v.closer?.toArray.map (·.raw)
    delimiters.filterMap (·.getRange? (canonicalOnly := true))
  | none => #[]
