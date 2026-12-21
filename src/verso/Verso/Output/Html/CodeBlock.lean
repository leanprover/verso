/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Output.Html
meta import Init.System.FilePath

set_option doc.verso true

namespace Verso.Output.Html

/--
A kind of code block, such as Lean code or its output.

Code block actions use the kind to decide which blocks they apply to. The page's scripts use the
kind to extract a block's text.
-/
public structure CodeBlockKind where
  /-- The kind's name in the page's HTML. -/
  name : String
deriving BEq, Hashable, Repr

namespace CodeBlockKind

/-- Highlighted Lean code. -/
public def lean : CodeBlockKind := ⟨"lean"⟩

/-- A message from Lean, such as an error or the result of {lit}`#eval`. -/
public def leanOutput : CodeBlockKind := ⟨"lean-output"⟩

/-- Code without further structure. -/
public def code : CodeBlockKind := ⟨"code"⟩

end CodeBlockKind

open Verso.Output.Html in
/--
Renders a code block: content that shows code or its output.

The page's scripts find code blocks to add actions such as copying. They use the kind to extract the
block's text.
-/
public def codeBlock (kind : CodeBlockKind) (content : Html) : Html :=
  html%{<div class="verso-code-block" data-verso-code-block-kind={kind.name}>{content}</div>}

/--
The script that adds code block actions to the page's code blocks, including copying.

It defines {lit}`versoCodeBlockActions`, which other scripts use to register actions and kinds of
code block.
-/
public def codeBlockActionsJs : String := include_str "../../../../../static-web/code-block-actions.js"

/--
The stylesheet for code blocks and their actions.

The custom properties {lit}`--verso-code-block-action-color`,
{lit}`--verso-code-block-action-bg`, {lit}`--verso-code-block-action-border`,
{lit}`--verso-code-block-action-hover-bg`, {lit}`--verso-code-block-action-succeeded-color` and
{lit}`--verso-code-block-action-failed-color` set the buttons' colors. The buttons use
{lit}`--verso-structure-font-family`.
-/
public def codeBlockActionsCss : String := include_str "../../../../../static-web/code-block-actions.css"
