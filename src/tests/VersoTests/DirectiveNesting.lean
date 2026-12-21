/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import Verso

open Lean Elab Command
open Verso.Doc.Concrete

namespace Verso.Tests.DirectiveNesting

/-! Tests for how long the directives in a colon-delimited document can be. -/

/-- Parses `input` in a syntax category and reports whether it parsed, or its error. -/
def parses (cat : Name) (input : String) : CommandElabM String := do
  match Parser.runParserCategory (← getEnv) cat input with
  | .ok _ => pure "parsed"
  | .error e => pure e

/-
Documents can hold directives up to one colon shorter than their own delimiters, so a document
delimited by seven colons can hold a directive with six.
-/
/--
info: "parsed"
-/
#test_msgs in
#eval parses `command "#docs (.none) d \"T\" :=
:::::::
::::::directive
Text.
::::::
:::::::
"

/- Document terms can also hold directives up to one colon shorter than their delimiters. -/
/--
info: "parsed"
-/
#test_msgs in
#eval parses `term "verso (.none) \"T\"
::::
:::directive
Text.
:::
::::"

/- Directives as long as the document's delimiters end the document. -/
/--
info: "<input>:3:7: expected end of input"
-/
#test_msgs in
#eval parses `command "#docs (.none) d \"T\" :=
:::::::
:::::::directive
Text.
:::::::
:::::::
"
