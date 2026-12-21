/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import Verso

/-!
Tests of {lit}`quoteDelayedHighlight` in a code block expander of a genre other than the manual.
-/

namespace Verso.QuoteDelayedHighlightTest
set_option guard_msgs.diff true

open Lean Elab
open Verso.Doc.Elab

/-- Elaborates its Lean commands and shows their highlighted code as a plain code block. -/
@[code_block]
def leanCommandsAsCodeString : CodeBlockExpanderOf Unit
  | (), str => do
    let result ← elabLeanCode str (Command.mkState (← getEnv))
    let hl ← quoteDelayedHighlight result.highlighted
    ``(Verso.Doc.Block.code (SubVerso.Highlighting.Highlighted.toString $hl))

#docs (.none) twoCodeBlocks "Highlighted code" :=
:::::::
```leanCommandsAsCodeString
def x := 4
```

Some text.

```leanCommandsAsCodeString
example : 2 + 2 = 4 := rfl
```
:::::::

/--
info: #[Verso.Doc.Block.concat #[(Verso.Doc.Block.code "def x := 4\n")],
  Verso.Doc.Block.para #[Verso.Doc.Inline.text "Some text."],
  Verso.Doc.Block.concat #[(Verso.Doc.Block.code "example : 2 + 2 = 4 := rfl\n")]]
-/
#test_msgs in
#eval twoCodeBlocks.toPart.content

/-- The number of delayed highlights in the reconstruction data of {name}`doc`. -/
def countDelayedHighlights (doc : Doc.VersoDoc g) : Except String Nat := do
  let data ← Json.parse doc.docReconstructionData
  let .obj entries ← data.getObjVal? "delayedHighlights"
    | throw "delayedHighlights isn't an object"
  return entries.size

/-- info: Except.ok 2 -/
#test_msgs in
#eval countDelayedHighlights twoCodeBlocks
