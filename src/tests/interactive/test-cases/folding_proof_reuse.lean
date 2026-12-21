import VersoManual

/-!
This test checks, through the language server, that a proof in a `lean` code block of a `#doc`
document has a folding range of kind `proof`. The range is also there after an edit that leaves the
code block's text unchanged.

Lean's language server finds proofs to fold in each command's info trees without filling in their
holes (`InfoTree.hole`). A missing `proof` range means that the code block's info trees are in a
hole of its command's info trees.
-/

open Verso Genre Manual Stem.InlineLean

#doc (Manual) "Trees" =>

Trees grow toward the light.

```lean
theorem Trees.grow : 1 + 1 = 2 := by
  rfl
```
 --^ sync
 --^ textDocument/foldingRange
 --^ insert: "\n\nLeaves change color in the fall."
 --^ sync
 --^ textDocument/foldingRange
