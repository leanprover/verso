import VersoManual

/-!
This test checks, through the language server, that a proof in a `lean` code block in a list item
keeps its folding range of kind `proof` after an edit. The edit is in a later item of the same list,
and it leaves the item with the code block unchanged, so the language server reuses it.

Lean's language server finds proofs to fold in the info trees of each command's result snapshot. A
missing `proof` range after the edit means that the info trees of a reused child of the list aren't
in the info trees of its top-level block's command.
-/

open Verso Genre Manual InlineLean

#doc (Manual) "Trees" =>

* Trees grow toward the light.

  ```lean
  theorem Trees.grow : 1 + 1 = 2 := by
    rfl
  ```

* Leaves change color in the fall.
                               --^ sync
                               --^ textDocument/foldingRange
                               --^ insert: " and drop"
                               --^ sync
                               --^ textDocument/foldingRange
