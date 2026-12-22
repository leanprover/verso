import VersoManual

/-!
Tests that the code action that formats a `lean` code block in a list item keeps the block's
indentation.
-/

open Verso.Genre Manual InlineLean

#doc (Manual) "Formatting" =>

* An item with code:

  ```lean
  def   addAll (x y z : Nat)   : Nat :=   x + y + z + x + y + z + x + y + z + x + y + z
  --^ codeAction
  /-- A theorem
    about `addAll`. -/
  theorem addAll_zero : addAll 0 0 0 = 0 := by   simp [addAll]
  ```
