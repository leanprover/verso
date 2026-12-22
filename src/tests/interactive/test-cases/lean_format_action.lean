import VersoManual

/-!
Tests the code action that formats the Lean code of a `lean` code block. The block's commands are
laid out badly, and the action wraps them at the default width of 60 columns.
-/

open Verso.Genre Manual InlineLean

#doc (Manual) "Formatting" =>

```lean
def   addAll (x y z : Nat)   : Nat :=   x + y + z + x + y + z + x + y + z + x + y + z
--^ codeAction
theorem addAll_zero : addAll 0 0 0 = 0 := by   simp [addAll]
```
