import VersoManual

/-!
Tests that the code action that formats a `lean` code block uses the width of the block's long-line
warning, which is set to 40 columns here.
-/

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 40

#doc (Manual) "Formatting" =>

```lean
def   addAll (x y z : Nat)   : Nat :=   x + y + z + x + y + z + x + y + z + x + y + z
--^ codeAction
theorem addAll_zero : addAll 0 0 0 = 0 := by   simp [addAll]
```
