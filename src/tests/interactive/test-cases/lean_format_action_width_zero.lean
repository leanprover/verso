import VersoManual

/-!
Tests that the code action that formats a `lean` code block uses a width of 100 columns when the
block's long-line warning is off.
-/

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 0

#doc (Manual) "Formatting" =>

```lean
def   addAll (x y z : Nat)   : Nat :=   x + y + z + x + y + z + x + y + z + x + y + z
--^ codeAction
theorem addAll_zero : addAll 0 0 0 = 0 := by   simp [addAll]
```
