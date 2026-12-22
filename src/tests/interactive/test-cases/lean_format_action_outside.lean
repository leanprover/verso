import VersoManual

/-!
Tests that the code action that formats a `lean` code block isn't offered outside of the block.
-/

open Verso.Genre Manual InlineLean

#doc (Manual) "Formatting" =>

Some text before the code.
--^ codeAction

```lean
def   addAll (x y z : Nat)   : Nat :=   x + y + z + x + y + z + x + y + z + x + y + z
```
