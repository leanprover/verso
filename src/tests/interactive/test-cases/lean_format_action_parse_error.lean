import VersoManual

/-!
Tests that the code action that formats a `lean` code block isn't offered for a block with a parse
error.
-/

open Verso.Genre Manual InlineLean

#doc (Manual) "Formatting" =>

```lean (error := true)
def   addAll (x y z : Nat)   : Nat :=   x + y +
--^ codeAction
```
