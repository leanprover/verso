import Verso
import VersoManual

/-!
Tests that the commands around a parse error in a `lean` block get keyword tokens.
-/

open Verso Genre Manual InlineLean

#doc (Manual) "Keywords around a parse error" =>

```lean +error
def broken : Nat := (1 +
theorem still_true : True := trivial
```

--^ sync
--^ textDocument/semanticTokens/full
