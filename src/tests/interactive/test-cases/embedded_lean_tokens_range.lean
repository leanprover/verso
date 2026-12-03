import Verso
import VersoManual

/-!
Tests that a range request gives keyword tokens only for the Lean code in the range.
-/

open Verso Genre Manual InlineLean

#doc (Manual) "Keywords in a range" =>

```lean
def two : Nat := 2
```

Trees grow slowly.

```lean
theorem two_eq : two = 2 := by rfl
```

--^ sync
--^ textDocument/semanticTokens/range: {"range":{"start":{"line":17,"character":0},"end":{"line":20,"character":0}}}
