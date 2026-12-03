import Verso
import VersoManual

/-!
Tests that Lean code in the manual's `signature` block gets keyword tokens.
-/

open Verso Genre Manual InlineLean

#doc (Manual) "Keywords in a signature" =>

```signature
theorem Nat.add_zero (n : Nat) : n + 0 = n
```

```signature
def id.{u} {α : Sort u} (a : α) : α
```

--^ sync
--^ textDocument/semanticTokens/full
