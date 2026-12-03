import Verso
import VersoManual

/-!
Tests that Lean code in the manual's `lean` block and `{lean}` role gets keyword tokens and keeps
its variable tokens.
-/

open Verso Genre Manual InlineLean

#doc (Manual) "Keywords in embedded Lean" =>

```lean
variable (n : Nat)

theorem add_zero_eq : n + 0 = n := by
  simp
```

The function {lean}`fun (k : Nat) => k` is written in Lean.

--^ sync
--^ textDocument/semanticTokens/full
