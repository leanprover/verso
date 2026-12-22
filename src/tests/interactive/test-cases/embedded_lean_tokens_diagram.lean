import Verso
import VersoManual

/-!
Tests that Lean code in the manual's `diagram` block gets keyword tokens.
-/

open Verso Genre Manual

#doc (Manual) "Keywords in a diagram" =>

```diagram (alt := "A rectangle")
let width := 30
Illuminate.Diagram.rect width 20
```

--^ sync
--^ textDocument/semanticTokens/full
