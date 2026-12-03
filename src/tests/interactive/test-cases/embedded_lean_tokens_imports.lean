import Verso
import VersoManual

/-!
Tests that the module header in the manual's `imports` block gets keyword tokens.
-/

open Verso Genre Manual

#doc (Manual) "Keywords in a module header" =>

```imports
import Lean.Data.Json
```

--^ sync
--^ textDocument/semanticTokens/full
