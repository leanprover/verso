import Verso
import VersoManual

/-!
Tests that a document without embedded Lean code gets only its markup tokens.
-/

open Verso Genre Manual

#doc (Manual) "Prose only" =>

Leaves change color in the fall, and *mycelium* spreads under the trees.

```
plain text in a code block
```

--^ sync
--^ textDocument/semanticTokens/full
