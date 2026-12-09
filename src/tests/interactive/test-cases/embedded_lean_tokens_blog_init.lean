import VersoBlog

/-!
Tests that the header in the blog's `leanInit` block gets keyword tokens.
-/

open Verso Genre Blog

#doc (Post) "Keywords in an example context's header" =>

```leanInit demo
prelude
```

--^ sync
--^ textDocument/semanticTokens/full
