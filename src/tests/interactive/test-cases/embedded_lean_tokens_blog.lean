import VersoBlog

/-!
Tests that Lean code in the blog's `lean` block and `{lean}` role gets keyword tokens.
-/

open Verso Genre Blog

#doc (Post) "Keywords in a blog post" =>

```leanInit demo
```

```lean demo
def three : Nat := 3

theorem three_eq : three = 3 := rfl
```

The function {lean demo}`fun (k : Nat) => k` is written in Lean.

--^ sync
--^ textDocument/semanticTokens/full
