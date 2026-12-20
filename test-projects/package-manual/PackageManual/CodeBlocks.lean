/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual

open Verso.Genre Manual

open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "Code Blocks" =>
%%%
htmlSplit := .never
tag := "code-blocks"
%%%

This chapter has code blocks of each kind, for testing their actions.

A proof with proof states:
```lean
theorem add_zero' (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rfl
```

An evaluation and its output:
```lean (name := evalOut)
#eval [1, 2, 3].map (· * 2)
```
```leanOutput evalOut
[2, 4, 6]
```

Output with a trace:
```lean (name := traceOut)
set_option trace.Meta.synthInstance true in
#synth Inhabited (Nat × Bool)
```
```leanOutput traceOut (severity := Lean.MessageSeverity.information)
[Meta.synthInstance] ✅️ Inhabited (Nat × Bool)
```

Code with a parse error, which Lean shows inline at its position:
```lean +error (name := parseErr)
def broken : Nat := (1 +
  ) 2
```

:::paragraph
Lean code in a paragraph:
```lean
def inParagraph : Nat := 1
```
The paragraph continues after it.
:::

Plain code:
```
first line
  second line
```

A list item that starts with code:

* ```
  in a list
  ```
  The item continues after the code.

Unsolved goals:
```lean +error (name := unsolved)
example (a b : Nat) (h : a = b) : a + b = b + a ∧ True := by
  constructor
```
```leanOutput unsolved
unsolved goals
case left
a b : Nat
h : a = b
⊢ a + b = b + a

case right
a b : Nat
h : a = b
⊢ True
```
