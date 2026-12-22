import VersoManual

/-!
Tests that the code action that formats a `lean` code block keeps comments and formats overloaded
notations, whose syntax has choice nodes.
-/

open Verso.Genre Manual InlineLean

#doc (Manual) "Formatting" =>

```lean
syntax:65 (name := otherAdd) term:65 " + " term:66 : term
notation:65 a " +++ " b => Nat.add a b
notation:65 a " +++ " b => String.append a b
infixl:65 " &&& " => Nat.add
infixl:65 " &&& " => String.append
def    total   :  Nat :=   1000000   +   2000000
def    joined   :  String :=   "a"   +++   "b"
def    joined'   :  String :=   "a"   &&&   "b"  -- after
--^ codeAction
```
