/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public meta import Lean.Elab.Term

open Lean Elab Term

/--
The name of the declaration that contains this term, as a string. Outside of a declaration, it is
the empty string.

Asset files use it as the default value of their `provenance` field, so that files that conflict
can be traced to the definitions that created them.
-/
elab "asset_provenance%" : term => do
  let some name ← getDeclName?
    | return toExpr ""
  return toExpr (privateToUserName name.eraseMacroScopes).toString
