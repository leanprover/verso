/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import all Verso.Doc.Elab.CallbackM

set_option doc.verso true

/-!
Tests of {lit}`CallbackM.resolveConst?`, which resolves names for the callbacks of extensions.
-/

namespace Verso.Tests.CallbackM

open Lean Elab Command Verso.Doc.Elab

/-- A constant whose name is unique. -/
public def oak : Nat := 0

/-- One of two constants named {lit}`ash` in different namespaces. -/
public def Grove.ash : Nat := 0

/-- One of two constants named {lit}`ash` in different namespaces. -/
public def Wood.ash : Nat := 0

open Grove Wood

/-
`CallbackM.resolveConst?` resolves a unique name, an unknown name and an ambiguous name as
`realizeGlobalConstNoOverload` does.
-/
/--
info: oak: some (Verso.Tests.CallbackM.oak), agrees: true
---
info: hornbeam: none, agrees: true
---
info: ash: none, agrees: true
-/
#test_msgs in
run_cmd liftCoreM do
  for name in [`oak, `hornbeam, `ash] do
    let resolved ← CallbackM.runRestoringState (CallbackM.resolveConst? (mkIdent name))
    let realized ←
      try some <$> realizeGlobalConstNoOverload (mkIdent name) catch _ => pure none
    logInfo m!"{name}: {resolved}, agrees: {resolved == realized}"
