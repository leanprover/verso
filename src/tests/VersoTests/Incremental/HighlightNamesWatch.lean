/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The references through which the tests in {lit}`VersoTests.Incremental.HighlightNames` delay the
highlighting of a `lean` block and watch the order in which highlighting finishes.
-/

namespace Verso.Tests.Incremental.HighlightNames

/-- The number of the type whose highlighting the tests' delaborator delays. -/
public meta initialize lateOne : IO.Ref Nat ← IO.mkRef 0

/-- The numbers of the types that the tests' delaborator has finished, in order. -/
public meta initialize lateFinished : IO.Ref (Array Nat) ← IO.mkRef #[]
