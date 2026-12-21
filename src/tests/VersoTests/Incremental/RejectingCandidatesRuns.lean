/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The reference through which the tests in {lit}`VersoTests.Incremental.RejectingCandidates` see
which candidates ran, since the elaboration's state doesn't keep anything of a candidate that
rejects its syntax.
-/

namespace Verso.Tests.Incremental.RejectingCandidates

/-- The kinds of sites of the candidates that changed the state and then rejected their syntax. -/
public meta initialize rejectingCandidateRuns : IO.Ref (Array String) ← IO.mkRef #[]
