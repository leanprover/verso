/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The references through which the tests in {lit}`VersoTests.Incremental.LeanCode` watch and steer
the highlighting of a `lean` block.
-/

namespace Verso.Tests.Incremental.LeanCode

/-- How many times the tests' delaborator has run. -/
public meta initialize watchedPrints : IO.Ref Nat ← IO.mkRef 0

/-- The numbers of the types that the tests' second delaborator has printed, in order. -/
public meta initialize markedPrints : IO.Ref (Array Nat) ← IO.mkRef #[]

/--
The promises of the tests' command that runs until it is cancelled: the first one is resolved when
it starts, and the second one when it sees that it is cancelled.
-/
public meta initialize cancelPromises : IO.Ref (Option (IO.Promise Unit × IO.Promise Unit)) ←
  IO.mkRef none

/-- Whether the tests' delaborator throws an exception. -/
public meta initialize watchedFails : IO.Ref Bool ← IO.mkRef false

/-- The promise that the tests' command {lit}`#waitForReleasePromise` waits for, if there is one. -/
public meta initialize releasePromiseOfWaitingCommand : IO.Ref (Option (IO.Promise Unit)) ←
  IO.mkRef none

/-- The number of elaborations of the tests' counting code block that have started. -/
public meta initialize startedCountingCodeBlocks : IO.Ref Nat ← IO.mkRef 0

/-- The number of elaborations of the tests' counting code block that haven't ended. -/
public meta initialize runningCountingCodeBlocks : IO.Ref Nat ← IO.mkRef 0
