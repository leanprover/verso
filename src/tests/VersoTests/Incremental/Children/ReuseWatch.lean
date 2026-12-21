/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The references through which the tests in {lit}`VersoTests.Incremental.Children.Reuse` watch the
elaboration of a child of a document.
-/

namespace Verso.Tests.Incremental.Children.Reuse

/--
The promises of the {lit}`untilCancelled` role: it resolves the first when it starts and the second
when it sees that it is cancelled. The role returns at once when the reference is {name}`none`.
-/
public meta initialize untilCancelledPromises :
    IO.Ref (Option (IO.Promise Unit × IO.Promise Unit)) ← IO.mkRef none

/--
The results of the promises that the {lit}`pushInfoWithWatchedPromise` role puts in info trees. The
result of a promise finishes once nothing keeps the info tree that holds the promise.
-/
public meta initialize resultsOfPromisesInInfoTrees : IO.Ref (Array (Task (Option Unit))) ←
  IO.mkRef #[]

/--
The promise that the {lit}`pushInfoThenWaitUntilCancelledWhileAPromiseIsSet` role resolves before it
waits. The role returns at once when the reference is {name}`none`.
-/
public meta initialize promiseOfPushInfoThenWaitUntilCancelled : IO.Ref (Option (IO.Promise Unit)) ←
  IO.mkRef none
