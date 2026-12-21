/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The promises with which the tests in {lit}`VersoTests.Incremental.Progress` pause the elaboration of
a child of a document while they read the progress that the language server would report.
-/

namespace Verso.Tests.Incremental.Progress

/--
The promises of the {lit}`pauseHere` role and the {lit}`pauseAfterChildren` directive: each of them
resolves the first when it pauses and then waits for the second. Neither pauses when the reference
is {name}`none`.
-/
public meta initialize pausePromises : IO.Ref (Option (IO.Promise Unit × IO.Promise Unit)) ←
  IO.mkRef none
