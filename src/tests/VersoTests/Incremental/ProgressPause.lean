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
The promises of the {lit}`pauseHere` role: it resolves the first when it starts and then waits for
the second. The role doesn't wait when the reference is {name}`none`.
-/
public meta initialize pausePromises : IO.Ref (Option (IO.Promise Unit × IO.Promise Unit)) ←
  IO.mkRef none
