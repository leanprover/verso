/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Environment

public section

open Lean

namespace Verso.Genre.Article

/-- The declarations that are registered as article templates. -/
initialize templateExt : PersistentEnvExtension Name Name (Array Name) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[],
    addImportedFn := fun _ => pure #[],
    addEntryFn := Array.push,
    exportEntriesFn := fun es => es.qsort Name.quickLt
  }
