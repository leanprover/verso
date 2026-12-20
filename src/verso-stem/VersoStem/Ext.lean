/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Environment

public section

open Lean

namespace Verso.Stem

/-- The registration of a declaration as the descriptor of a block or inline extension. -/
structure ExtensionRegistration where
  /-- The name of the extension. -/
  «extension» : Name
  /-- The declaration of the descriptor. -/
  descr : Name
  /--
  The head constant of the genre that the registration applies to, or {lean}`none` for every STEM
  genre.
  -/
  genre : Option Name := none
  /-- The registration's priority. Among the registrations that apply, the highest one is used. -/
  priority : Nat := 1000
deriving Inhabited, Repr

initialize inlineExtensionExt :
    PersistentEnvExtension ExtensionRegistration ExtensionRegistration (Array ExtensionRegistration) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[],
    addImportedFn := fun _ => pure #[],
    addEntryFn := Array.push,
    exportEntriesFn := fun es => es.qsort (fun r1 r2 => Name.quickLt r1.extension r2.extension)
  }

initialize blockExtensionExt :
    PersistentEnvExtension ExtensionRegistration ExtensionRegistration (Array ExtensionRegistration) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[],
    addImportedFn := fun _ => pure #[],
    addEntryFn := Array.push,
    exportEntriesFn := fun es => es.qsort (fun r1 r2 => Name.quickLt r1.extension r2.extension)
  }
