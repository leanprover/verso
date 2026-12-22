/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.EnvExtension
public import Lean.Data.NameMap

set_option doc.verso true

/-!
The record of the constants that {lit}`bibtex_database` defines.
-/

namespace Verso.Stem.BibTeX

open Lean

public section

/-- The constants that {lit}`bibtex_database` defines, one for each entry of a database. -/
initialize bibtexEntryExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun arrays => arrays.foldl (init := {}) fun s a => a.foldl NameSet.insert s
  }

/-- Checks whether {lit}`bibtex_database` defines a constant. -/
def isBibTeXEntry (env : Environment) (decl : Name) : Bool :=
  (bibtexEntryExt.getState env).contains decl

/--
The descriptions of the import errors of the constants that {lit}`bibtex_database` defines for
entries that couldn't be read completely.
-/
initialize bibtexImportErrorExt :
    SimplePersistentEnvExtension (Name × Array String) (NameMap (Array String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, errs) => m.insert n errs
    addImportedFn := fun arrays =>
      arrays.foldl (init := {}) fun m a => a.foldl (fun m (n, errs) => m.insert n errs) m
  }

/-- The descriptions of the import errors of a constant that {lit}`bibtex_database` defines. -/
def bibTeXImportErrors (env : Environment) (decl : Name) : Array String :=
  ((bibtexImportErrorExt.getState env).find? decl).getD #[]

end
