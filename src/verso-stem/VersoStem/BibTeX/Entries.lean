/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.EnvExtension

set_option doc.verso true

/-! The record of the constants that {lit}`bibtex_database` defines. -/

namespace Verso.Stem.BibTeX

open Lean

/-- The constants that {lit}`bibtex_database` defines, one for each entry of a database. -/
public initialize bibtexEntryExt : TagDeclarationExtension ← mkTagDeclarationExtension

/-- Checks whether {lit}`bibtex_database` defines a constant. -/
public def isBibTeXEntry (env : Environment) (decl : Name) : Bool :=
  bibtexEntryExt.isTagged env decl

/--
The descriptions of the import errors of the constants that {lit}`bibtex_database` defines for
entries that couldn't be read completely.
-/
public initialize bibtexImportErrorExt : MapDeclarationExtension (Array String) ←
  mkMapDeclarationExtension

/-- The descriptions of the import errors of a constant that {lit}`bibtex_database` defines. -/
public def bibTeXImportErrors (env : Environment) (decl : Name) : Array String :=
  (bibtexImportErrorExt.find? env decl).getD #[]
