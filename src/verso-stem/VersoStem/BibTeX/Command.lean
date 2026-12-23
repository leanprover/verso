/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.DocString.Add
public import VersoStem.BibTeX.Database
meta import VersoStem.BibTeX.Database
public import VersoStem.BibTeX.Import
meta import VersoStem.BibTeX.Import
public import VersoStem.BibTeX.Entries
meta import VersoStem.BibTeX.Entries
public import VersoUtil.Strings
public meta import VersoUtil.Strings

set_option doc.verso true

/-! The command that loads BibTeX files and defines their entries as references. -/

namespace Verso.Stem.BibTeX
open Verso.Strings (intercalate)

open Lean Elab Command

/-- A short description of a reference, for its docstring. -/
meta def describe (r : Reference) : String :=
  let names := r.creators.names.map (·.display)
  let who := if names.isEmpty then "" else intercalate ", " names ++ ". "
  let year := (r.year?.map (s!"{·}. ")).getD ""
  let title := RefText.plain r.title
  let errors :=
    if r.importErrors.isEmpty then
      ""
    else
      "\n\nThis entry couldn't be read completely:\n"
        ++ intercalate "\n" (r.importErrors.map (s!" * {·.describe}"))
  s!"{who}{year}{title}{errors}"

/-- How {lit}`bibtex_database` reports entries that can't be read completely. -/
meta inductive OnImportError where
  /-- No report. -/
  | silent
  /-- One warning that lists the entries. -/
  | warn
  /-- An error for each field that can't be read. -/
  | error
deriving BEq

/-- The most entries that the warning about import errors names. -/
meta def maxNamedEntries : Nat := 20

/--
Loads BibTeX files and defines each of their entries as a {name}`Reference`.

Each path is relative to the directory of the Lean file that contains the command. The files load
together, in order, so a later file sees the {lit}`@string` definitions of an earlier one. Each
entry becomes a constant in the current namespace whose name is the entry's key, as one name
component.

An entry with a field that can't be read is still defined, with the field's errors in its
{name}`Reference.importErrors`. Citing it is an error when output is generated, unless the citation
has the flag {lit}`+allowImportErrors`. The option {lit}`onImportError` sets how the command reports such entries:
{lit}`.silent` doesn't report them, {lit}`.warn` gives one warning that lists them, and
{lit}`.error` gives an error for each field. The default is {lit}`.warn`.
-/
syntax (name := bibtexDatabase)
  "bibtex_database" (" (" &"onImportError" " := " term ")")? (ppSpace str)+
  : command

/-- Loads the files of a {lit}`bibtex_database` command and defines their entries. -/
meta def loadDatabase (cmd : Syntax) (policy : OnImportError) (files : Array (TSyntax `str))
    : CommandElabM Unit := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let paths := files.map fun file => dir / file.getString
  for file in files, path in paths do
    unless ← path.pathExists do
      throwErrorAt file "File not found: {path}"
  let (db, messages) ← Database.load paths
  let loaded := files.zip paths
  -- Each message and entry is from a loaded file. The command is the fallback position.
  let fileStx (path : String) : Syntax :=
    (loaded.find? (·.2.toString == path)).map (·.1.raw) |>.getD cmd
  let shortName (path : String) : String :=
    (loaded.find? (·.2.toString == path)).map (·.1.getString) |>.getD path
  for msg in messages do
    let text := m!"{shortName msg.file}:{msg.pos.line}:{msg.pos.column}: {msg.text}"
    match msg.severity with
    | .error => logErrorAt (fileStx msg.file) text
    | .warning => logWarningAt (fileStx msg.file) text
  let ns ← getCurrNamespace
  let origin :=
    let file := System.FilePath.mk (← getFileName)
    file.fileName.getD file.toString
  let mut failed : Array String := #[]
  for entry in db.references do
    let (stx, place) :=
      match entry.source? with
      | some (file, pos) => (fileStx file, s!"{shortName file}:{pos.line}:{pos.column}")
      | none => (cmd, origin)
    for w in entry.warnings do
      logWarningAt stx m!"{place}: `{entry.key}`: {w}"
    let importErrors :=
      entry.reference.importErrors.map fun e => { e with origin, file := shortName e.file }
    let reference := { entry.reference with importErrors }
    unless importErrors.isEmpty do
      failed := failed.push entry.key
      if policy == .error then
        for e in importErrors do
          let fileStx := (files.find? (·.getString == e.file)).map (·.raw) |>.getD cmd
          logErrorAt fileStx m!"{e.place}: `{e.key}`: The field `{e.field}`: {e.message}"
    let declName := ns ++ Name.mkSimple entry.key
    if (← getEnv).contains declName then
      logErrorAt stx
        m!"{place}: The entry `{entry.key}` can't be defined, because '{declName}' \
          already exists"
      continue
    liftCoreM <| addAndCompile <| .defnDecl {
      name := declName
      levelParams := []
      type := mkConst ``Reference
      value := toExpr reference
      hints := .opaque
      safety := .safe
    }
    addDocStringCore declName (describe reference)
    modifyEnv (bibtexEntryExt.tag · declName)
    unless importErrors.isEmpty do
      modifyEnv (bibtexImportErrorExt.insert · declName (importErrors.map (·.describe)))
  if policy == .warn && !failed.isEmpty then
    let named := failed.extract 0 maxNamedEntries |>.map (s!"`{·}`")
    let more :=
      if failed.size > maxNamedEntries then s!" and {failed.size - maxNamedEntries} more" else ""
    let count := if failed.size == 1 then "1 entry" else s!"{failed.size} entries"
    logWarningAt cmd m!"{count} couldn't be read completely: {intercalate ", " named}{more}"

@[command_elab bibtexDatabase]
public meta def elabBibtexDatabase : CommandElab := fun stx => do
  -- The option is the group `(onImportError := p)`, whose fourth part is `p`.
  let policy ←
    if stx[1].getNumArgs == 0 then
      pure OnImportError.warn
    else
      let p := stx[1][3]
      match p with
      | `(.silent) => pure .silent
      | `(.warn) => pure .warn
      | `(.error) => pure .error
      | _ => throwErrorAt p "Expected `.silent`, `.warn` or `.error`"
  let files := stx[2].getArgs.map (⟨·⟩ : Syntax → TSyntax `str)
  loadDatabase stx policy files
