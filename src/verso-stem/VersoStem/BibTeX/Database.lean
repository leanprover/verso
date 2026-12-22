/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.Data.HashMap
public import Lean.Data.Json
public import Lean.ToExpr
public import VersoStem.BibTeX.Parser

set_option doc.verso true

/-!
BibTeX databases.

A database holds the entries of one or more files after macro expansion and {lit}`crossref`
inheritance.
-/

namespace Verso.Stem.BibTeX

open Lean (Position Json ToJson FromJson ToExpr)

public section

/-- An entry of a database. -/
structure Entry where
  /-- The entry's key, as written. -/
  key : String
  /-- The entry's type in lower case, such as {lit}`article`. -/
  type : String
  /--
  The entry's fields, in source order.

  Each field is a name in lower case and a value. The value is TeX source in which macros are
  expanded and each run of whitespace is one space.
  -/
  fields : Array (String × String)
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

/-- Returns the value of a field. Letter case in {name}`name` is insignificant. -/
def Entry.field? (entry : Entry) (name : String) : Option String :=
  let name := name.toLower
  entry.fields.findSome? fun (n, v) => if n == name then some v else none

/--
Writes an entry as BibTeX source.

Each value is written in braces, so the result doesn't depend on macros. An entry that has a
closing brace in its key is written in parentheses.
-/
def Entry.toBibTeX (entry : Entry) : String := Id.run do
  let (openDelim, closeDelim) := if entry.key.contains '}' then ("(", ")") else ("{", "}")
  let mut out := s!"@{entry.type}{openDelim}{entry.key}"
  for (name, value) in entry.fields do
    out := out ++ s!",\n  {name} = \{{value}}"
  return out ++ s!"\n{closeDelim}\n"

/-- A BibTeX database. -/
structure Database where
  private mk ::
  /-- The entries, in file order. -/
  entries : Array Entry
  /-- The text of all {lit}`@preamble`s, in file order. -/
  preamble : String
  /-- The index of each entry by its key in lower case. -/
  private index : Std.HashMap String Nat
  /-- The file and position of each entry, in the order of the entries, when they are known. -/
  sources : Array (String × Position) := #[]
  /--
  The file and position of each field of each entry, in the order of the entries, when they are
  known. An inherited field has the position of the parent's field.
  -/
  fieldSources : Array (Array (String × String × Position)) := #[]
  /-- The names of the fields that each entry inherits from its {lit}`crossref` parent. -/
  inheritedFields : Array (Array String) := #[]

/--
Builds a database from entries.

When two entries have the same key up to letter case, lookup finds the first one.
-/
def Database.ofEntries (entries : Array Entry) (preamble : String := "") : Database := Id.run do
  let mut index : Std.HashMap String Nat := {}
  for h : i in [0:entries.size] do
    index := index.insertIfNew entries[i].key.toLower i
  return ⟨entries, preamble, index, #[], #[], #[]⟩

instance : Inhabited Database := ⟨.ofEntries #[]⟩

/-- The file and position of an entry of a database, when it is known. -/
def Database.source? (db : Database) (i : Nat) : Option (String × Position) := db.sources[i]?

/-- The file and position of a field of an entry of a database, when they are known. -/
def Database.fieldSource? (db : Database) (i : Nat) (field : String) : Option (String × Position) :=
  db.fieldSources[i]? >>= (·.findSome? fun (name, file, pos) =>
    if name == field then some (file, pos) else none)

/-- Checks whether an entry of a database inherits a field from its {lit}`crossref` parent. -/
def Database.inherits (db : Database) (i : Nat) (field : String) : Bool :=
  (db.inheritedFields[i]?.getD #[]).contains field

/-- Finds the position of the entry that has a key. Letter case in the key is insignificant. -/
def Database.findIdx? (db : Database) (key : String) : Option Nat :=
  db.index[key.toLower]?

/-- Finds the entry that has a key. Letter case in the key is insignificant. -/
def Database.find? (db : Database) (key : String) : Option Entry := do
  db.entries[← db.findIdx? key]?

instance : ToJson Database where
  toJson db := .mkObj [
    ("preamble", db.preamble), ("entries", ToJson.toJson db.entries),
    ("sources", ToJson.toJson db.sources), ("fieldSources", ToJson.toJson db.fieldSources),
    ("inheritedFields", ToJson.toJson db.inheritedFields)]

instance : FromJson Database where
  fromJson? json := private do
    let preamble ← json.getObjValAs? String "preamble"
    let entries ← json.getObjValAs? (Array Entry) "entries"
    let sources ← json.getObjValAs? (Array (String × Position)) "sources"
    let fieldSources ← json.getObjValAs? (Array (Array (String × String × Position))) "fieldSources"
    let inheritedFields ← json.getObjValAs? (Array (Array String)) "inheritedFields"
    return { Database.ofEntries entries preamble with sources, fieldSources, inheritedFields }

/-- The macros that are defined before the first file is read. -/
def defaultMacros : Array (String × String) := #[
  ("jan", "January"), ("feb", "February"), ("mar", "March"), ("apr", "April"),
  ("may", "May"), ("jun", "June"), ("jul", "July"), ("aug", "August"),
  ("sep", "September"), ("oct", "October"), ("nov", "November"), ("dec", "December")
]

/-- Replaces each run of whitespace with one space. -/
def collapseWhitespace (text : String) : String := Id.run do
  let mut out := ""
  let mut afterSpace := false
  for c in text.toList do
    if isWhitespace c then
      unless afterSpace do out := out.push ' '
      afterSpace := true
    else
      out := out.push c
      afterSpace := false
  return out

end

/-- The state of a load. -/
private structure Loader where
  macros : Std.HashMap String String := .ofList defaultMacros.toList
  entries : Array Entry := #[]
  /-- The file and position of each entry. -/
  sources : Array (String × Position) := #[]
  /-- The name, file and position of each field of each entry. -/
  fieldSources : Array (Array (String × String × Position)) := #[]
  /-- The names of the fields that each entry inherits. -/
  inheritedFields : Array (Array String) := #[]
  index : Std.HashMap String Nat := {}
  preamble : String := ""
  keys : Std.HashSet String := {}
  messages : Array Message := #[]

private abbrev LoadM := StateM Loader

private def log (severity : Severity) (file : String) (pos : Position) (text : String) :
    LoadM Unit :=
  modify fun s => { s with messages := s.messages.push { severity, file, pos, text } }

/--
Expands the macros of a value and joins its parts.

The macro {name}`defining?` is the one that the value defines.
-/
private def expand (file : String) (pos : Position) (parts : Array ValuePart)
    (defining? : Option String := none) : LoadM String := do
  let mut out := ""
  for part in parts do
    match part with
    | .braced text | .quoted text | .number text => out := out ++ text
    | .macro name =>
      let name := name.toLower
      if defining? == some name then
        log .warning file pos s!"macro `{name}` is used in its own definition"
      else if let some value := (← get).macros[name]? then
        out := out ++ value
      else
        log .warning file pos s!"macro `{name}` is undefined"
  return collapseWhitespace out

/-- Removes the space at each end of a collapsed value. -/
private def trimValue (value : String) : String :=
  let value := if value.startsWith " " then value.drop 1 |>.toString else value
  if value.endsWith " " then value.dropEnd 1 |>.toString else value

private def loadItem (file : String) : Item → LoadM Unit
  | .preamble pos value => do
    let text ← expand file pos value
    modify fun s => { s with preamble := s.preamble ++ text }
  | .string pos name value? => do
    let name := name.toLower
    -- A definition with a syntax error defines the macro as its own name.
    let text ← match value? with
      | some value => expand file pos value (defining? := some name)
      | none => pure name
    modify fun s => { s with macros := s.macros.insert name text }
  | .incomplete pos value defining? => do
    discard <| expand file pos value (defining? := defining?.map (·.toLower))
  | .entry pos type key fields => do
    let mut entry : Entry := { key, type := type.toLower, fields := #[] }
    let mut positions := #[]
    for field in fields do
      let name := field.name.toLower
      let value := trimValue (← expand file field.pos field.value)
      if entry.fields.any (·.1 == name) then
        log .warning file field.pos s!"ignoring the extra `{name}` field of `{key}`"
      else
        entry := { entry with fields := entry.fields.push (name, value) }
        positions := positions.push (name, file, field.pos)
    modify fun s => { s with
      index := s.index.insert key.toLower s.entries.size
      entries := s.entries.push entry
      sources := s.sources.push (file, pos)
      fieldSources := s.fieldSources.push positions
      inheritedFields := s.inheritedFields.push #[] }

private def loadFile (file : String) (contents : String) : LoadM Unit := do
  let parsed := parse file contents (← get).keys
  modify fun s => { s with keys := parsed.keys }
  let before := (← get).messages.size
  modify fun s => { s with messages := s.messages ++ parsed.messages }
  for item in parsed.items do
    loadItem file item
  -- Orders the messages of this file by position.
  modify fun s =>
    let fileMessages := s.messages.extract before s.messages.size
    let sorted := fileMessages.qsort fun a b =>
      a.pos.line < b.pos.line || (a.pos.line == b.pos.line && a.pos.column < b.pos.column)
    { s with messages := s.messages.extract 0 before ++ sorted }

/--
Applies {lit}`crossref` inheritance.

Each entry that refers to a parent gets the parent's fields that it lacks. The entries are
processed in order, so an entry inherits from its parent's parent only when the parent comes first.
-/
private def inherit : LoadM Unit := do
  for i in [0:(← get).entries.size] do
    let s ← get
    let entry := s.entries[i]!
    let some ref := entry.field? "crossref" | continue
    let some p := s.index[ref.toLower]? | continue
    let some parent := s.entries[p]? | continue
    let mut fields := entry.fields.map fun (name, value) =>
      if name == "crossref" then (name, parent.key) else (name, value)
    let mut positions := s.fieldSources[i]!
    let parentPositions := s.fieldSources[p]!
    let mut inherited := #[]
    for (name, value) in parent.fields do
      unless name == "crossref" || fields.any (·.1 == name) do
        fields := fields.push (name, value)
        inherited := inherited.push name
        if let some source := parentPositions.find? (·.1 == name) then
          positions := positions.push source
    set { s with
      entries := s.entries.set! i { entry with fields }
      fieldSources := s.fieldSources.set! i positions
      inheritedFields := s.inheritedFields.set! i inherited }
  for i in [0:(← get).entries.size] do
    let s ← get
    let entry := s.entries[i]!
    let (file, pos) := s.sources[i]!
    let some ref := entry.field? "crossref" | continue
    match s.index[ref.toLower]? >>= (s.entries[·]?) with
    | none =>
      log .error file pos s!"`{entry.key}` has a crossref to `{ref}`, which doesn't exist"
      let fields := entry.fields.filter (·.1 != "crossref")
      modify fun s => { s with entries := s.entries.set! i { entry with fields } }
    | some parent =>
      if (parent.field? "crossref").isSome then
        log .warning file pos
          s!"`{entry.key}` has a crossref to `{parent.key}`, which also has a crossref"

public section

/--
Builds a database from the contents of files.

Each file is a name and its contents. The files are read in order, and a later file sees the
macros and the entry keys of the earlier ones. The messages are the errors and warnings of all
files.
-/
def Database.ofFiles (files : Array (String × String)) : Database × Array Message :=
  let load : LoadM Unit := do
    for (file, contents) in files do
      loadFile file contents
    inherit
  let ((), s) := load.run {}
  (⟨s.entries, s.preamble, s.index, s.sources, s.fieldSources, s.inheritedFields⟩, s.messages)

/--
Reads files and builds a database from their contents.

A file that isn't valid UTF-8 is read as Latin-1, with a warning.
-/
def Database.load (paths : Array System.FilePath) : IO (Database × Array Message) := do
  let mut files := #[]
  let mut encodingWarnings : Array Message := #[]
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    match String.fromUTF8? bytes with
    | some contents => files := files.push (path.toString, contents)
    | none =>
      let contents := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
      files := files.push (path.toString, contents)
      encodingWarnings := encodingWarnings.push {
        severity := .warning, file := path.toString, pos := ⟨1, 0⟩
        text := "the file isn't valid UTF-8, so it was read as Latin-1" }
  let (db, messages) := Database.ofFiles files
  return (db, encodingWarnings ++ messages)
