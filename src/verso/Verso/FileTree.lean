/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.BuildLog
public import Verso.FS

set_option doc.verso true
set_option linter.missingDocs true

namespace Verso.FS

/-- The contents of a file to write. -/
public inductive FileContents (m : Type → Type) where
  /-- Text, which is written as UTF-8. -/
  | text (contents : String)
  /-- Bytes. -/
  | bytes (contents : ByteArray)
  /--
  A copy of the file at {name}`source`. A relative {name}`source` is relative to the current working
  directory, which is the project root when Lake runs the program.
  -/
  | copy (source : System.FilePath)
  /-- Text that an action computes when the file is written. -/
  | generate (contents : m String)

/--
A file or a directory of files to write, with a description of what produced each entry.

The description of a producer is a noun phrase, such as {lit}`the search index`, that error messages
use. Directories with the same name in the same directory are merged, unless more than one of them
is exclusive.
-/
public inductive FileTree (m : Type → Type) where
  /-- A file. -/
  | file (producer : String) (contents : FileContents m)
  /-- A directory. Its entries are written in order, and a name can occur more than once. -/
  | dir (producer : String) (exclusive : Bool) (entries : Array (String × FileTree m))

namespace FileTree

/-- An empty directory that isn't exclusive. -/
public def empty (producer : String) : FileTree m := .dir producer false #[]

public instance : Inhabited (FileTree m) := ⟨empty ""⟩

/-- The description of what produced the entry. -/
public def producer : FileTree m → String
  | .file p _ | .dir p _ _ => p

/-- Checks whether the entry is a directory. -/
public def isDir : FileTree m → Bool
  | .file .. => false
  | .dir .. => true

/-- Checks whether the entry is an exclusive directory. -/
public def isExclusive : FileTree m → Bool
  | .file .. => false
  | .dir _ x _ => x

/--
Adds {name}`node` to {name}`tree` at {name}`path`, which is relative to the tree's root.

The parent directories of {name}`path` are the first directories in the tree with those names. When
no such directory exists, a new one with the producer of {name}`node` is added, and it isn't
exclusive. Components of {name}`path` that are empty or {lit}`.` are skipped. When no components
remain and {name}`node` is a directory, its entries are added to the root.
-/
public def insert (tree : FileTree m) (path : System.FilePath) (node : FileTree m) : FileTree m :=
  go (path.components.filter fun c => c != "" && c != ".") tree
where
  go : List String → FileTree m → FileTree m
    | [], .dir p x entries =>
      match node with
      | .dir _ _ more => .dir p x (entries ++ more)
      | .file .. => .dir p x entries
    | _, t@(.file ..) => t
    | [name], .dir p x entries => .dir p x (entries.push (name, node))
    | name :: rest, .dir p x entries =>
      match entries.findIdx? fun (n, t) => n == name && t.isDir with
      | some i => .dir p x (entries.modify i fun (n, t) => (n, go rest t))
      | none => .dir p x (entries.push (name, go rest (empty node.producer)))

/--
Reads the file or directory at {name}`source` into a tree whose files are copies.

Every entry has the producer {name}`producer`, and no directory is exclusive. A symbolic link is
reported as an error.
-/
public partial def ofPath [Monad m] [MonadLiftT IO m] [MonadBuildLog m]
    (producer : String) (source : System.FilePath) : m (FileTree n) := do
  if (← (source.metadata : IO _)).type == .symlink then
    reportError s!"Can't copy '{source}' - symlinks not currently supported"
  if ← (source.isDir : IO _) then
    let entries ← (source.readDir : IO _)
    let entries ← entries.mapM fun e => return (e.fileName, ← ofPath producer e.path)
    return .dir producer false entries
  else
    return .file producer (.copy source)

/--
Describes the entries of {name}`tree` that can't all be written, because one would replace another.

Two entries clash when they are in the same directory and their names are equal when the case of
ASCII letters is ignored, unless they are directories with the same name and at most one of them is
exclusive. An entry with an empty name also clashes. The contents of directories that don't clash are checked
together. Paths in the descriptions are relative to the root of {name}`tree`.
-/
public partial def clashes (tree : FileTree m) : Array String :=
  go "" tree
where
  go (dir : String) : FileTree m → Array String
    | .file .. => #[]
    | .dir _ _ entries => Id.run do
      let mut index : Std.HashMap String Nat := {}
      let mut groups : Array (Array (String × FileTree m)) := #[]
      for (name, t) in entries do
        let key := name.toLower
        if let some i := index[key]? then
          groups := groups.modify i (·.push (name, t))
        else
          index := index.insert key groups.size
          groups := groups.push #[(name, t)]
      let mut out := #[]
      for group in groups do
        let some (name, first) := group[0]? | continue
        if name.isEmpty then
          out := out ++ group.map fun (_, t) => emptyName dir t
          continue
        let mut clashed := false
        for h : i in 1...group.size do
          let entry := group[i]
          if let some earlier := (group.extract 0 i).find? (clash · entry) then
            out := out.push (describe dir earlier entry)
            clashed := true
        unless clashed do
          let contents := group.flatMap fun
            | (_, .dir _ _ es) => es
            | _ => #[]
          out := out ++ go (child dir name) (.dir first.producer false contents)
      return out
  child (dir name : String) : String := if dir.isEmpty then name else s!"{dir}/{name}"
  clash : String × FileTree m → String × FileTree m → Bool
    | (n₁, t₁), (n₂, t₂) =>
      !t₁.isDir || !t₂.isDir || n₁ != n₂ || (t₁.isExclusive && t₂.isExclusive)
  kind (t : FileTree m) : String := if t.isDir then "directory" else "file"
  describe (dir : String) : String × FileTree m → String × FileTree m → String
    | (n₁, t₁), (n₂, t₂) =>
      if n₁ != n₂ then
        s!"{t₁.producer.capitalize} would write `{child dir n₁}` and {t₂.producer} would write \
          `{child dir n₂}`, which differ only in letter case."
      else if t₁.isDir == t₂.isDir then
        s!"{t₁.producer.capitalize} and {t₂.producer} would both write the {kind t₁} \
          `{child dir n₁}`."
      else
        s!"{t₁.producer.capitalize} would write the {kind t₁} `{child dir n₁}`, and {t₂.producer} \
          would write a {kind t₂} with the same path."
  emptyName (dir : String) (t : FileTree m) : String :=
    let place := if dir.isEmpty then "the root directory" else s!"`{dir}`"
    s!"{t.producer.capitalize} would write a {kind t} with an empty name in {place}."

/-- Writes {name}`tree` to {name}`path`, creating directories that don't exist. -/
public partial def write [Monad m] [MonadLiftT IO m]
    (path : System.FilePath) (tree : FileTree m) : m Unit :=
  match tree with
  | .file _ (.text s) => (IO.FS.writeFile path s : IO _)
  | .file _ (.bytes b) => (IO.FS.writeBinFile path b : IO _)
  | .file _ (.copy source) => (do IO.FS.writeBinFile path (← IO.FS.readBinFile source) : IO _)
  | .file _ (.generate contents) => do
    let s ← contents
    (IO.FS.writeFile path s : IO _)
  | .dir _ _ entries => do
    (ensureDir path : IO _)
    for (name, t) in entries do
      write (path / name) t
