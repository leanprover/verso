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

/-- A file to write, with a description of what produced it. -/
public structure PlannedFile (m : Type → Type) where
  /-- The components of the file's path, relative to the output's root. -/
  path : Array String
  /--
  A description of what produced the file. It is a noun phrase, such as {lit}`the search index`,
  that error messages use.
  -/
  producer : String
  /-- The file's contents. -/
  contents : FileContents m

/-- The files to write to an output directory, in the order in which they are written. -/
public structure FilePlan (m : Type → Type) where
  /-- The files. -/
  files : Array (PlannedFile m) := #[]

namespace FilePlan

/-- Adds a file at the path with the components {name}`path`. -/
public def add (plan : FilePlan m) (path : Array String) (producer : String)
    (contents : FileContents m) : FilePlan m :=
  { files := plan.files.push { path, producer, contents } }

/-- Adds the files of {name}`more` after those of {name}`plan`. -/
public def append (plan more : FilePlan m) : FilePlan m :=
  { files := plan.files ++ more.files }

/--
Adds copies of the file or the files in the directory at {name}`source`, with {name}`producer` as
their producer.

The copy of {name}`source` is at the path with the components {name}`dest`. A symbolic link is
reported as an error.
-/
public partial def addCopies [Monad m] [MonadLiftT IO m] [MonadBuildLog m]
    (plan : FilePlan n) (dest : Array String) (producer : String) (source : System.FilePath) :
    m (FilePlan n) := do
  if (← (source.metadata : IO _)).type == .symlink then
    reportError s!"Can't copy '{source}' - symlinks not currently supported"
  if ← (source.isDir : IO _) then
    let mut plan := plan
    for e in ← (source.readDir : IO _) do
      plan ← plan.addCopies (dest.push e.fileName) producer e.path
    return plan
  else
    return plan.add dest producer (.copy source)

/--
Describes the files of {name}`plan` that can't all be written, because one would replace another.

The descriptions name the producers of both files. Paths are compared ignoring the case of ASCII
letters. A file clashes with an earlier file at the same path, and with an earlier file whose path
is the path of the file's directory or of one of its parent directories. A file also clashes with
an earlier file in the same directory when the two spell the directory's path differently. A path
with an empty component clashes by itself.
-/
public def clashes (plan : FilePlan m) : Array String := Id.run do
  let mut out := #[]
  -- The first file at each path, by the path ignoring case.
  let mut files : Std.HashMap String (PlannedFile m) := {}
  -- The first file in each directory, with the directory's spelling in its path.
  let mut dirs : Std.HashMap String (String × PlannedFile m) := {}
  for f in plan.files do
    let path := "/".intercalate f.path.toList
    if f.path.any (·.isEmpty) then
      out := out.push s!"{f.producer.capitalize} would write `{path}`, which has a path component \
        with an empty name."
      continue
    let key := path.toLower
    if let some earlier := files[key]? then
      out := out.push (sameFile earlier f)
      continue
    if let some (_, earlier) := dirs[key]? then
      out := out.push (fileAndDir f earlier)
      continue
    files := files.insert key f
    for i in 1...f.path.size do
      let dir := "/".intercalate (f.path.extract 0 i).toList
      let dirKey := dir.toLower
      if let some earlier := files[dirKey]? then
        out := out.push (fileAndDir earlier f)
        break
      if let some (spelling, earlier) := dirs[dirKey]? then
        if spelling != dir then
          out := out.push s!"{earlier.producer.capitalize} would write `{pathString earlier}` and \
            {f.producer} would write `{path}`, whose directories `{spelling}` and `{dir}` differ \
            only in letter case."
          break
      else
        dirs := dirs.insert dirKey (dir, f)
  return out
where
  pathString (f : PlannedFile m) : String := "/".intercalate f.path.toList
  sameFile (earlier f : PlannedFile m) : String :=
    if earlier.path == f.path then
      s!"{earlier.producer.capitalize} and {f.producer} would both write `{pathString f}`."
    else
      s!"{earlier.producer.capitalize} would write `{pathString earlier}` and {f.producer} would \
        write `{pathString f}`, which differ only in letter case."
  fileAndDir (file inDir : PlannedFile m) : String :=
    s!"{file.producer.capitalize} would write the file `{pathString file}`, and {inDir.producer} \
      would write `{pathString inDir}` in a directory with the same path."

/--
Writes the files of {name}`plan` to {name}`root` in order. Directories are created when they don't
exist.
-/
public def write [Monad m] [MonadLiftT IO m] (root : System.FilePath) (plan : FilePlan m) :
    m Unit := do
  for f in plan.files do
    let path := f.path.foldl (· / ·) root
    (path.parent.forM IO.FS.createDirAll : IO _)
    match f.contents with
    | .text s => (IO.FS.writeFile path s : IO _)
    | .bytes b => (IO.FS.writeBinFile path b : IO _)
    | .copy source => (copyFileContents source path : IO _)
    | .generate contents =>
      let s ← contents
      (IO.FS.writeFile path s : IO _)
