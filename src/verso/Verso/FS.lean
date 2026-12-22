/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.BuildLog
set_option doc.verso true

namespace Verso.FS

open IO.FS

/--
Ensures that {name}`dir` exists and is a directory. If {name}`dir` does not exist, then it and any
necessary parents are created. If it does exist, but is not a directory, then an error is thrown.
-/
public def ensureDir (dir : System.FilePath) : IO Unit := do
  if !(← dir.pathExists) then
    createDirAll dir
  if !(← dir.isDir) then
    throw (↑ s!"Not a directory: {dir}")

/-- The size in bytes of the chunks that files are copied in: 128 KiB. -/
public def copyChunkSize : USize := 128 * 1024

/--
Copies the contents of the file {name}`src` to {name}`tgt`, which is created or replaced. The
contents are copied in chunks of {name}`copyChunkSize` bytes.
-/
public def copyFileContents (src tgt : System.FilePath) : IO Unit :=
  withFile src .read fun h =>
    withFile tgt .write fun h' => do
      let mut buf ← h.read copyChunkSize
      while !buf.isEmpty do
        h'.write buf
        buf ← h.read copyChunkSize

/--
Recursively copies a directory of files from {name}`src` to {name}`tgt`. Any errors are reported via
{name}`MonadBuildLog`, and paths that don't satisfy {name}`copyFile` are skipped.
-/
public partial def copyRecursively
    [Monad m] [MonadLiftT IO m] [MonadBuildLog m]
    (src tgt : System.FilePath) (copyFile : System.FilePath → IO Bool := fun _ => pure true) :
    m Unit := do
  unless ← (copyFile src : IO _) do return
  if (← (src.metadata : IO _)).type == .symlink then
    Verso.reportError s!"Can't copy '{src}' - symlinks not currently supported"
  if ← (src.isDir : IO _) then
    (ensureDir tgt : IO _)
    for d in ← (src.readDir : IO _) do
      copyRecursively d.path (tgt / d.fileName) (copyFile := copyFile)
  else
    (copyFileContents src tgt : IO _)
