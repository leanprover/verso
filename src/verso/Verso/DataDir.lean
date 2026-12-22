/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Util.Path

set_option linter.missingDocs true

namespace Verso

/--
Finds Verso's data directory, which includes files that are shipped with Verso that are included
in output, such as fonts and JavaScript libraries.

When the environment variable {lit}`VERSO_DATA_DIR` is set, it is the directory. Otherwise the
directory is {lit}`verso-data` in Verso's Lean library directory, where Lake's {lit}`versoData`
target copies the files when it builds Verso. It is the first entry of the Lean search path in
{lit}`LEAN_PATH` that contains {lit}`verso-data`. Lake sets {lit}`LEAN_PATH` when it runs a program
with {lit}`lake exe` or {lit}`lake env`.
-/
public def dataDir : IO System.FilePath := do
  if let some dir ← IO.getEnv "VERSO_DATA_DIR" then
    unless dir.isEmpty do
      let dir : System.FilePath := dir
      unless ← dir.isDir do
        throw <| IO.userError s!"VERSO_DATA_DIR is `{dir}`, which isn't a directory."
      return dir
  for entry in ← Lean.addSearchPathFromEnv {} do
    let dir := entry / "verso-data"
    if ← dir.isDir then return dir
  throw <| IO.userError <|
    "Can't find Verso's data files in any directory of LEAN_PATH. Run the program with " ++
    "`lake exe` or `lake env`, which set LEAN_PATH, or set VERSO_DATA_DIR to the `verso-data` " ++
    "directory in Verso's Lean library directory. Lake copies the files there when it builds Verso."

/--
Finds the subdirectory {name}`name` of Verso's data files. It is an error if the subdirectory
doesn't exist.
-/
public def dataSubdir (name : System.FilePath) : IO System.FilePath := do
  let src := (← dataDir) / name
  unless ← src.isDir do
    throw <| IO.userError s!"Verso's data files don't include `{name}`, which should be in `{src}`."
  return src

/--
Copies the subdirectory {name}`name` from Verso's data files to {name}`dest`, with all of its contents.
-/
public def copyDataDir (name : System.FilePath) (dest : System.FilePath) : IO Unit := do
  let src ← dataSubdir name
  for file in ← src.walkDir do
    unless ← file.isDir do
      let out := dest / System.mkFilePath (file.components.drop src.components.length)
      out.parent.forM IO.FS.createDirAll
      IO.FS.writeBinFile out (← IO.FS.readBinFile file)
