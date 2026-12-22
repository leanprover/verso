/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata

open Errata

namespace Verso.Tests

/--
The lines of a LaTeX log that report an unresolved citation or reference after the final pass.
-/
def unresolvedReferences (log : String) : List String :=
  log.splitOn "\n" |>.filter fun line =>
    ["Warning: Citation", "Warning: Reference", "There were undefined", "Empty bibliography"].any
      (line.contains ·)

/--
Builds {lit}`main.tex` in a directory with {lit}`latexmk` and fails unless the PDF builds with every
citation and cross-reference resolved.

{lit}`latexmk` reads the directory's {lit}`latexmkrc` and runs biber or BibTeX when the document
asks for them. The extra arguments go before the file name, so they can choose the engine.
-/
def checkTeXBuilds (dir : System.FilePath) (args : Array String := #[]) : Test := do
  let out ← IO.Process.output {
    cwd := dir
    cmd := "latexmk"
    args := args ++ #["-interaction=nonstopmode", "-halt-on-error", "main.tex"]
  }
  let logFile := dir / "main.log"
  let log ← if ← logFile.pathExists then IO.FS.readFile logFile else pure ""
  unless out.exitCode == 0 do
    -- LaTeX writes its diagnostics to stdout and `main.log`, so the failure shows all three.
    fail s!"latexmk exited with code {out.exitCode} in {dir}"
      (detail? := some s!"stdout:\n{out.stdout}\nstderr:\n{out.stderr}\n{logFile}:\n{log}")
  let unresolved := unresolvedReferences log
  unless unresolved.isEmpty do
    fail s!"{dir}/main.tex has unresolved citations or references"
      (detail? := some ("\n".intercalate unresolved))
