/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Errata
public import VersoGen.Doc.Basic
import VersoGen.Server.Basic
import VersoGen.Edit.Script

set_option doc.verso true

open Errata VersoGen.Doc.SurfaceDoc VersoGen.Doc.SurfaceDoc.Unidentified VersoGen.Server

namespace Verso.Tests.VersoGen

public def para (s : String) : Block := .para #[.text s]

/--
Whether the test is skipped because language servers can't be run on this platform. A skipped test
logs the reason.
-/
public def skipped : TestM Bool := do
  let some reason ← unsupportedHere? | return false
  IO.println s!"Skipped: {reason}"
  return true

/--
The build targets that the executable {name}`exe` of the root Lake config file needs, as
{lit}`lake translate-config` writes them in a TOML configuration.
-/
def exeNeeds (exe : String) : TestM (Array String) := do
  let dir := scratchDir "." "exe-needs"
  let file := dir / s!"{exe}.toml"
  IO.FS.createDirAll dir
  if ← file.pathExists then IO.FS.removeFile file
  let out ← IO.Process.output
    { cmd := "lake", args := #["translate-config", "toml", file.toString] }
  unless out.exitCode == 0 do
    fail "lake translate-config failed" (detail? := some out.stderr)
  let mut inExe := false
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.startsWith "[" then inExe := false
    if line == s!"name = \"«{exe}»\"" then inExe := true
    if inExe then
      if let [_, value] := line.splitOn "needs = " then
        return ← IO.ofExcept (Lean.Json.parse value >>= Lean.fromJson?)
  return #[]

/--
Checks that the executable {name}`exe` needs what the documents of each genre profile import. Each
import is named as a module with a facet, or as the shared library of the library that has its name.
Lake builds nothing for a module without a facet in {lit}`needs`.
-/
public def assertNeedsImports (exe : String) : TestM Unit := do
  let needs ← exeNeeds exe
  for p in VersoGen.Edit.profiles do
    for m in p.imports do
      assertTrue (needs.any fun k => k.startsWith s!"+{m}:" || k == s!"{m}:shared")
        s!"{exe} needs {m}, which the genre profile {p.name} imports"
