/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Errata
public import VersoGen.Doc.Basic
import VersoGen.Server.Basic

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
