/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoManual
public meta import VersoManual
import Errata

/-!
These tests check that a manual's multi-page HTML output is written only when no two of its files
or directories would replace one another.
-/

namespace Verso.Tests.VersoManual.FileClashes

open Lean Verso Genre Manual Errata
open Verso.Doc (Part)

#docs (Manual) clashing "Clashing Pages" :=
:::::::
# Notes
%%%
file := "notes"
%%%

# More Notes
%%%
file := "notes"
%%%

# NOTES

# Lookup
%%%
file := "find"
%%%

# Empty
%%%
file := ""
%%%

# Data
%%%
file := "xref.json"
%%%

# A B

# A-B
:::::::

#docs (Manual) distinct "Distinct Pages" :=
:::::::
# Notes

# More Notes

## Details
:::::::

/--
Emits multi-page HTML for {name}`doc` to a temporary directory. Returns the logged errors and
whether the site's directory exists afterwards.
-/
def emitSite (doc : Part Manual) (check : System.FilePath → IO Unit := fun _ => pure ()) :
    IO (Array String × Bool) := IO.FS.withTempDir fun destination => do
  let cfg : RenderConfig := { destination, features := {} }
  let logger ← Logger.new
  let (part, state) ← (traverseHtmlMulti cfg doc).run extension_impls% |>.run logger
  (emitHtmlMulti cfg part state).run extension_impls% |>.run logger
  let site := destination / "html-multi"
  let written ← site.pathExists
  if written then check site
  return ((← logger.errors).map (·.text), written)

/-- Every clash in a manual's pages is reported, and nothing is written. -/
@[test]
def clashesAreReported : Errata.Test := do
  let (errors, written) ← emitSite clashing.toPart
  assertBEq #[
    "The page for “Notes” and the page for “More Notes” would both write the directory `notes`.",
    "The page for “Notes” would write `notes` and the page for “NOTES” would write `NOTES`, which \
      differ only in letter case.",
    "The page for “Lookup” and the cross-reference redirection page would both write the \
      directory `find`.",
    "The page for “Empty” would write a directory with an empty name in the root directory.",
    "The page for “Data” would write the directory `xref.json`, and the cross-reference data would \
      write a file with the same path.",
    "The page for “A B” and the page for “A-B” would both write the directory `A-B`."
  ] errors
  assertBEq false written

/-- A manual whose files don't clash is written with a page for each part. -/
@[test]
def distinctPagesAreWritten : Errata.Test := do
  let (errors, written) ← emitSite distinct.toPart fun site => do
    for page in ["index.html", "Notes/index.html", "More-Notes/index.html",
        "More-Notes/Details/index.html"] do
      unless ← (site / page).pathExists do
        throw <| IO.userError s!"`{page}` wasn't written"
  assertBEq #[] errors
  assertBEq true written
