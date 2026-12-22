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
would replace one another.
-/

namespace Verso.Tests.VersoManual.FileClashes

open Lean Verso Genre Manual Errata
open Verso.Doc (Part)

#docs (Manual) samePaths "Same Paths" :=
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

# A B

# A-B

# Lookup
%%%
file := "find"
%%%
:::::::

#docs (Manual) fileAsDirectory "File as Directory" :=
:::::::
# Data
%%%
file := "xref.json"
%%%
:::::::

#docs (Manual) directoryCase "Directory Case" :=
:::::::
# Notes
:::::::

#docs (Manual) emptyName "Empty Name" :=
:::::::
# Empty
%%%
file := ""
%%%
:::::::

#docs (Manual) distinct "Distinct Pages" :=
:::::::
# Notes

# More Notes

## Details
:::::::

/-- A file that the tests copy into the output. -/
def extraFile : System.FilePath :=
  "src/tests/integration/extra-files-doc/test-data/shared/shared-file.txt"

/--
Emits multi-page HTML for {name}`doc` to a temporary directory, with {name}`extraFilesHtml` as the
extra files. Returns the logged errors and whether the site's directory exists afterwards.
-/
def emitSite (doc : Part Manual) (extraFilesHtml : List (System.FilePath × String) := [])
    (check : System.FilePath → IO Unit := fun _ => pure ()) : IO (Array String × Bool) :=
  IO.FS.withTempDir fun destination => do
    let cfg : RenderConfig := { destination, features := {}, extraFilesHtml }
    let logger ← Logger.new
    let (part, state) ← (traverseHtmlMulti cfg doc).run extension_impls% |>.run logger
    try (emitHtmlMulti cfg part state).run extension_impls% |>.run logger
    catch e => if (← logger.errors).isEmpty then throw e
    let site := destination / "html-multi"
    let written ← site.pathExists
    if written then check site
    return ((← logger.errors).map (·.text), written)

/-- Files whose paths are equal when letter case is ignored clash, and nothing is written. -/
@[test]
def samePathsClash : Errata.Test := do
  let (errors, written) ← emitSite samePaths.toPart
  assertBEq #[
    "The page for “Notes” and the page for “More Notes” would both write `notes/index.html`.",
    "The page for “Notes” would write `notes/index.html` and the page for “NOTES” would write \
      `NOTES/index.html`, which differ only in letter case.",
    "The page for “A B” and the page for “A-B” would both write `A-B/index.html`.",
    "The page for “Lookup” and the cross-reference redirection page would both write \
      `find/index.html`."
  ] errors
  assertBEq false written

/-- A file clashes with a file in a directory that has the same path. -/
@[test]
def fileAsDirectoryClashes : Errata.Test := do
  let (errors, written) ← emitSite fileAsDirectory.toPart
  assertBEq #[
    "The cross-reference data would write the file `xref.json`, and the page for “Data” would \
      write `xref.json/index.html` in a directory with the same path."
  ] errors
  assertBEq false written

/-- Files in one directory clash when their paths spell the directory differently. -/
@[test]
def directoryCaseClashes : Errata.Test := do
  let (errors, written) ← emitSite directoryCase.toPart [(extraFile, "notes/shared-file.txt")]
  assertBEq #[
    s!"The extra file `{extraFile}` would write `notes/shared-file.txt` and the page for “Notes” \
      would write `Notes/index.html`, whose directories `notes` and `Notes` differ only in letter \
      case."
  ] errors
  assertBEq false written

/-- A part with an empty file name has the path of its parent's page, so the two pages clash. -/
@[test]
def emptyNameClashes : Errata.Test := do
  let (errors, written) ← emitSite emptyName.toPart
  assertBEq #[
    "The page for “Empty Name” and the page for “Empty” would both write `index.html`."
  ] errors
  assertBEq false written

/-- A file whose path is the output's root clashes. -/
@[test]
def rootPathClashes : Errata.Test := do
  let plan := ({} : FS.FilePlan IO).add "." "the extra file `LICENSE`" (.text "")
  assertBEq #["The extra file `LICENSE` would write `.`, which is the output's root."] plan.clashes

/-- A file that's copied onto itself keeps its contents. -/
@[test]
def selfCopyKeepsContents : Errata.Test := do
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "a.txt") "contents"
    let plan := ({} : FS.FilePlan IO).add "a.txt" "the file `a.txt`" (.copy (dir / "a.txt"))
    (plan.write dir : IO Unit)
    assertBEq "contents" (← IO.FS.readFile (dir / "a.txt"))

/-- A manual whose files don't clash is written with a page for each part. -/
@[test]
def distinctPagesAreWritten : Errata.Test := do
  let (errors, written) ← emitSite distinct.toPart (check := fun site => do
    for page in ["index.html", "Notes/index.html", "More-Notes/index.html",
        "More-Notes/Details/index.html"] do
      unless ← (site / page).pathExists do
        throw <| IO.userError s!"`{page}` wasn't written")
  assertBEq #[] errors
  assertBEq true written
