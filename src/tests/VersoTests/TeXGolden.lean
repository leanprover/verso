/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

/-
Golden tests for manual-genre TeX generation. This is a non-`module` file because `VersoManual`
and the integration document fixtures are not part of the module system; the Errata runner imports
it through its non-module main.
-/
import VersoManual
import VersoTests.Integration.SampleDoc
import VersoTests.Integration.InheritanceDoc
import VersoTests.Integration.CodeContent
import VersoTests.Integration.ExtraFilesDoc
import VersoTests.Integration.Escape
import VersoTests.Integration.FrontMatter
import VersoTests.Integration.DiagramDoc
import VersoTests.Integration.TwoSideDoc
import VersoTests.Integration.CitationDoc
import VersoTests.CheckTeX
import Errata

open Verso Genre Manual
open Verso.Integration
open Errata

/--
Renders `doc` to TeX under `integration/<dir>/output`, checks the produced tree against the golden
`expected` tree, and, under `--check-tex`, confirms that `latexmk` builds the result with every
citation and cross-reference resolved. The extra-file lists place additional assets alongside the
output, matching the document's expectations.
-/
def texGolden (dir : System.FilePath) (doc : Verso.Doc.VersoDoc Manual)
    (twoside : Bool := false)
    (extraFiles extraFilesTeX : List (System.FilePath × String) := []) : Test := do
  let base : System.FilePath := "src/tests/integration" / dir
  let output := base / "output"
  if ← output.pathExists then IO.FS.removeDirAll output
  let config : Manual.Config :=
    { destination := output, emitTeX := true, emitHtmlMulti := .no, twoside, extraFiles,
      extraFilesTeX }
  let logger ← Verso.Logger.new
  emitTeX config doc.toPart |>.run (extension_impls% (genre := Verso.Genre.Manual)) |>.run logger
  goldenDir (base / "expected") output
  if ← flag "check-tex" then
    -- `-shell-escape` lets the `svg` package call Inkscape to rasterize `diagram` attachments.
    Verso.Tests.checkTeXBuilds (output / "tex") #["-lualatex", "-shell-escape"]

/-- The sample document renders to its golden TeX. -/
@[test]
def sampleDoc : Test := texGolden "sample-doc" SampleDoc.doc

/-- A document using inheritance renders to its golden TeX. -/
@[test]
def inheritanceDoc : Test := texGolden "inheritance-doc" InheritanceDoc.doc

/-- A document exercising code content renders to its golden TeX. -/
@[test]
def codeContentDoc : Test := texGolden "code-content-doc" CodeContent.doc

/-- A document with extra bundled files renders to its golden TeX. -/
@[test]
def extraFilesDoc : Test :=
  texGolden "extra-files-doc" ExtraFilesDoc.doc
    (extraFiles := [("src/tests/integration/extra-files-doc/test-data/shared", "shared")])
    (extraFilesTeX := [("src/tests/integration/extra-files-doc/test-data/TeX-only", "TeX-only")])

/-- A document exercising escaped `]` in item descriptions renders to its golden TeX. -/
@[test]
def escapeDoc : Test := texGolden "escape-doc" Escape.doc

/-- A document with front matter renders to its golden TeX. -/
@[test]
def frontMatterDoc : Test := texGolden "front-matter-doc" FrontMatter.doc

/-- A document rendered with two-sided layout renders to its golden TeX. -/
@[test]
def twoSideDoc : Test := texGolden "twoside-doc" TwoSideDoc.doc (twoside := true)

/-- A document with diagrams renders to its golden TeX. -/
@[test]
def diagramDoc : Test := texGolden "diagram-doc" DiagramDoc.doc

/-- A document with citations renders to its golden TeX and BibTeX file. -/
@[test]
def citationDoc : Test := texGolden "citation-doc" CitationDoc.doc
