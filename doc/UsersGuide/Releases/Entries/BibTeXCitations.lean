/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := false
  tag := "bibtex-citations"
  prs := []

#doc (Manual) "BibTeX Databases and Works Cited" =>

Manuals and articles can {ref "citations"}[cite entries of BibTeX databases] and references that are written in Lean.
The `bibtex_database` command defines each entry of `.bib` files as a reference named by its key, the citation roles take references with optional locators and notes, and a bibliography section that lists the cited works with links back to their citations is added after the main matter.
In a manual's TeX output, citations use `biblatex` with `biber`.
Each article template renders citations in the way that its document class expects: `acmart` uses natbib and ACM's BibTeX style, or `biblatex` when its `natbib` option is off; `llncs` uses Springer's BibTeX styles; `amsart` and the standard article class use `biblatex`; and the HTML template adds a bibliography section.
A citation style that an edition's class can't express is an error that says which option to change.
An entry with a field that can't be read is still defined; citing it is an error when output is generated, unless the citation has the flag `+allowImportErrors`.
In HTML, each bibliography entry shows what identifies the work, and clicking it opens the work's complete details with its DOI, eprint and other identifiers as links.
The {name Bibliography.Citable}`Citable` type and its records are deprecated in favor of {name Verso.Stem.Reference}`Reference`; citations of them still work, through a conversion to references.
The parser and the citation system are in the `VersoStem` library, so other STEM genres can use them.
