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
  tag := "output-clashes"
  prs := []

#doc (Manual) "Clashing Output Files Are Reported" =>

* A manual's HTML output is checked before anything is written. Two files at the same path, a path that's both a file and a directory, a directory spelled two ways, or an empty path component is an error, and the message says what produced each file. Paths are compared ignoring the case of ASCII letters.
* When there's a clash, nothing is written. A manual whose parts used to overwrite each other's pages, such as two parts with the same `file` or a part with the file name `find`, now fails to build.
* `emitFindHtml`, `emitSearchResultsHtml`, `emitTocResizeJs` and `emitHtmlMulti.emitPart` are deprecated in favor of `addFindFiles`, `addSearchResultsPage`, `addSupportFiles` and `emitHtmlMulti.partFiles`.
* Copied files are copied in chunks of 128 KiB.
