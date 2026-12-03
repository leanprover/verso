/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VersoManual
public meta import VersoManual
import Errata

namespace Verso.Integration.Epub

open Verso Genre Manual InlineLean

#docs (Manual) doc "Lean & λ" :=
:::::::
%%%
tag := "title"
authors := ["A & B"]
%%%

Start with {ref "first"}[the first chapter].

# First
%%%
tag := "first"
%%%

See {ref "nested"}[the next section] and {ref "title"}[the title page].

![A square](/images/square.svg)

```lean
def twice (n : Nat) : Nat :=
  n + n
```

# Second
%%%
tag := "second"
%%%

## Nested
%%%
tag := "nested"
%%%

Return to {ref "first"}[the first chapter].

```lean (name := proof)
example : True ∧ True := by
  constructor
  trace_state
  all_goals trivial
```

```leanOutput proof
case left
⊢ True

case right
⊢ True
```
:::::::

/-- Builds a book with chapters, cross-references, highlighted code, and an image. -/
private def buildFixture (destination : System.FilePath) : IO System.FilePath := do
  let source := destination / "square.svg"
  IO.FS.createDirAll destination
  IO.FS.writeFile source
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"10\" height=\"10\"><rect width=\"10\" height=\"10\"/></svg>"

  let cfg : RenderConfig := { destination, extraFiles := [(source, "images/square.svg")] }
  let args := ["--without-html-multi", "--with-epub", "--epub-language", "en-US"]
  let code ← manualMain doc.toPart args (config := cfg) (extensionImpls := extension_impls%)
  unless code == 0 do
    throw <| IO.userError s!"EPUB export exited with code {code}"

  return destination / "book.epub"

private def readEntry (book : System.FilePath) (name : String) : IO String := do
  let out ← IO.Process.output { cmd := "unzip", args := #["-p", book.toString, name] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"Could not extract {name}: {out.stderr}"

  return out.stdout

private def expectText (entry needle : String) : IO Unit := do
  unless (entry.splitOn needle).length > 1 do
    throw <| IO.userError s!"Expected to find {needle.quote} in {entry}"

/-- Checks the structure and selected content of the fixture archive. -/
private def checkBook : IO Unit := IO.FS.withTempDir fun destination => do
  let book ← buildFixture destination
  let bytes ← IO.FS.readBinFile book

  -- The EPUB container starts with an uncompressed mimetype entry with no extra fields.
  let header := bytes.extract 0 38
  unless header[0]! == 0x50 && header[1]! == 0x4b && header[2]! == 3 && header[3]! == 4 &&
      header[8]! == 0 && header[9]! == 0 && header[28]! == 0 && header[29]! == 0 &&
      header.extract 30 38 == "mimetype".toByteArray do
    throw <| IO.userError "Expected mimetype as the first ZIP entry, stored without extra fields"

  unless (← readEntry book "mimetype") == "application/epub+zip" do
    throw <| IO.userError "Wrong EPUB media type"

  let container ← readEntry book "META-INF/container.xml"
  expectText container "full-path=\"EPUB/book.opf\""

  let opf ← readEntry book "EPUB/book.opf"
  expectText opf "<dc:title>Lean &amp; λ</dc:title>"
  expectText opf "<dc:creator>A &amp; B</dc:creator>"
  expectText opf "<dc:language>en-US</dc:language>"
  expectText opf "<spine><itemref idref=\"chapter-0\"/><itemref idref=\"chapter-1\"/><itemref idref=\"chapter-2\"/>"
  expectText opf "href=\"image-1.svg\" media-type=\"image/svg+xml\""

  let nav ← readEntry book "EPUB/nav.xhtml"
  expectText nav "epub:type=\"toc\""
  expectText nav "href=\"chapter-1.xhtml\">First</a>"
  expectText nav "href=\"chapter-2.xhtml\">Second</a>"

  let first ← readEntry book "EPUB/chapter-1.xhtml"
  expectText first "xml:lang=\"en-US\""
  expectText first "href=\"chapter-2.xhtml#nested\""
  expectText first "href=\"title.xhtml#title\""
  expectText first "src=\"image-1.svg\""
  expectText first "<pre><code class=\"hl lean block\""
  expectText first "\n  <"
  expectText (← readEntry book "EPUB/image-1.svg") "<rect"

  let second ← readEntry book "EPUB/chapter-2.xhtml"
  expectText second "id=\"nested\""
  expectText second "href=\"chapter-1.xhtml#first\""
  expectText second "<span class=\"case-label\">left</span>"
  expectText second "<span class=\"case-label\">right</span>"

  -- Named goals belong in the output block.
  let listing := (second.splitOn "</pre>").headD ""
  unless (listing.splitOn "verso-message").length == 1 do
    throw <| IO.userError "A diagnostic was inserted into the code listing"

  for control in ["<input", "<label", "tactic-toggle", "checked=", " for="] do
    unless (second.splitOn control).length == 1 do
      throw <| IO.userError s!"Found a proof-state control in EPUB: {control}"

  for mode in ["html-single", "html-multi"] do
    if ← (destination / mode).pathExists then
      throw <| IO.userError s!"EPUB-only build wrote {mode}"

  let disabled := destination / "disabled"
  let args := ["--without-html-multi", "--with-epub", "--without-epub"]
  let code ← manualMain doc.toPart args (config := { destination := disabled })
    (extensionImpls := extension_impls%)

  unless code == 0 && !(← (disabled / "book.epub").pathExists) do
    throw <| IO.userError "--without-epub did not disable the export"

/-- Checks the EPUB container, manifest, navigation, chapter links, and code whitespace. -/
@[test]
def exportsManual : Errata.Test := do
  checkBook

end Verso.Integration.Epub
