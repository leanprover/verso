/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VersoManual
public meta import VersoManual
meta import Illuminate
import Errata

namespace Verso.Integration.Epub

open Verso Genre Manual InlineLean

#docs (Manual) doc "Lean & λ" :=
:::::::
%%%
tag := "title"
authors := ["A & B"]
%%%

Copyright fixture.

Start with {ref "first"}[the first chapter].

# First
%%%
tag := "first"
%%%

See {ref "nested"}[the next section] and {ref "title"}[the title page].

![A square](/images/square.svg?version=1#square)

[Download the handout](./notes/handout%20one.txt?download=1).

[View the square](/images/square.svg#square).

```diagram (cssWidth := "10em")
Illuminate.Diagram.rect 30 20
```

```lean
-- Double a natural number: n ↦ 2 * n.
def twice (n : Nat) : Nat :=
  2 * n
```

```exampleFile other "Proof.lean"
example : True := by
  trivial
```

:::table +header (tag := "terms") (caption := "Terms & meanings")
* * Term
  * Meaning
* * `Nat.succ`
  * Successor
:::

# Second
%%%
tag := "second"
%%%

## Nested
%%%
tag := "nested"
shortTitle := "Nested section"
%%%

### Proof
%%%
tag := "proofs"
%%%

Return to {ref "first"}[the first chapter].

```lean (name := proof)
example (n : Nat) : n = n ∧ n = n := by
  constructor
  trace_state
  all_goals rfl
```

```leanOutput proof
case left
n : Nat
⊢ n = n

case right
n : Nat
⊢ n = n
```

```lean +error (name := missingName)
#check missingEpubFixtureName
```

```leanOutput missingName
Unknown identifier `missingEpubFixtureName`
```

## Summary
%%%
tag := "summary"
%%%

Key points.

## Further reading
%%%
tag := "reading"
%%%

Return to {ref "summary"}[the summary].
:::::::

private def buildEpub (part : Verso.Doc.Part Manual) (config : RenderConfig)
    (options : List String := []) : IO System.FilePath := do
  let args := ["--without-html-multi", "--with-epub", "--epub-language", "en-US"] ++ options
  let code ← manualMain part args (config := config) (extensionImpls := extension_impls%)
  unless code == 0 do
    throw <| IO.userError s!"EPUB export exited with code {code}"

  return config.destination / "book.epub"

/-- Builds a book with chapters, cross-references, highlighted code, and assets. -/
private def buildFixture (destination : System.FilePath) (options : List String := []) : IO System.FilePath := do
  let image := destination / "square.svg"
  let notes := destination / "notes"
  IO.FS.createDirAll notes
  IO.FS.writeFile image
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"10\" height=\"10\"><rect id=\"square\" width=\"10\" height=\"10\"/></svg>"
  IO.FS.writeFile (notes / "handout one.txt") "A handout.\n"

  buildEpub doc.toPart { destination, extraFiles := [(image, "images/square.svg"), (notes, "notes")] } options

private def readEntry (book : System.FilePath) (name : String) : IO String := do
  let out ← IO.Process.output { cmd := "unzip", args := #["-p", book.toString, name] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"Could not extract {name}: {out.stderr}"

  return out.stdout

private def expectText (entry needle : String) : IO Unit := do
  unless (entry.splitOn needle).length > 1 do
    throw <| IO.userError s!"Expected to find {needle.quote} in {entry}"

/-- Checks the fixture against the EPUB 3 rules when a checker is available. -/
private def validate (jar : String) (book : System.FilePath) : IO Unit := do
  let out ← IO.Process.output {
    cmd := "java", args := #["-jar", jar, book.toString, "--failonwarnings"]
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"EPUBCheck failed:\n{out.stdout}\n{out.stderr}"

/-- Rebuilds the selectable text in the first highlighted listing from its XHTML. -/
private def checkListing (chapter : String) : IO Unit := do
  let script := "import sys, xml.etree.ElementTree as ET
ns = {'h': 'http://www.w3.org/1999/xhtml'}
for code in ET.parse(sys.stdin).findall('.//h:pre/h:code', ns):
    if 'hl' in code.get('class', '').split():
        sys.stdout.write(''.join(code.itertext()))
        break
"
  let text ← IO.Process.run { cmd := "python3", args := #["-c", script] } (some chapter)
  let expected := "-- Double a natural number: n ↦ 2 * n.\ndef twice (n : Nat) : Nat :=\n  2 * n\n"

  unless text == expected do
    throw <| IO.userError s!"Lean listing text changed: expected {expected.quote}, got {text.quote}"

/-- Checks the structure and selected content of the fixture archive. -/
private def checkBook (jar : Option String) : IO Unit := IO.FS.withTempDir fun destination => do
  let book ← buildFixture destination
  jar.forM (validate · book)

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
  expectText opf "href=\"asset-1.svg\" media-type=\"image/svg+xml\""
  expectText opf "href=\"asset-2.txt\" media-type=\"text/plain\" fallback=\"fallback-1\""
  expectText opf "<itemref idref=\"asset-1\" linear=\"no\"/>"
  expectText opf "href=\"asset-3.svg\" media-type=\"image/svg+xml\""

  let nav ← readEntry book "EPUB/nav.xhtml"
  expectText nav "epub:type=\"toc\""
  expectText nav "epub:type=\"landmarks\""
  expectText nav "epub:type=\"titlepage\" href=\"title.xhtml\""
  expectText nav "epub:type=\"bodymatter\" href=\"section-first.xhtml\""
  expectText nav "href=\"section-first.xhtml\">First</a>"
  expectText nav "href=\"section-second.xhtml\">Second</a><ol><li>"
  expectText nav "href=\"section-second.xhtml#nested\">Nested section</a><ol><li>"
  expectText nav "href=\"section-second.xhtml#proofs\">Proof</a></li></ol></li><li>"

  let first ← readEntry book "EPUB/section-first.xhtml"
  if jar.isSome then checkListing first

  expectText first "xml:lang=\"en-US\""
  expectText first "href=\"section-second.xhtml#nested\""
  expectText first "href=\"title.xhtml#title\""
  expectText first "src=\"asset-1.svg#square\""
  expectText first "href=\"asset-2.txt\""
  expectText first "href=\"asset-1.svg#square\""
  expectText first "<img src=\"asset-3.svg\" alt=\"Diagram\"/>"
  expectText first "\n  <"

  let css ← readEntry book "EPUB/book.css"
  expectText first "href=\"book.css\""
  expectText first "<pre><code class=\"hl lean block\""
  expectText first "class=\"keyword token\">def</span>"
  expectText first "class=\"literal number token\">2</span>"
  expectText first "class=\"comment line token\""
  expectText first "<p class=\"example-file-label\">File: <code>Proof.lean</code></p>"
  expectText first "<pre><code>example : True := by\n  trivial\n</code></pre>"
  expectText first "<caption>Terms &amp; meanings</caption>"
  expectText first "<th scope=\"col\"><p>Term</p></th>"
  expectText css "table-layout: fixed"
  expectText css "white-space: pre-wrap"
  expectText css "overflow-wrap: anywhere"
  expectText css ".hl.lean .keyword"
  expectText css ".hl.lean .literal"
  expectText css ".hl.lean .comment"

  expectText (← readEntry book "EPUB/asset-1.svg") "<rect"
  expectText (← readEntry book "EPUB/asset-2.txt") "A handout."
  expectText (← readEntry book "EPUB/asset-2.txt.xhtml") "<pre>A handout."
  expectText (← readEntry book "EPUB/asset-3.svg") "<svg xmlns=\"http://www.w3.org/2000/svg\""

  let second ← readEntry book "EPUB/section-second.xhtml"
  expectText second "</h1><section><h2 id=\"nested\""
  expectText second "href=\"section-first.xhtml#first\""
  expectText second "<p class=\"lean-output-label\">Lean goals</p>"
  expectText second "<p class=\"lean-output-label\">Lean error</p>"
  expectText second "<span class=\"case-label\">case left</span>\n"
  expectText second "<span class=\"case-label\">case right</span>\n"
  expectText second "<span class=\"colon\"> : </span>"
  expectText second "</span>\n</span><span class=\"conclusion\">"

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
  checkBook (← Errata.option? "epubcheck-jar")

private def checkEdition (jar : Option String) : IO Unit := IO.FS.withTempDir fun destination => do
  let cover := destination / "cover.png"
  -- A one-pixel white PNG.
  IO.FS.writeBinFile cover ⟨#[137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82,
    0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0, 144, 119, 83, 222, 0, 0, 0, 12, 73, 68, 65, 84,
    120, 156, 99, 248, 255, 255, 63, 0, 5, 254, 2, 254, 13, 239, 70, 184, 0, 0, 0, 0, 73, 69,
    78, 68, 174, 66, 96, 130]⟩
  let book ← buildFixture destination ["--epub-cover", cover.toString, "--epub-edition", "Second edition",
    "--epub-rights", "CC BY 4.0", "--epub-lean-version", "4.33.0"]
  jar.forM (validate · book)

  let opf ← readEntry book "EPUB/book.opf"
  expectText opf "<dc:rights>CC BY 4.0</dc:rights>"
  expectText opf "<meta property=\"dcterms:hasVersion\">Second edition</meta>"
  expectText opf "href=\"cover.png\" media-type=\"image/png\" properties=\"cover-image\""
  expectText opf "<spine><itemref idref=\"cover\"/><itemref idref=\"chapter-0\"/>"

  let page ← readEntry book "EPUB/cover.xhtml"
  expectText page "<img src=\"cover.png\" alt=\"Lean &amp; λ\"/>"

  let nav ← readEntry book "EPUB/nav.xhtml"
  expectText nav "epub:type=\"cover\" href=\"cover.xhtml\""

  let title ← readEntry book "EPUB/title.xhtml"
  expectText title "</h1><div class=\"authors\"><span class=\"author\">A &amp; B</span></div>"
  expectText title "<p>Second edition</p><p>Tested with Lean 4.33.0</p><p>Copyright fixture.</p>"

/-- Checks publication metadata, the cover, and the author placement. -/
@[test]
def exportsEdition : Errata.Test := do
  checkEdition (← Errata.option? "epubcheck-jar")

private def checkSplit (jar : Option String) : IO Unit := IO.FS.withTempDir fun destination => do
  let book ← buildFixture destination ["--epub-max-page-bytes", "1"]
  jar.forM (validate · book)

  let first ← readEntry book "EPUB/section-first.xhtml"
  expectText first "href=\"section-nested.xhtml#nested\""

  let nested ← readEntry book "EPUB/section-nested.xhtml"
  expectText nested "<h2 id=\"nested\""

  let proof ← readEntry book "EPUB/section-proofs.xhtml"
  expectText proof "<h3 id=\"proofs\""
  expectText proof "href=\"section-first.xhtml#first\""

  let nav ← readEntry book "EPUB/nav.xhtml"
  expectText nav "href=\"section-proofs.xhtml#proofs\">Proof</a>"

/-- Checks section headings and links after splitting a chapter. -/
@[test]
def splitsChapters : Errata.Test := do
  checkSplit (← Errata.option? "epubcheck-jar")

private def checkGrouping (jar : Option String) : IO Unit := IO.FS.withTempDir fun destination => do
  let book ← buildFixture destination ["--epub-max-page-bytes", "512"]
  jar.forM (validate · book)

  let nav ← readEntry book "EPUB/nav.xhtml"
  expectText nav "href=\"section-summary.xhtml#reading\">Further reading</a>"

  let page ← readEntry book "EPUB/section-summary.xhtml"
  expectText page "<h2 id=\"summary\""
  expectText page "<p>Key points.</p></section><section><h2 id=\"reading\""
  expectText page "<a href=\"#summary\">the summary</a>"

  let opf ← readEntry book "EPUB/book.opf"
  let paths := #["title", "section-first", "section-second", "section-proofs", "section-summary"]
  let mut spine := "<spine>"
  for (path, i) in paths.zipIdx do
    expectText opf s!"<item id=\"chapter-{i}\" href=\"{path}.xhtml\""
    spine := spine ++ s!"<itemref idref=\"chapter-{i}\"/>"

  expectText opf (spine ++ "<itemref idref=\"asset-")

/-- Checks grouping within a file and reading order across files. -/
@[test]
def groupsSections : Errata.Test := do
  checkGrouping (← Errata.option? "epubcheck-jar")

#docs (Manual) mathDoc "EPUB math" :=
:::::::
A fraction: $`\frac{1}{2}\,x`.

A sum: $$`\sum_{i=1}^n i`.
:::::::

private def checkMath (jar : String) : IO Unit := IO.FS.withTempDir fun destination => do
  let book ← buildEpub mathDoc.toPart { destination }
  validate jar book

  let opf ← readEntry book "EPUB/book.opf"
  expectText opf "href=\"title.xhtml\" media-type=\"application/xhtml+xml\" properties=\"mathml\""

  let body ← readEntry book "EPUB/title.xhtml"
  expectText body "<span class=\"math-inline\">"
  expectText body "<span class=\"math-display\">"
  expectText body "<math xmlns=\"http://www.w3.org/1998/Math/MathML\">"
  expectText body "<mfrac><mn>1</mn><mn>2</mn></mfrac>"
  expectText body "<math xmlns=\"http://www.w3.org/1998/Math/MathML\" display=\"block\">"
  expectText body "<munderover>"

/-- Checks the inline and display MathML produced by the build-time renderer. -/
@[test]
def exportsMath : Errata.Test := do
  if let some jar ← Errata.option? "epubcheck-jar" then
    checkMath jar

#docs (Manual) brokenLink "Broken EPUB link" :=
:::::::
[Missing handout](/missing.txt).
:::::::

private def checkMissingAsset : IO Unit := IO.FS.withTempDir fun destination => do
  let error ← try
    let args := ["--without-html-multi", "--with-epub"]
    let _ ← manualMain brokenLink.toPart args (config := { destination })
      (extensionImpls := extension_impls%)
    pure ""
  catch e =>
    pure e.toString

  expectText error "EPUB asset not found: missing.txt"

/-- Rejects a local link whose target is missing. -/
@[test]
def rejectsMissingAsset : Errata.Test := do
  checkMissingAsset

end Verso.Integration.Epub
