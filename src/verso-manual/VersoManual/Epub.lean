/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VersoManual.Basic
public import Verso.BuildLog
import Std.Time
import VersoManual.Epub.Math
import VersoManual.Html
import Verso.Output.Html
import Verso.Output.Html.Hoist
import Verso.Output.Html.Nesting
import Verso.Output.Html.Xml
import VersoUtil.Zip

/-! EPUB export for manuals. The exporter uses the same content renderers as the website. -/

namespace Verso.Genre.Manual.Epub

open Lean (FromJson Html ToJson)
open Std (HashMap)
open Verso.Doc (Part)
open Verso.Multi (AllRemotes)
open Verso.Output.Html

/-- Optional cover and publication details for an EPUB edition. -/
public structure Edition where
  /-- Path to a PNG or JPEG cover image. -/
  cover : Option System.FilePath := none
  /-- Edition name or number. -/
  label : Option String := none
  /-- Copyright or license statement for the package metadata. -/
  rights : Option String := none
  /-- Lean version tested by the book, which may differ from the build toolchain. -/
  leanVersion : Option String := none
  deriving ToJson, FromJson

private def element (tag : String) (attrs : Array (String × String) := #[])
    (children : Array Html := #[]) : Html :=
  .element tag attrs (.seq children)

private def textElement (tag text : String) (attrs : Array (String × String) := #[]) : Html :=
  .element tag attrs (.text text)

private def xhtml (language title : String) (body : Html) : Html :=
  let head := element "head" (children := #[
    textElement "title" title,
    element "link" #[("rel", "stylesheet"), ("href", "book.css")]
  ])

  element "html" #[("xmlns", "http://www.w3.org/1999/xhtml"),
    ("xmlns:epub", "http://www.idpf.org/2007/ops"), ("lang", language), ("xml:lang", language)]
    #[head, .element "body" #[] body]

private structure Chapter where
  title : String
  path : String
  body : Html
  bytes : Nat := 0
  mathml : Bool := false

private abbrev ChapterM :=
  StateT (Verso.Code.Hover.State Html) (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO)))

private def getAttr (attrs : Array (String × String)) (key : String) : Option String :=
  (attrs.find? (·.1 == key)).map (·.2)

private def hasClass (attrs : Array (String × String)) (name : String) : Bool :=
  ((getAttr attrs "class").getD "").splitOn " " |>.contains name

/-- Prepares the content tree for readers that do not run the site's scripts. -/
private def prepare (body : Html) : Html := Id.run do
  let body := Hoist.postprocess body
  let body := body.rewritePost fun
    | .element tag attrs children =>
      if tag ∈ ["script", "style", "iframe", "input", "button"] ||
          hasClass attrs "permalink-widget" then .empty
      else
        let attrs := attrs.filter fun (key, _) =>
          !key.startsWith "on" && !key.startsWith "data-" && key != "srcset"

        -- The web stylesheet makes these code nodes look like blocks.
        if tag == "code" && hasClass attrs "block" then
          html%{<pre><code {...attrs}>{children}</code></pre>}
        else
          .element tag attrs children
    | .raw "&shy;" => .empty
    | node => node

  return repairNesting body

private def sectionId (state : TraverseState) (part : Part Manual) : IO String := do
  let some tag := (part.metadata.bind (·.id)).bind (fun id => state.externalTags[id]?)
    | throw <| IO.userError s!"Missing EPUB section tag: {part.titleString}"
  return tag.htmlId.toString

private def makeChapter (title path : String) (body : Html) : Chapter :=
  let bytes := (renderXml body).utf8ByteSize - (renderXml .empty).utf8ByteSize
  { title, path, body, bytes }

/-- Groups consecutive section pages within the size target. -/
private def groupPages (limit : Nat) (first : Chapter) (rest : Array Chapter) : Array Chapter := Id.run do
  let mut pages := #[]
  let mut pending := first
  for page in rest do
    let size := pending.bytes + page.bytes
    if size <= limit then
      pending := { pending with body := pending.body ++ page.body, bytes := size }
    else
      pages := pages.push pending
      pending := page

  return pages.push pending

/-- Renders each section once and splits large subtrees at section boundaries. -/
private partial def sectionPages (limit : Nat) (state : TraverseState)
    (render : TraverseContext → Part Manual → ChapterM Html)
    (context : TraverseContext) (part : Part Manual) : ChapterM (Array Chapter) := do
  let id ← sectionId state part
  let intro ← render context { part with subParts := #[] }
  let first := makeChapter part.titleString s!"section-{id}.xhtml" (prepare intro)
  if part.subParts.isEmpty then return #[first]

  let pages ← part.subParts.mapM fun p => sectionPages limit state render (context.inPart p) p
  let rest := pages.flatten
  let size := rest.foldl (fun n page => n + page.bytes) first.bytes

  -- When the subtree fits, all its children fit. Keep them nested in this section.
  if limit == 0 || size <= limit then
    let children := Html.seq (rest.map (·.body))
    let body := match first.body with
      | .element "section" attrs content => .element "section" attrs (content ++ children)
      | content => content ++ children
    return #[{ first with body, bytes := size }]

  return groupPages limit first rest

/-- Records the chapter file that contains each anchor in the rendered content. -/
private def anchorPages (chapters : Array Chapter) : HashMap String String :=
  chapters.foldl (fun pages chapter => collect chapter.path pages chapter.body) {}
where
  collect (path : String) (pages : HashMap String String) : Html → HashMap String String
    | .element _ attrs children =>
      let pages := if let some id := getAttr attrs "id" then pages.insert id path else pages
      collect path pages children
    | .seq nodes => nodes.attach.foldl (fun pages ⟨node, _⟩ => collect path pages node) pages
    | _ => pages

private structure Asset where
  path : String
  mime : String
  contents : ByteArray
  linkTitle : Option String := none

private inductive AssetKey where
  | file (path : String)
  | diagram (svg : String)
deriving BEq, Hashable

private abbrev Assets := HashMap AssetKey Asset

private def mediaType (ext : String) : Option String :=
  match ext with
  | "png" => some "image/png"
  | "gif" => some "image/gif"
  | "jpg" | "jpeg" => some "image/jpeg"
  | "svg" => some "image/svg+xml"
  | "webp" => some "image/webp"
  | "txt" => some "text/plain"
  | "pdf" => some "application/pdf"
  | "zip" => some "application/zip"
  | _ => none

private def readCover (file : System.FilePath) : IO Asset := do
  let (path, mime) ← match (file.extension.getD "").toLower with
    | "png" => pure ("cover.png", "image/png")
    | "jpg" | "jpeg" => pure ("cover.jpg", "image/jpeg")
    | _ => throw <| IO.userError s!"EPUB cover must be PNG or JPEG: {file}"

  return { path, mime, contents := ← IO.FS.readBinFile file }

private def isExternal (url : String) : Bool :=
  url.startsWith "//" || (url.toSlice.takeWhile (· ∉ ['/', '?', '#'])).contains ':'

/-- Splits a local URL into a site path and fragment. Queries do not address EPUB resources. -/
private def splitUrl (url : String) : String × String :=
  let path := url.toSlice.takeWhile (· ∉ ['?', '#'])
  let fragment := url.toSlice.dropWhile (· != '#')
  (path.toString, fragment.toString)

/-- Resolves a site path without walking above the root of the configured files. -/
private def assetPath (path : String) : IO String := do
  let mut parts := #[]
  for part in (System.Uri.unescapeUri path).splitOn "/" do
    if part.contains '\\' || part.contains ':' || part.contains '\x00' ||
        (parts.isEmpty && part == "..") then
      throw <| IO.userError s!"Invalid EPUB asset path: {path}"
    if part == ".." then
      parts := parts.pop
    else if part != "." && !part.isEmpty then
      parts := parts.push part

  return String.intercalate "/" parts.toList

/-- Finds a resource in the same input paths as the web build. -/
private def assetContents (files : List (System.FilePath × String)) (state : TraverseState)
    (path : String) : IO ByteArray := do
  if let some name := path.dropPrefix? "-verso-data/" then
    for file in state.extraDataFiles do
      if file.filename == name.toString then
        return file.contents

  for (source, destination) in files.reverse do
    if path == destination then
      return ← IO.FS.readBinFile source

    let dirPrefix :=
      if destination.isEmpty || destination.endsWith "/" then destination else destination ++ "/"

    if let some rest := path.dropPrefix? dirPrefix then
      let file := source / rest.toString
      if ← file.pathExists then
        return ← IO.FS.readBinFile file

  throw <| IO.userError s!"EPUB asset not found: {path}"

/-- Assigns one archive path to each referenced local asset. -/
private def addAsset (files : List (System.FilePath × String)) (state : TraverseState)
    (urlPath : String) (image : Bool) : StateT Assets IO String := do
  let path ← assetPath urlPath
  let ext := ((System.FilePath.mk path).extension.getD "").toLower
  let some mime := mediaType ext | throw <| IO.userError s!"Unsupported EPUB asset type: {urlPath}"
  if image && !mime.startsWith "image/" then
    throw <| IO.userError s!"Expected an EPUB image: {urlPath}"

  let name := (System.FilePath.mk path).fileName.getD path
  let key := AssetKey.file path
  let asset ← if let some asset := (← get)[key]? then pure asset else do
    let contents ← assetContents files state path
    pure { path := s!"asset-{(← get : Assets).size + 1}.{ext}", mime, contents }

  let asset := if image then asset else { asset with linkTitle := some name }
  modify (·.insert key asset)
  return asset.path

/-- Packages the SVG emitted by the Manual diagram block. -/
private def addDiagram (svg : String) : StateT Assets IO String := do
  let key := AssetKey.diagram svg
  if let some asset := (← get)[key]? then return asset.path

  let path := s!"asset-{(← get : Assets).size + 1}.svg"
  modify (·.insert key { path, mime := "image/svg+xml", contents := svg.toByteArray })
  return path

/-- Resolves links to either a chapter or a packaged asset. -/
private def link (files : List (System.FilePath × String)) (state : TraverseState)
    (anchors : HashMap String String) (chapter url : String) :
    StateT Assets IO String := do
  if url.startsWith "//" then return "https:" ++ url
  if isExternal url then return url

  let (path, fragment) := splitUrl url
  if path.isEmpty || path == "/" then
    if fragment.isEmpty || fragment == "#" then
      return if path == "/" then "title.xhtml" else chapter

    let id := System.Uri.unescapeUri (fragment.drop 1).toString
    let some target := anchors[id]?
      | throw <| IO.userError s!"EPUB link in {chapter} has no target: {url}"
    return if chapter == target then fragment else target ++ fragment

  return (← addAsset files state path false) ++ fragment

private def chapterBody (files : List (System.FilePath × String)) (state : TraverseState)
    (anchors : HashMap String String) (chapter : Chapter) : StateT Assets IO Html :=
  chapter.body.rewritePostM fun
    | h@(.element "a" attrs _) => do
      let some url := getAttr attrs "href" | return h
      return h.setAttribute "href" (← link files state anchors chapter.path url)
    | h@(.element "img" attrs _) => do
      let alt := (getAttr attrs "alt").getD ""
      let some url := getAttr attrs "src" | return .text alt

      -- Use the alternate text for remote images so the chapter works offline.
      if isExternal url then return .text alt

      let (path, fragment) := splitUrl url
      let path ← addAsset files state path true
      let src := if path.endsWith ".svg" then path ++ fragment else path
      return h.setAttribute "src" src |>.setAttribute "alt" alt
    | h@(.element "div" attrs (.raw svg)) => do
      if !hasClass attrs "diagram" || !svg.startsWith "<svg " then return h

      let src ← addDiagram svg
      return .element "div" attrs (element "img" #[("src", src), ("alt", "Diagram")])
    | h => pure h

private def tocItem (part : Part Manual) (href : String) (sections : Array Html) : Html :=
  let title := (part.metadata.bind (·.shortTitle)).getD part.titleString
  let entry := textElement "a" title #[("href", href)]
  let children := if sections.isEmpty then #[entry] else
    #[entry, element "ol" (children := sections)]

  element "li" (children := children)

private partial def sectionItem (state : TraverseState) (anchors : HashMap String String)
    (part : Part Manual) (root : Bool := false) : IO Html := do
  let id ← sectionId state part
  let some path := anchors[id]?
    | throw <| IO.userError s!"Missing EPUB section anchor: {id}"

  let children ← part.subParts.mapM fun p => sectionItem state anchors p
  let href := if root then path else path ++ "#" ++ System.Uri.escapeUri id
  return tocItem part href children

private def landmark (kind href title : String) : Html :=
  element "li" (children := #[textElement "a" title #[("epub:type", kind), ("href", href)]])

/-- Builds the navigation list from the part tree and its rendered anchors. -/
private def navigation (language : String) (text : Part Manual) (state : TraverseState)
    (anchors : HashMap String String) (hasCover : Bool) : IO Html := do
  let items ← text.subParts.mapM fun p => sectionItem state anchors p true
  let items := #[tocItem text "title.xhtml" #[]] ++ items
  let nav := element "nav" #[("epub:type", "toc")]
    #[textElement "h1" "Contents", element "ol" (children := items)]

  let cover := if hasCover then #[landmark "cover" "cover.xhtml" "Cover"] else #[]
  let start ← text.subParts[0]?.mapM fun part => do
    let id ← sectionId state part
    let some path := anchors[id]?
      | throw <| IO.userError s!"Missing EPUB section anchor: {id}"
    return landmark "bodymatter" path "Start of text"
  let links := cover ++ #[landmark "titlepage" "title.xhtml" "Title page"] ++ start.toArray
  let landmarks := element "nav" #[("epub:type", "landmarks")]
    #[textElement "h2" "Landmarks", element "ol" (children := links)]

  return xhtml language "Contents" (nav ++ landmarks)

private def manifestItem (id path mime : String) (attrs : Array (String × String) := #[]) : Html :=
  element "item" (#[ ("id", id), ("href", path), ("media-type", mime) ] ++ attrs)

private def fallbackPath (asset : Asset) : String := asset.path ++ ".xhtml"

/-- Builds a reading-system fallback for a linked file that is not a content document. -/
private def assetFallback (language : String) (asset : Asset) : Option Html := do
  let title ← asset.linkTitle
  if asset.mime == "image/svg+xml" then none else
    let body :=
      if asset.mime.startsWith "image/" then
        element "img" #[("src", asset.path), ("alt", title)]
      else if let some text := if asset.mime == "text/plain" then String.fromUTF8? asset.contents else none then
        textElement "pre" text
      else
        textElement "p" s!"Find this file at EPUB/{asset.path} inside the EPUB archive."

    some (xhtml language title (.seq #[textElement "h1" title, body]))

/-- Builds the OPF package with the book metadata, file list, and reading order. -/
private def package (title language : String) (authors : List String) (modified : String)
    (edition : Edition) (cover : Option Asset) (chapters : Array Chapter) (assets : Array Asset) : Html :=
  let id := s!"urn:verso:{hash (title, authors)}"
  let metadata := element "metadata" #[("xmlns:dc", "http://purl.org/dc/elements/1.1/")] <|
    #[textElement "dc:identifier" id #[("id", "book-id")],
      textElement "dc:title" title, textElement "dc:language" language,
      textElement "meta" modified #[("property", "dcterms:modified")]] ++
    authors.toArray.map (textElement "dc:creator" ·) ++
    edition.rights.toArray.map (textElement "dc:rights" ·) ++
    edition.label.toArray.map (textElement "meta" · #[("property", "dcterms:hasVersion")])

  let xhtmlMime := "application/xhtml+xml"
  let coverItems := cover.toArray.flatMap fun image => #[
    manifestItem "cover" "cover.xhtml" xhtmlMime,
    manifestItem "cover-image" image.path image.mime #[("properties", "cover-image")]]
  let chapterItems := chapters.mapIdx fun i chapter =>
    let attrs := if chapter.mathml then #[("properties", "mathml")] else #[]
    manifestItem s!"chapter-{i}" chapter.path xhtmlMime attrs
  let (assetItems, assetRefs) := Id.run do
    let mut items := #[]
    let mut refs := #[]
    for (asset, i) in assets.zipIdx do
      let id := s!"asset-{i}"
      let mut attrs := #[]

      -- Hyperlink targets belong in the spine. Foreign documents need a fallback.
      if asset.linkTitle.isSome then
        refs := refs.push (element "itemref" #[("idref", id), ("linear", "no")])
        if asset.mime != "image/svg+xml" then
          let fallback := s!"fallback-{i}"
          items := items.push (manifestItem fallback (fallbackPath asset) xhtmlMime)
          attrs := #[("fallback", fallback)]

      items := items.push (manifestItem id asset.path asset.mime attrs)

    return (items, refs)

  let manifest := element "manifest" (children :=
    #[manifestItem "nav" "nav.xhtml" xhtmlMime #[("properties", "nav")],
      manifestItem "css" "book.css" "text/css"] ++ coverItems ++ chapterItems ++ assetItems)
  let coverRefs := cover.toArray.map fun _ => element "itemref" #[("idref", "cover")]
  let chapterRefs := chapters.mapIdx fun i _ => element "itemref" #[("idref", s!"chapter-{i}")]
  let spine := element "spine" (children := coverRefs ++ chapterRefs ++ assetRefs)

  element "package" #[("xmlns", "http://www.idpf.org/2007/opf"),
    ("version", "3.0"), ("unique-identifier", "book-id")] #[metadata, manifest, spine]

private def container : Html :=
  let rootfile := element "rootfile"
    #[("full-path", "EPUB/book.opf"), ("media-type", "application/oebps-package+xml")]
  let rootfiles := element "rootfiles" (children := #[rootfile])

  element "container" #[("xmlns", "urn:oasis:names:tc:opendocument:xmlns:container"),
    ("version", "1.0")] #[rootfiles]

private def css : String :=
  "pre {
  white-space: pre-wrap;
  word-wrap: break-word;
  overflow-wrap: break-word;
  overflow-wrap: anywhere;
}
pre, code { font-family: monospace; }
pre code { white-space: inherit; }

/* Pair token colors with a code background for consistent contrast. */
.hl.lean { color: #242424; background-color: #f6f5f2; }
pre > code.hl.lean { display: block; }
pre.hl.lean, pre > code.hl.lean { padding: 0.5em; }
.hl.lean a { color: inherit; }

.hl.lean .keyword, .hl.lean .sort { color: #75338a; font-weight: bold; }
.hl.lean .const, .hl.lean .module-name { color: #245681; }
.hl.lean .literal { color: #815013; }
.hl.lean .comment { color: #4c6460; font-style: italic; }
.hl.lean .var, .hl.lean .level-var { font-style: italic; }

@media (prefers-color-scheme: dark) {
  .hl.lean { color: #e6e6e6; background-color: #242424; }
  .hl.lean .keyword, .hl.lean .sort { color: #dda6ed; }
  .hl.lean .const, .hl.lean .module-name { color: #9acaef; }
  .hl.lean .literal { color: #f2c078; }
  .hl.lean .comment { color: #a4c0b9; }
}

img { max-width: 100%; height: auto; }
.cover { margin: 0; text-align: center; }
.author { display: block; }
.diagram { max-width: 100%; }
.diagram img { width: 100%; }

table { width: 100%; table-layout: fixed; border-collapse: collapse; }
caption { text-align: start; font-weight: bold; margin-bottom: 0.25em; }
th, td {
  padding: 0.3em;
  vertical-align: top;
  word-wrap: break-word;
  overflow-wrap: anywhere;
}
th { text-align: start; border-bottom: 1px solid currentcolor; }
th > p, td > p { margin: 0; }

.math-inline, .math-display { max-width: 100%; overflow-x: auto; }
.math-inline { display: inline-block; vertical-align: middle; }
.math-display { display: block; }

.lean-output-label, .example-file-label {
  font-weight: bold;
  margin-bottom: 0.25em;
  page-break-after: avoid;
}
.lean-output > pre, .example-file > pre { margin-top: 0; }
.case-label { font-weight: bold; }
.interaction .input { font-weight: bold; }
"

/-- Writes an EPUB from a manual traversed in single-page mode. -/
public def write (output : System.FilePath) (language : String) (maxPageBytes : Nat) (edition : Edition)
    (files : List (System.FilePath × String)) (text : Part Manual) (state : TraverseState)
    (linkTargets : Verso.Code.LinkTargets TraverseContext) :
    ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO)) Unit := do
  let context : TraverseContext := {}
  let options : Verso.Code.HighlightHtmlM.Options := { interactive := false }
  let definitionIds := state.definitionIds context
  let render := fun (context : TraverseContext) (part : Part Manual) =>
    Manual.toHtml { static := true, headerLevel := max 1 context.headers.size }
      context state definitionIds linkTargets options part

  let cover ← edition.cover.mapM fun file => liftM (readCover file)
  let authors := text.metadata.map (·.authors) |>.getD []
  let (chapters, _) ← (do
    let opts : Verso.Doc.Html.Options := { static := true }
    let title := Html.seq (← text.title.mapM
      (Manual.toHtml opts context state definitionIds linkTargets options))
    let heading := partHeading state context (text.metadata.bind (·.id)) 1 title
      (showNumber := false) (showPermalink := false)
    let intro := Html.seq (← text.content.mapM
      (Manual.toHtml opts context state definitionIds linkTargets options))
    let version := edition.leanVersion.toArray.map (fun v => textElement "p" s!"Tested with Lean {v}")
    let details := edition.label.toArray.map (textElement "p" ·) ++ version
    let titlePage := Html.titlePage heading authors (text.metadata.bind (·.authorshipNote))
      (.seq details ++ intro)
    let body := element "section" #[("epub:type", "titlepage")] #[titlePage]
    let first := makeChapter text.titleString "title.xhtml" (prepare body)
    let chapters ← text.subParts.mapM fun part =>
      sectionPages maxPageBytes state render (context.inPart part) part

    pure (#[first] ++ chapters.flatten) : ChapterM (Array Chapter)).run .empty

  let bodies ← Math.render (chapters.map (·.body))
  let chapters := chapters.zipWith (fun chapter (body, mathml) => { chapter with body, mathml }) bodies
  let anchors := anchorPages chapters
  let (contents, assets) ← (chapters.mapM fun chapter => do
    let body ← chapterBody files state anchors chapter
    let path := "EPUB/" ++ chapter.path
    return (path, (renderXml (xhtml language chapter.title body)).toByteArray)).run {}

  let nav ← navigation language text state anchors cover.isSome
  let assets := (assets.toArray.map (·.2)).qsort (fun a b => a.path < b.path)
  let now ← Std.Time.DateTime.now
  let utc := Std.Time.DateTime.ofTimestampWithZone now.toTimestamp .UTC
  let modified := utc.format "uuuu-MM-dd'T'HH:mm:ss'Z'"

  let fallbacks := assets.filterMap fun asset => do
    let body ← assetFallback language asset
    return ("EPUB/" ++ fallbackPath asset, (renderXml body).toByteArray, Verso.Zip.CompressionMethod.deflate)

  let coverEntries := cover.toArray.flatMap fun image =>
    let body := element "div" #[("epub:type", "cover"), ("class", "cover")] #[
      element "img" #[("src", image.path), ("alt", text.titleString)]]
    let page := xhtml language text.titleString body
    #[("EPUB/cover.xhtml", (renderXml page).toByteArray, Verso.Zip.CompressionMethod.deflate),
      ("EPUB/" ++ image.path, image.contents, .store)]

  let opf := package text.titleString language authors modified edition cover chapters assets

  -- The EPUB container requires an uncompressed mimetype entry at the start of the ZIP.
  let entries := #[
    ("mimetype", "application/epub+zip".toByteArray, Verso.Zip.CompressionMethod.store),
    ("META-INF/container.xml", (renderXml container).toByteArray, .deflate),
    ("EPUB/book.opf", (renderXml opf).toByteArray, .deflate),
    ("EPUB/nav.xhtml", (renderXml nav).toByteArray, .deflate),
    ("EPUB/book.css", css.toByteArray, .deflate)
  ] ++ coverEntries ++ contents.map (fun (path, bytes) => (path, bytes, .deflate)) ++
    assets.map (fun asset => ("EPUB/" ++ asset.path, asset.contents, .deflate)) ++ fallbacks

  if let some dir := output.parent then
    IO.FS.createDirAll dir

  Verso.Zip.zipEntriesToFile output entries

end Verso.Genre.Manual.Epub
