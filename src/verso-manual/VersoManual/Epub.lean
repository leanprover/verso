/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VersoManual.Basic
public import Verso.BuildLog
import Std.Time
import Verso.Output.Html
import Verso.Output.Html.Hoist
import Verso.Output.Html.Nesting
import Verso.Output.Html.Xml
import VersoUtil.Zip

/-! EPUB export for manuals. The exporter uses the same content renderers as the website. -/

namespace Verso.Genre.Manual.Epub

open Lean (Html)
open Std (HashMap)
open Verso.Doc (Part)
open Verso.Multi (AllRemotes)
open Verso.Output.Html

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
        else if tag == "div" && hasClass attrs "interaction" then
          html%{<pre {...attrs}>{children}</pre>}
        else
          .element tag attrs children
    | .raw "&shy;" => .empty
    | node => node

  return repairNesting body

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

/-- Turns links from the single-page traversal into links between chapter files. -/
private def chapterLink (anchors : HashMap String String) (path url : String) : String := Id.run do
  let url := if url.startsWith "/#" then (url.drop 1).toString else url
  if url == "/" then return "title.xhtml"

  let some fragment := url.dropPrefix? "#" | return url
  let some target := anchors[System.Uri.unescapeUri fragment.toString]? | return url
  return if path == target then url else target ++ url

private structure Image where
  path : String
  mime : String
  contents : ByteArray

private def mediaType (ext : String) : Option String :=
  match ext with
  | "png" => some "image/png"
  | "gif" => some "image/gif"
  | "jpg" | "jpeg" => some "image/jpeg"
  | "svg" => some "image/svg+xml"
  | "webp" => some "image/webp"
  | _ => none

/-- Finds an image in the same input paths as the web build. -/
private def imageContents (files : List (System.FilePath × String)) (state : TraverseState)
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

  throw <| IO.userError s!"EPUB image not found: {path}"

/-- Assigns one archive path to each referenced local image. -/
private def addImage (files : List (System.FilePath × String)) (state : TraverseState)
    (url : String) : StateT (HashMap String Image) IO String := do
  let path := System.Uri.unescapeUri ((url.dropPrefix? "/").map (·.toString) |>.getD url)
  let parts := (path.splitOn "/").filter (· != ".")
  if parts.any (fun p => p.isEmpty || p == ".." || p.contains '\\' || p.contains '\x00') then
    throw <| IO.userError s!"Invalid EPUB image path: {url}"

  let path := String.intercalate "/" parts
  if let some image := (← get)[path]? then return image.path

  let ext := ((System.FilePath.mk path).extension.getD "").toLower
  let some mime := mediaType ext | throw <| IO.userError s!"Unsupported EPUB image type: {url}"
  let contents ← imageContents files state path
  let name := s!"image-{(← get : HashMap String Image).size + 1}.{ext}"
  modify (·.insert path { path := name, mime, contents })
  return name

private def isExternal (url : String) : Bool :=
  url.startsWith "//" || ((url.splitOn "/").headD "").contains ':'

private def chapterBody (files : List (System.FilePath × String)) (state : TraverseState)
    (anchors : HashMap String String) (chapter : Chapter) : StateT (HashMap String Image) IO Html :=
  chapter.body.rewritePostM fun
    | h@(.element "a" attrs _) => do
      let some url := getAttr attrs "href" | return h
      return h.setAttribute "href" (chapterLink anchors chapter.path url)
    | h@(.element "img" attrs _) => do
      let alt := (getAttr attrs "alt").getD ""
      let some url := getAttr attrs "src" | return .text alt

      -- Use the alternate text for remote images so the chapter works offline.
      if isExternal url then return .text alt

      let path ← addImage files state url
      return h.setAttribute "src" path |>.setAttribute "alt" alt
    | h => pure h

private def navigation (language : String) (chapters : Array Chapter) : Html :=
  let items := chapters.map fun chapter =>
    element "li" (children := #[textElement "a" chapter.title #[("href", chapter.path)]])
  let nav := element "nav" #[("epub:type", "toc")]
    #[textElement "h1" "Contents", element "ol" (children := items)]

  xhtml language "Contents" nav

private def manifestItem (id path mime : String) (attrs : Array (String × String) := #[]) : Html :=
  element "item" (#[ ("id", id), ("href", path), ("media-type", mime) ] ++ attrs)

/-- Builds the OPF package with the book metadata, file list, and reading order. -/
private def package (title language : String) (authors : List String) (modified : String)
    (chapters : Array Chapter) (images : Array Image) : Html :=
  let id := s!"urn:verso:{hash (title, authors)}"
  let metadata := element "metadata" #[("xmlns:dc", "http://purl.org/dc/elements/1.1/")] <|
    #[textElement "dc:identifier" id #[("id", "book-id")],
      textElement "dc:title" title, textElement "dc:language" language,
      textElement "meta" modified #[("property", "dcterms:modified")]] ++
    authors.toArray.map (textElement "dc:creator" ·)

  let xhtmlMime := "application/xhtml+xml"
  let chapterItems := chapters.mapIdx fun i c => manifestItem s!"chapter-{i}" c.path xhtmlMime
  let imageItems := images.mapIdx fun i image => manifestItem s!"image-{i}" image.path image.mime
  let manifest := element "manifest" (children :=
    #[manifestItem "nav" "nav.xhtml" xhtmlMime #[("properties", "nav")],
      manifestItem "css" "book.css" "text/css"] ++ chapterItems ++ imageItems)
  let spine := element "spine" (children := chapters.mapIdx fun i _ =>
    element "itemref" #[("idref", s!"chapter-{i}")])

  element "package" #[("xmlns", "http://www.idpf.org/2007/opf"),
    ("version", "3.0"), ("unique-identifier", "book-id")] #[metadata, manifest, spine]

private def container : Html :=
  let rootfile := element "rootfile"
    #[("full-path", "EPUB/book.opf"), ("media-type", "application/oebps-package+xml")]
  let rootfiles := element "rootfiles" (children := #[rootfile])

  element "container" #[("xmlns", "urn:oasis:names:tc:opendocument:xmlns:container"),
    ("version", "1.0")] #[rootfiles]

private def css : String :=
  "pre { white-space: pre-wrap; overflow-wrap: break-word; }
code { font-family: monospace; }
img { max-width: 100%; height: auto; }
.goal, .case-label, .hypothesis, .conclusion { display: block; }
.hypothesis .colon::after { content: ' '; }
.interaction .command::before { content: '$ '; }
.interaction .input { font-weight: bold; }
"

/-- Writes an EPUB from a manual traversed in single-page mode. -/
public def write (output : System.FilePath) (language : String)
    (files : List (System.FilePath × String)) (text : Part Manual) (state : TraverseState)
    (linkTargets : Verso.Code.LinkTargets TraverseContext) :
    ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO)) Unit := do
  let context : TraverseContext := {}
  let options : Verso.Code.HighlightHtmlM.Options := { interactive := false }
  let definitionIds := state.definitionIds context
  let render := fun context (part : Part Manual) =>
    Manual.toHtml {} context state definitionIds linkTargets options part

  let authors : List String := text.metadata.map (·.authors) |>.getD []
  let (chapters, _) ← (do
    let title ← render context { text with subParts := #[] }
    let names := authors.toArray.map fun author => html%{<p class="author">{Html.text author}</p>}
    let mut chapters := #[{ title := text.titleString, path := "title.xhtml", body := prepare (title ++ .seq names) }]

    for i in [0:text.subParts.size] do
      let chapter := text.subParts[i]!
      let body ← render (context.inPart chapter) chapter
      chapters := chapters.push { title := chapter.titleString, path := s!"chapter-{i + 1}.xhtml", body := prepare body }

    pure chapters : StateT (Verso.Code.Hover.State Html) _ (Array Chapter)).run .empty

  let anchors := anchorPages chapters
  let (contents, images) ← (chapters.mapM fun chapter => do
    let body ← chapterBody files state anchors chapter
    let path := "EPUB/" ++ chapter.path
    return (path, (renderXml (xhtml language chapter.title body)).toByteArray)).run {}

  let images := (images.toArray.map (·.2)).qsort (fun a b => a.path < b.path)
  let now ← Std.Time.DateTime.now
  let utc := Std.Time.DateTime.ofTimestampWithZone now.toTimestamp .UTC
  let modified := utc.format "uuuu-MM-dd'T'HH:mm:ss'Z'"

  -- The EPUB container requires an uncompressed mimetype entry at the start of the ZIP.
  let entries := #[
    ("mimetype", "application/epub+zip".toByteArray, Verso.Zip.CompressionMethod.store),
    ("META-INF/container.xml", (renderXml container).toByteArray, .deflate),
    ("EPUB/book.opf", (renderXml (package text.titleString language authors modified chapters images)).toByteArray, .deflate),
    ("EPUB/nav.xhtml", (renderXml (navigation language chapters)).toByteArray, .deflate),
    ("EPUB/book.css", css.toByteArray, .deflate)
  ] ++ contents.map (fun (path, bytes) => (path, bytes, .deflate)) ++
    images.map (fun image => ("EPUB/" ++ image.path, image.contents, .deflate))

  if let some dir := output.parent then
    IO.FS.createDirAll dir

  Verso.Zip.zipEntriesToFile output entries

end Verso.Genre.Manual.Epub
