/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.BuildLog
public import Verso.Doc
public import VersoSearch
public import VersoSearch.DomainSearch
public import VersoStem.Sections
import Verso.FS
public import Verso.Output.Html.ElasticLunr

set_option doc.verso true

open Std (HashMap)
open Lean (Json)
open Verso.Doc
open Verso.FS
open Verso.Search
open Verso (MonadBuildLog reportError)

namespace Verso.Stem

/--
Returns the files of the full-text search index for a document, with their names.

The index is split into buckets that the search box loads as needed. The files also include the
search library that reads the index.
-/
public def searchIndexFiles [Monad m] [MonadBuildLog m]
    {g : Genre} [IsStemPartMetadata g.PartMetadata] [TraversePart g]
    (state : TraverseState) (ctx : g.TraverseContext) (doc : Part g)
    (hctx : g.TraverseContext = TraverseContext := by rfl) : m (Array (String × String)) := do
  let stemContext : IndexM g TraverseContext := hctx ▸ IndexM.traverseContext
  have : Indexable g := {
    partHeader p := do
      let num := (← stemContext).inPart p |>.headers |>.map (·.metadata.bind (·.assignedNumber))
      let num :=
        if h : num.size > 1 then
          if num[0].isNone then num.extract 1 else num
        else num
      let num := num.mapM id
      let num := num.map sectionNumberString
      pure <| num.map (· ++ " " ++ p.titleString)
    partShortContextName p :=
      return p.metadata.bind (IsStemPartMetadata.toStemPartMetadata · |>.shortContextTitle)
    partId m := do
      let id ← (IsStemPartMetadata.toStemPartMetadata m).id
      let link ← state.resolveId id
      pure link.link,
    partPriority p := do
      let ctxt ← stemContext
      return some (ancestorSearchPriority (ctxt.inPart p).headers)
    block _ := none,
    inline _ := none
  }

  match mkIndexAndDocs doc ctx with
  | .error e => reportError e; return #[]
  | .ok (index, indexDocs) =>
    -- `context` (the breadcrumb text) is no longer an indexed field — it's
    -- display-only and its boost was 0.1, so indexing it nearly duplicated
    -- another inverted index for negligible scoring benefit. `bucketDocsToJson`
    -- still merges it into each emitted bucket's per-doc payload so the search
    -- UI can render breadcrumbs.
    let contextMap := refContextMap indexDocs
    -- Split the index into roughly 150k chunks for faster loading
    let (index, docs) := index.extractDocs
    let mut docBuckets : HashMap UInt8 (HashMap String Doc) := {}
    for (ref, content) in docs do
      let h := bucket ref
      docBuckets := docBuckets.alter h fun v =>
        v.getD {} |>.insert ref content

    -- Content-hashed bucket filenames: a 64-bit hash of the inverted index (which
    -- is derived from the same source docs as the buckets) is appended to each
    -- bucket's filename, and exposed via `window.searchIndexVersion` for the
    -- loader to reconstruct the URL. Since the filename changes whenever the
    -- index changes, bucket files can be served with `Cache-Control: immutable`
    -- — no revalidation RTT per bucket on repeat visits.
    let indexData := index.toJson.compress
    let version := hashHex (hash indexData)

    let mut files := #[]
    for (bucket, docs) in docBuckets do
      let docJson := bucketDocsToJson docs contextMap
      files := files.push (s!"searchIndex_{bucket}.{version}.js",
        s!"window.docContents[{bucket}].resolve({docJson.compress});")

    -- Per-doc priority map, emitted alongside the elasticlunr index inside the eagerly-loaded
    -- searchIndex.js. Kept separate from the lazily-fetched per-bucket content so full-text
    -- scoring can consult it without waiting on bucket loads.
    let priorityJson := priorityMapJson indexDocs

    let indexJs := "const __verso_searchIndexData = " ++ indexData ++ ";\n\n"
    let indexJs := indexJs ++ "const __versoSearchIndex = elasticlunr ? elasticlunr.Index.load(__verso_searchIndexData) : null;\n"
    let indexJs := indexJs ++ "window.docContents = {};\n"
    let indexJs := indexJs ++ "window.searchIndex = elasticlunr ? __versoSearchIndex : null;\n"
    let indexJs := indexJs ++ "window.docPriorities = " ++ priorityJson.compress ++ ";\n"
    let indexJs := indexJs ++ "window.searchIndexVersion = " ++ toString (Json.str version) ++ ";\n"
    return files.push ("searchIndex.js", indexJs)
      |>.push ("elasticlunr.min.js", Verso.Output.Html.elasticlunr.js)

where
  -- Not using a proper hash because this needs to be implemented identically in JS
  bucket (s : String) : UInt8 := Id.run do
    let mut hash := 0
    let mut n := 0
    while h : n < s.utf8ByteSize do
      hash := hash + s.getUTF8Byte ⟨n⟩ h
      n := n + 1
    return hash

/--
Writes the full-text search index for a document to a directory.

The directory receives the files of {name}`searchIndexFiles`.
-/
public def emitSearchIndex [Monad m] [MonadLiftT IO m] [MonadBuildLog m]
    {g : Genre} [IsStemPartMetadata g.PartMetadata] [TraversePart g]
    (dir : System.FilePath) (state : TraverseState) (ctx : g.TraverseContext) (doc : Part g)
    (hctx : g.TraverseContext = TraverseContext := by rfl) : m Unit := do
  for (file, contents) in ← searchIndexFiles state ctx doc hctx do
    (IO.FS.writeFile (dir / file) contents : IO _)

/--
Returns the search box's scripts and stylesheets, with their names.

The files include the search domains' configuration and {lit}`search-config.js`, which every page
loads. The optional {name}`searchPagePath` is the path of the full-page search results, relative
to the site root. When it is given, pressing Enter in the search box opens that page.
-/
public def searchBoxFiles (domains : DomainMappers) (priorities : SearchPriorities := {})
    (searchPagePath : Option String := none) : Array (String × (String ⊕ ByteArray)) :=
  let configJs := match searchPagePath with
    | some path => s!"window.searchPagePath = {toString (Json.str path)};\n"
    | none => ""
  searchBoxCode.map (fun (file, contents) => (file, .inr contents)) ++ #[
    ("domain-mappers.js", .inl ((domains.toJs priorities).pretty (width := 70))),
    ("domain-display.css", .inl domains.quickJumpCss),
    ("search-config.js", .inl configJs)
  ]

/--
Writes the search box's scripts and stylesheets to a directory.

The directory receives the files of {name}`searchBoxFiles`.
-/
public def emitSearchBox
    (dir : System.FilePath) (domains : DomainMappers)
    (priorities : SearchPriorities := {})
    (searchPagePath : Option String := none) : IO Unit := do
  ensureDir dir
  for (file, contents) in searchBoxFiles domains priorities searchPagePath do
    match contents with
    | .inl text => IO.FS.writeFile (dir / file) text
    | .inr bytes => IO.FS.writeBinFile (dir / file) bytes
