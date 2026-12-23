/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso.Doc
public import Verso.Doc.Concrete
public import Verso.Doc.TeX
public import Verso.Doc.Html
public import Verso.Output.TeX
public import Verso.Output.Html
public import Verso.Output.Html.CssVars
public import Verso.Output.Html.KaTeX
public import Verso.Output.Html.ElasticLunr
import Verso.Output.Html.Page
public import Verso.Doc.Lsp
public import Verso.Doc.Elab
public import Verso.FS
public import Verso.SmartSuggestions

public import VersoSearch
public import VersoSearch.DomainSearch

public import MultiVerso

public import VersoManual.Basic
public import VersoManual.TeX
public import VersoManual.TeX.Config
public import VersoManual.Html
public import Verso.Output.Html.Hoist
public import VersoStem.Html.Config
public import VersoStem.Html.Features
public import VersoStem.Search
public import VersoManual.Html.Style
public import VersoManual.Draft
public import VersoManual.Imports
public import VersoManual.Index
public import VersoManual.License
public import VersoManual.Glossary
public import VersoManual.Docstring
public import VersoManual.WebAssets
public import VersoManual.WordCount
public import VersoManual.Linters
public import VersoManual.LocalContents
public import VersoStem.InlineLean
public import VersoStem.ExternalLean
public import VersoManual.Literate
public import VersoManual.Marginalia
public import VersoManual.Bibliography
public import VersoManual.Row
public import VersoManual.Diagrams
public import VersoManual.Table

public section

open Lean (Name NameMap Json ToJson FromJson quote)

open Std (HashMap)

open Verso.FS

open Verso.Doc Elab
open Verso.Multi
open Verso.Genre.Manual.TeX
open Verso.Genre.Manual.Html
open Verso.Genre.Manual.WordCount

open Verso.Code (LinkTargets)
open Verso.Code.Hover (Dedup State)
open Verso.ArgParse
open Verso (Logger Severity withLogger BuildLogT)
open Verso.Stem
open Verso.Stem.Citation (placeBibliography)

namespace Verso.Genre

namespace Manual

defmethod Part.htmlSplit (part : Part Manual) : HtmlSplitMode :=
  part.metadata.map (·.htmlSplit) |>.getD .default

defmethod Part.htmlToc (part : Part Manual) : Bool :=
  part.metadata.map (·.htmlToc) |>.getD true

inductive EmitHtml where
  | no
  | immediately
  | delay (path : System.FilePath)
  | resumeFrom (path : System.FilePath)
deriving ToJson, FromJson

structure OutputConfig where
  destination : System.FilePath := "_out"
  emitTeX : Bool := false
  emitHtmlSingle : EmitHtml := .no
  emitHtmlMulti : EmitHtml := .immediately
  wordCount : Option System.FilePath := none
  draft : Bool := false
  /-- Be verbose while generating output -/
  verbose : Bool := false
deriving ToJson, FromJson

open Verso.Search in
structure Config extends HtmlConfig, TeXConfig, OutputConfig where
  htmlDepth := 2

  /--
  How deep should the local table of contents on each non-leaf HTML page?
  `none` means "unlimited".
  -/
  sectionTocDepth : Option Nat := some 1

  /--
  How deep should the local table of contents on the root HTML page?
  `none` means "unlimited".
  -/
  rootTocDepth : Option Nat := some 1

  extraFiles : List (System.FilePath × String) := []

  maxTraversals : Nat := 20

  /--
  Location of the remote config file.
  -/
  remoteConfigFile : Option System.FilePath := none

  /--
  Global priorities that control the relative ranking of the semantic (quick-jump) and full-text
  search result streams, each on a scale from {lit}`0` to {lit}`99`. Defaults are {lit}`50` on
  both sides.
  -/
  searchPriorities : SearchPriorities := {}

  /--
  The heading of the bibliography, which lists the works that the manual cites. A manual without
  citations has no bibliography.
  -/
  bibliographyTitle : String := "References"
deriving ToJson, FromJson

structure RenderConfig extends Config where
  /--
  How to insert links in rendered code
  -/
  linkTargets : TraverseState → Multi.AllRemotes → LinkTargets TraverseContext := (·.localTargets ++ ·.remoteTargets)

namespace Config

/--
Adds a bundled version of KaTeX to the document.
-/
@[deprecated "Set the `features` field instead (though KaTeX is enabled by default, so this is probably not needed)" (since := "2025-11-12")]
def addKaTeX (config : Config) : Config := { config with features := config.features.insert .math }

/--
Adds search dependencies to the configuration.
-/
@[deprecated "Set the `features` field instead (though search is enabled by default, so this is probably not needed)" (since := "2025-11-12")]
def addSearch (config : Config) : Config := { config with features := config.features.insert .search }

end Config

namespace RenderConfig

/--
Adds a bundled version of KaTeX to the document.
-/
@[deprecated "Set the `features` field instead (though KaTeX is enabled by default, so this is probably not needed)" (since := "2025-11-12")]
def addKaTeX (config : Config) : Config := { config with features := config.features.insert .math }

/--
Adds search dependencies to the configuration.
-/
@[deprecated "Set the `features` field instead (though search is enabled by default, so this is probably not needed)" (since := "2025-11-12")]
def addSearch (config : Config) : Config := { config with features := config.features.insert .search }

end RenderConfig

def traverseMulti (depth : Nat) (path : Path) (part : Part Manual) : TraverseM (Part Manual) :=
  match depth with
  | 0 => Genre.traverse Manual part
  | d + 1 =>
    if part.htmlSplit == .never then
      Genre.traverse Manual part
    else
      withReader ({ · with path := path : TraverseContext }) do
        let meta' ← Verso.Doc.Traverse.part (g := Manual) part
        let mut p := meta'.map ({ part with metadata := · }) |>.getD part
        if let some md := p.metadata then
          if let some p' ← Traverse.genrePart md p then
            p := p'
        let .mk title titleString «meta» content subParts := p
        -- The title belongs to the part, so it is traversed in the part's context.
        let title' ← withReader (·.inPart p) <| title.mapM Manual.traverseInline
        let content' ← withReader (·.inPart p) <| content.mapM Manual.traverseBlock
        let subParts' ←
          withReader (·.inPart p) <| subParts.mapM fun p => do
            let path' :=
              path.push (p.metadata.bind (·.file) |>.getD (p.titleString.sluggify.toString))
            withReader ({ · with path := path' : TraverseContext }) (traverseMulti d path' p)
        pure <| .mk title' titleString «meta» content' subParts'

/--
The monad in which manuals are converted to an output format.
-/
abbrev EmitM : Type → Type := ReaderT ExtensionImpls (BuildLogT IO)

def traverse (text : Part Manual) (config : Config) : EmitM (Part Manual × TraverseState) := do
  let topCtxt : TraverseContext := { draft := config.draft, permalinkHref := findPageLink }
  let mut state : TraverseState := .ofConfig config.toHtmlConfig
  let mut text := footnotesToMarginNotes text
  if !config.draft then
    text := removeDraftParts text
  -- In multi-page HTML, the bibliography's directory gets a name used by no other top-level part.
  text :=
    placeBibliography text config.bibliographyTitle (beforeTrailingUnnumbered := true)
      (draft := config.draft)
      (withOutputName := fun name md => { md with file := some name })
      (outputName := fun p =>
        some (p.metadata.bind (·.file) |>.getD p.titleString.sluggify.toString))
  if config.verbose then
    IO.println "Initializing extensions"
  let extensionImpls ← readThe ExtensionImpls
  state := state |>.addSectionSearch "Sections or chapters of the manual"
  for ⟨_, descr⟩ in extensionImpls.blockDescrs do
    state := descr.init state
  for ⟨_, descr⟩ in extensionImpls.inlineDescrs do
    state := descr.init state
  for i in [0:config.maxTraversals] do
    if config.verbose then
      IO.println s!"Traversal pass {i}"
    let startTime ← IO.monoMsNow
    let (text', state') ←
      traverseMulti config.htmlDepth #[] text |>.run extensionImpls topCtxt state
    let endTime ← IO.monoMsNow
    if config.verbose then
      IO.println s!"  ... pass {i} completed in {endTime - startTime} ms"
    let done := text' == text && state' == state
    state := state'
    text := text'
    if done then break
  for message in state.toHtmlAssets.conflicts do
    reportError message
  return (text, state)

structure DividedDoc where
  /-- Start text and leading unnumbered parts -/
  frontMatter : Array (Doc.Block Manual) × Array (Part Manual)
  /-- Numbered and unnumbered parts not at end -/
  mainMatter : Array (Part Manual)
  /-- Trailing unnumbered parts -/
  backMatter : Array (Part Manual)

def DividedDoc.ofPart (part : Part Manual) : DividedDoc :=
  let leading := part.content
  let prefaces := part.subParts.takeWhile isUnnumbered
  let frontMatter := (leading, prefaces)
  let rest := part.subParts.drop prefaces.size
  let backMatter := rest |>.reverse |>.takeWhile isUnnumbered |>.reverse
  let mainMatter := rest.extract 0 (rest.size - backMatter.size)
  { frontMatter, mainMatter, backMatter }
where
  isUnnumbered (p : Part Manual) : Bool := p.metadata.map (·.number) |>.isEqSome false

open IO.FS in
def emitTeX (config : Config) (text : Part Manual) : EmitM Unit := do
  let (text, state) ← traverse text config
  let opts : TeX.Options Manual := {
    headerLevels := #["chapter", "section", "subsection", "subsubsection", "paragraph"],
    headerLevel := some ⟨0, by grind⟩
  }
  let authors := text.metadata.map (·.authors) |>.getD []
  let date := text.metadata.bind (·.date) |>.getD ""
  let { frontMatter := (frontText, frontParts), mainMatter, backMatter } := DividedDoc.ofPart text
  let (frontMatter, extra) ← frontText.mapM (·.toTeX (m := EmitM) (opts, {}, state, {})) {}
  -- Passing `none` as the label is fine here because traversal has assigned labels already so
  -- there's no need for a fallback.
  let (frontParts, extra) ← frontParts.mapM (·.toTeX (m := EmitM) none (opts, {}, state, {})) extra
  let frontMatter := frontMatter ++ frontParts
  -- TeX numbers every chapter of the main matter, so an unnumbered one uses starred headings and
  -- adds its own entry to the table of contents.
  let unnumberedOpts : TeX.Options Manual := {
    headerLevels := opts.headerLevels.map (· ++ "*"),
    headerLevel := some ⟨0, by simp [opts]⟩
  }
  let (chapters, extra) ← mainMatter.mapM (fun part =>
      if DividedDoc.ofPart.isUnnumbered part then do
        let chapter ← part.toTeX (m := EmitM) none (unnumberedOpts, {}, state, {})
        let entry : Output.TeX :=
          .raw "\\cleardoublepage\\phantomsection\\addcontentsline{toc}{chapter}{" ++
            .text part.titleString ++ .raw "}\n"
        pure (entry ++ chapter)
      else part.toTeX (m := EmitM) none (opts, {}, state, {})) extra
  -- `\appendix` switches TeX to lettered chapters for the rest of the main matter.
  let chapters :=
    match mainMatter.findIdx? (·.metadata.any (·.appendix)) with
    | some i => chapters.extract 0 i ++ #[Output.TeX.raw "\\appendix"] ++ chapters.extract i
    | none => chapters
  let (appendices, extra) ← backMatter.mapM (·.toTeX (m := EmitM) none (opts, {}, state, {})) extra
  let (title, extra) ← text.titleToTeX (m := EmitM) (opts, {}, state, {}) extra
  let dir := config.destination.join "tex"
  ensureDir dir
  let packages := state.texPackages
  let preambleItems := state.texPreambleItems
  copyImageFiles state dir
  withFile (dir.join "main.tex") .write fun h => do
    if config.verbose then
      IO.println s!"Saving {dir.join "main.tex"}"
    h.putStrLn <|
      preamble title.asString authors date packages.toList preambleItems.toList config.twoside
    -- \frontmatter is inserted by our hardcoded preamble before the ToC, so it doesn't get inserted
    -- here. If there's any text at the start of the front matter, then we need to clear it to a new
    -- recto page after the ToC
    unless frontText.all (·.isEmpty) do
      h.putStrLn "\\cleardoublepage"
    for b in frontMatter do
      h.putStrLn b.asString
    h.putStrLn "\n\\mainmatter"
    for c in chapters do
      h.putStrLn c.asString
    unless appendices.all (·.isWhitespace) do
      h.putStrLn "\n\\backmatter"
      for a in appendices do
        h.putStrLn a.asString
    h.putStrLn postamble
  for (src, dest) in config.extraFiles do
    copyRecursively src (dir.join dest)
  for (src, dest) in config.extraFilesTeX do
    copyRecursively src (dir.join dest)
  for (f, content) in extra.extraFiles do
    IO.FS.writeFile (dir / f) content

open Verso.Output
open Lean (Html)

instance [Monad m] : Inhabited (StateT (State Html) m Html.Toc) := ⟨pure default⟩

/--
Generate a ToC structure for a document.

Here, `depth` is the current depth at which pages no longer receive their own HTML files, not the
depth of the table of contents in the document (which is controlled by a parameter to `Toc.html`).
-/
partial def toc [Monad m] [Html.ToHtml Manual m (Doc.Inline Manual)] [MonadLiftT IO m]
    (depth : Nat) (opts : Html.Options)
    (ctxt : TraverseContext)
    (state : TraverseState)
    (definitionIds : Lean.NameMap String)
    (linkTargets : LinkTargets TraverseContext) :
    Part Manual → StateT (State Html) m Html.Toc
  | .mk title sTitle «meta» _ sub => do
    let titleHtml ← Html.seq <$> title.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets {} ·)

    let some {id := some id, ..} := «meta»
      | (throw <| .userError s!"No ID for {sTitle} - {repr «meta»}" : IO _)
    let some {htmlId := v, ..} := state.externalTags[id]?
      | (throw <| .userError s!"No external ID for {sTitle}" : IO _)

    let ctxt' :=
      -- When depth is 0 or we reach an unsplittable part, no more HTML files will be generated
      if depth > 0 then
        {ctxt with path := ctxt.path.push (meta.bind (·.file) |>.getD (sTitle.sluggify.toString))}
      else ctxt

    let splitPolicy := meta.map (·.htmlSplit) |>.getD .default
    let depth' := match splitPolicy with
      | .default => depth - 1
      | .never => 0

    let children ← sub.mapM (fun p => toc depth' opts (ctxt'.inPart p) state definitionIds linkTargets p)
    pure {
      title := titleHtml,
      shortTitle := meta.bind (·.shortTitle) |>.map Html.text,
      path := ctxt'.path,
      id := v.toString,
      sectionNum := ctxt.sectionNumber.mapM _root_.id,
      children := children.toList
    }

def page (toc : List Html.Toc)
    (path : Path) (textTitle : String) (htmlBookTitle contents : Html)
    (state : TraverseState) (config : Config)
    (localItems : Array Html)
    (showNavButtons : Bool := true) (extraJs : List JS := [])
    (extraHead : Html := .empty) : Html :=
  let toc := {
    title := htmlBookTitle, path := #[], id := "" , sectionNum := some #[], children := toc
  }
  let assets := state.headAssets (dataDir := "/-verso-data")
  Html.page toc path textTitle htmlBookTitle contents
    -- The extraCss, extraJs, extraCssFiles, and extraJsFiles in the config are absent here
    -- because they are included in the traverse state when it is initialized
    state.extraCss (state.extraJs.insertMany extraJs)
    (showNavButtons := showNavButtons)
    (logo := config.logo)
    (logoLink := config.logoLink)
    (repoLink := config.sourceLink)
    (issueLink := config.issueLink)
    (localItems := localItems)
    (extraStylesheets := assets.stylesheets.toList)
    (extraJsFiles := assets.scripts)
    (extraHead := config.extraHead |>.push extraHead)
    (extraContents := config.extraContents)

open Verso.Output.Html in
def renderPage (config : Config) (html : Html) : IO String := do
  -- The policy pass comes last so that it sees every script that ends up on the page.
  let html ← IO.ofExcept <| finalizePage (some config.contentSecurityPolicy) html
    (relativizeLinks := some Path.root)
  pure html.render


open Output.Html in
def xref (toc : List Html.Toc) (findJs : String) (state : TraverseState) (config : Config) : Html :=
  page toc #["find"] "Cross-Reference Redirection" "Cross-Reference Redirection" html%{
    <section>
      <h1 id="title"></h1>
      <div id="message"></div>
    </section>
  }
  state
  config
  (localItems := #[])
  (extraJs := [findJs])

def emitXrefsJson (dir : System.FilePath) (state : TraverseState) : IO Unit := do
  let out := xrefJson state.domains state.externalTags
  ensureDir dir
  let xrefJson := toString out
  IO.FS.writeFile (dir / "xref.json") xrefJson

/--
Adds the cross-reference data {lit}`xref.json` and the cross-reference redirection page
{lit}`find/index.html` to {name}`site`.
-/
def addFindFiles (site : FilePlan m) (toc : List Html.Toc) (state : TraverseState)
    (config : Config) : IO (FilePlan m) := do
  let xrefs := toString (xrefJson state.domains state.externalTags)
  let page := Html.doctype ++ (← renderPage config (xref toc find.js state config))
  return site
    |>.add "xref.json" "the cross-reference data" (.text xrefs)
    |>.add ("find" / "index.html") "the cross-reference redirection page" (.text page)

@[deprecated addFindFiles +typeChanged (since := "2026-12-22")]
def emitFindHtml (toc : List Html.Toc) (dir : System.FilePath) (state : TraverseState) (config : Config) : IO Unit := do
  (← addFindFiles ({} : FilePlan IO) toc state config).write dir

open Output.Html in
/--
Renders the shell HTML for the full-page search results view at `search/index.html`.
The page reuses the same `<head>` as every other page (so `searchIndex.js`, the combobox,
and the domain-mappers are loaded) and defers all result rendering to `search-page.js`.
-/
def searchResultsPage (toc : List Html.Toc) (bookTitle : Html) (state : TraverseState) (config : Config) : Html :=
  -- `bookTitle` (fourth arg) becomes the `.header-title` content; the `<h1>"Search"</h1>`
  -- below is the page heading inside the main content. `"Search"` is only the `<title>`.
  --
  page toc #["search"] "Search" bookTitle html%{
    <section class="search-page">
      <h1>Search</h1>
      <div data-search-host class="search-page-host"></div>
      <noscript><p>This search feature requires JavaScript.</p></noscript>
      <div id="search-page-results"></div>
      <script type="module" src="-verso-search/search-page.js"></script>
    </section>
  }
  state config
  (localItems := #[])
  /-
  Start the xref.json download in parallel with script loading. The search page JS can't fetch it
  until it runs, so without the preload the data fetch sits at the tail of the critical path.
  -/
  (extraHead := html%{<link rel="preload" href="xref.json" as="fetch" crossorigin="anonymous"/>})

/-- Adds the full-page search results view {lit}`search/index.html` to {name}`site`. -/
def addSearchResultsPage (site : FilePlan m) (toc : List Html.Toc) (bookTitle : Html)
    (state : TraverseState) (config : Config) : IO (FilePlan m) := do
  let page := Html.doctype ++ (← renderPage config (searchResultsPage toc bookTitle state config))
  return site.add ("search" / "index.html") "the search results page" (.text page)

@[deprecated addSearchResultsPage +typeChanged (since := "2026-12-22")]
def emitSearchResultsHtml
    (toc : List Html.Toc) (dir : System.FilePath) (bookTitle : Html)
    (state : TraverseState) (config : Config) : IO Unit := do
  (← addSearchResultsPage ({} : FilePlan IO) toc bookTitle state config).write dir

/--
Adds the files that the pages of a manual's HTML output share to {name}`site`.

The files are the stylesheets and scripts of the layout, the configuration's extra files, the
assets in {lit}`-verso-data`, and the images in {lit}`images`.
-/
def addSupportFiles [Monad m] [MonadLiftT IO m] [MonadBuildLog m]
    (site : FilePlan n) (config : RenderConfig) (state : TraverseState) : m (FilePlan n) := do
  let builtIn := "Verso's built-in files"
  let mut site := site
    |>.add "verso-vars.css" builtIn (.text (Html.«verso-vars.css» ++ "\n"))
    |>.add "book.css" builtIn (.text (Html.Css.pageStyle ++ "\n"))
    |>.add "toc-resize.js" builtIn (.text tocResize.js)
  for (src, dest) in config.extraFiles ++ config.extraFilesHtml do
    site ← site.addCopies (("." : System.FilePath) / dest) s!"the extra file `{src}`" src
  for (name, contents) in state.toHtmlAssets.files do
    site := site.add ("-verso-data" / name) s!"the asset `{name}`" (contents.elim .text .bytes)
  for feature in state.toHtmlAssets.features do
    if let some name := feature.dataDirName? state.toHtmlAssets.math then
      site ← site.addCopies ("-verso-data" / name) s!"Verso's `{name}` files"
        (← (dataSubdir name : IO _))
  for (path, name) in state.imageFiles do
    site := site.add ("images" / name) s!"the image `{path}`" (.copy path)
  return site

@[deprecated addSupportFiles +typeChanged (since := "2026-12-22")]
def emitTocResizeJs (dir : System.FilePath) : IO Unit := do
  let plan : FilePlan IO := {}
  plan.add "toc-resize.js" "Verso's built-in files" (.text tocResize.js) |>.write dir

/-- Returns the files of {lit}`-verso-search`, namely the search box and the search index. -/
def searchFiles [Monad m] [MonadBuildLog m]
    (config : RenderConfig) (state : TraverseState) (text : Part Manual) : m (FilePlan n) := do
  let mut plan : FilePlan n := {}
  for (name, contents) in
      searchBoxFiles state.quickJump config.searchPriorities (searchPagePath := some "search/") do
    plan := plan.add ("-verso-search" / name) "the search box" (contents.elim .text .bytes)
  let ctxt : TraverseContext := { draft := config.draft }
  for (name, contents) in ← searchIndexFiles state ctxt text do
    plan := plan.add ("-verso-search" / name) "the search index" (.text contents)
  return plan

/--
The monad in which the pages of a manual's HTML output are rendered. Its state is the hover data
of the pages.
-/
abbrev HtmlEmitM := StateT (State Html) (ReaderT AllRemotes EmitM)

/--
Adds the hover data {lit}`-verso-docs.json` and the search files to {name}`site`, then writes it to
{name}`dir`. If any filenames conflict, including those of extensions' files, then it's an error and
output is not written.

The hover data is computed when it is written, after the pages.
-/
def finishSite (config : RenderConfig) (state : TraverseState) (text : Part Manual)
    (dir : System.FilePath) (site : FilePlan HtmlEmitM) : HtmlEmitM Unit := do
  let docs : HtmlEmitM String := return toString (← get).dedup.docJson
  let mut site := site.add "-verso-docs.json" "the hover data" (.generate docs)
  if .search ∈ config.features then
    site := site.append (← searchFiles config state text)
  let clashes := site.clashes
  -- Traversal already reported the conflicts between extensions' files.
  unless clashes.isEmpty && state.toHtmlAssets.conflicts.isEmpty do
    for message in clashes do
      reportError message
    throw <| IO.userError s!"The HTML output in `{dir}` has clashing files"
  site.write dir

def wordCount
    (wcPath : System.FilePath) (config : Config)
    (text : Part Manual) : EmitM Unit := do
  let (text, _) ← traverse text config
  IO.FS.writeFile wcPath (wordCountReport skip "" 2 text |>.snd)
where
  -- Skip included docstrings for word count purposes
  skip n := [`Verso.Genre.Manual.Block.docstring].contains n

/--
Resolves cross-references in a manner suitable for single-page HTML output.
-/
def traverseHtmlSingle (config : RenderConfig)
    (text : Part Manual) : EmitM (Part Manual × TraverseState) := do
  traverse text { config with htmlDepth := 0 }

/--
Emits single-page HTML for the document.

The provided `text` and `state` parameters should be the result of running `traverseHtmlSingle`.
-/
def emitHtmlSingle
    (config : RenderConfig)
    (text : Part Manual) (state : TraverseState) : EmitM Unit := do
  let dir := config.destination.join "html-single"
  let remoteContent ← updateRemotes false config.remoteConfigFile (if config.verbose then IO.println else fun _ => pure ())
  discard <| emitContent dir |>.run .empty |>.run remoteContent
where
  emitContent (dir : System.FilePath) : HtmlEmitM Unit := do
    let authors := text.metadata.map (·.authors) |>.getD []
    let authorshipNote := text.metadata.bind (·.authorshipNote)
    let _date := text.metadata.bind (·.date) |>.getD "" -- TODO
    let opts : Html.Options := { }
    let ctxt : TraverseContext := { permalinkHref := findPageLink }
    let definitionIds := state.definitionIds ctxt
    let linkTargets := config.linkTargets state (← readThe AllRemotes)
    let titleHtml ← Html.seq <$> text.title.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets {})
    let heading :=
      partHeading state ctxt (text.metadata.bind (·.id)) 1 titleHtml (showNumber := false) (showPermalink := false)
    let introHtml ← Html.seq <$> text.content.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets {})
    let bookToc ← text.subParts.mapM (fun p => toc 0 opts (ctxt.inPart p) state definitionIds linkTargets p)
    let bookTocHtml := open Verso.Output.Html in
      if bookToc.size > 0 then html%{
        <section>
        <h2>Table of Contents</h2>
        <ol class="section-toc">{bookToc.map (·.html config.rootTocDepth)}</ol>
        </section>
      } else .empty
    let contents ←
      Html.seq <$>
      text.subParts.mapM fun p =>
        Manual.toHtml { opts with headerLevel := 2 } (ctxt.inPart p) state definitionIds linkTargets {} p
    let pageContent := open Verso.Output.Html in
      html%{<section>
          {Html.titlePage heading authors authorshipNote introHtml}
          {bookTocHtml}
          {contents}
        </section>}
    let toc := (← text.subParts.mapM (toc 0 opts ctxt state definitionIds linkTargets)).toList
    let thisPageToc : Array Html ← do
      let (errs, items) ← localContents opts ctxt state text
      for e in errs do reportError e
      pure <| items.map (·.toHtml)
    let titleToShow : Html :=
      open Verso.Output.Html in
      if let some alt := text.metadata.bind (·.shortTitle) then
        alt
      else titleHtml
    let mut site ← addFindFiles {} toc state config.toConfig
    if .search ∈ config.features then
      site ← addSearchResultsPage site toc titleToShow state config.toConfig
    site ← addSupportFiles site config state
    let rendered ← renderPage config.toConfig <|
      page toc ctxt.path text.titleString titleToShow pageContent state config.toConfig thisPageToc (showNavButtons := false)
    let page := FileContents.generate do
      if config.verbose then
        IO.println s!"Saving {dir.join "index.html"}"
      return Html.doctype ++ "\n" ++ rendered ++ "\n"
    site := site.add "index.html" s!"the page for “{text.titleString}”" page
    finishSite config state text dir site


/--
Resolves cross-references in a manner suitable for multi-page HTML output.
-/
def traverseHtmlMulti (config : RenderConfig)
    (text : Part Manual) : EmitM (Part Manual × TraverseState) := do
  traverse text config.toConfig

open Verso.Output.Html in
/--
Emits multi-page HTML for the document.

The provided `text` and `state` parameters should be the result of running `traverseHtmlSingle`.
-/
def emitHtmlMulti (config : RenderConfig)
    (text : Part Manual) (state : TraverseState) : EmitM Unit := do
  let remoteContent ← updateRemotes false config.remoteConfigFile (if config.verbose then IO.println else fun _ => pure ())
  let root := config.destination.join "html-multi"
  discard <| emitContent root |>.run .empty |>.run remoteContent
where
  /--
  Emits the data used by all pages in the site, such as JS and CSS, along with the root page and
  thus its children.
  -/
  emitContent (root : System.FilePath) : HtmlEmitM Unit := do
    let authors := text.metadata.map (·.authors) |>.getD []
    let authorshipNote := text.metadata >>= (·.authorshipNote)
    let _date := text.metadata.bind (·.date) |>.getD "" -- TODO
    let opts : Html.Options := { }
    let ctxt : TraverseContext := { permalinkHref := findPageLink }
    let definitionIds := state.definitionIds ctxt
    let linkTargets := config.linkTargets state (← readThe AllRemotes)
    let toc ← text.subParts.toList.mapM fun p =>
      toc config.htmlDepth opts (ctxt.inPart p) state definitionIds linkTargets p
    let titleHtml ← Html.seq <$> text.title.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets {} ·)
    let titleToShow : Html :=
      open Verso.Output.Html in
      if let some alt := text.metadata.bind (·.shortTitle) then
        alt
      else titleHtml
    let site ← addSupportFiles {} config state
    let pages := partFiles titleToShow authors authorshipNote toc opts ctxt state definitionIds
      linkTargets {} true config.htmlDepth root #[] text
    let site := site.append pages
    let site ← addFindFiles site toc state config.toConfig
    let site ←
      if .search ∈ config.features then
        addSearchResultsPage site toc titleToShow state config.toConfig
      else pure site
    finishSite config state text root site

  /--
  Returns the files for the page of a part: its {lit}`index.html` in the directory with the path
  {name}`path`, and its children's pages if the splitting threshold is not yet reached. Each page is
  rendered when it is written.
  -/
  partFiles (bookTitle : Html) (authors : List String) (authorshipNote : Option String)
      (bookContents) (opts ctxt state definitionIds linkTargets)
      (codeOptions : Code.HighlightHtmlM.Options) (root : Bool) (depth : Nat)
      (dir : System.FilePath) (path : Array String) (part : Part Manual) :
      FilePlan HtmlEmitM :=
    let thisFile := part.metadata.bind (·.file) |>.getD (part.titleString.sluggify.toString)
    let dir := if root then dir else dir.join thisFile
    let page := FileContents.generate do
      let titleHtml ← Html.seq <$>
        part.title.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets codeOptions)
      let heading := partHeading state ctxt (part.metadata.bind (·.id)) 1 titleHtml
      let introHtml ← Html.seq <$>
        part.content.mapM (Manual.toHtml opts ctxt state definitionIds linkTargets codeOptions)
      let contents ←
        if depth == 0 || part.htmlSplit == .never then
          Html.seq <$> part.subParts.mapM fun p =>
            Manual.toHtml { opts with headerLevel := 2 } (ctxt.inPart p) state definitionIds
              linkTargets codeOptions p
        else pure .empty

      let includeSubparts := if (depth == 0 || part.htmlSplit == .never) then .all else .depth 0
      let thisPageToc : Array LocalContentItem ← do
        let (errs, items) ←
          localContents opts ctxt state (includeTitle := false) (includeSubparts := includeSubparts)
            part
        for e in errs do reportError e
        pure items

      -- If there's no elements, then get rid of the contents entirely. This causes the ToC
      -- generation code in the HTML to fall back to the ordinary collapsible ones. These look
      -- inconsistent if there's no non-section elements.
      let thisPageToc :=
        if thisPageToc.filter (·.header?.isNone) |>.isEmpty then #[] else thisPageToc

      let thisPageToc : Array Html := thisPageToc.map (·.toHtml)

      let subToc ← part.subParts.mapM fun p =>
        toc depth opts (ctxt.inPart p) state definitionIds linkTargets p
      let pageContent :=
        if root then
          let subTocHtml := if subToc.size > 0 then html%{
              <section>
              <h2>Contents</h2>
              <ol class="section-toc">{subToc.map (·.html config.rootTocDepth)}</ol>
              </section>
            }
          else .empty
          let titlePage := Html.titlePage heading authors authorshipNote introHtml ++ contents
          html%{<section>{titlePage}{subTocHtml}</section>}
        else
          let subTocHtml :=
            if (depth > 0 && part.htmlSplit != .never) && subToc.size > 0 && part.htmlToc then
              html%{<ol class="section-toc">{subToc.map (·.html config.sectionTocDepth)}</ol>}
            else .empty
          html%{<section>{heading.toHtml}{introHtml}{contents}{subTocHtml}</section>}

      let rendered ← renderPage config.toConfig <|
        page bookContents ctxt.path part.titleString bookTitle pageContent state config.toConfig
          thisPageToc
      if config.verbose then
        IO.println s!"Saving {dir.join "index.html"}"
      return Html.doctype ++ "\n" ++ rendered ++ "\n"
    let file := path.foldl (· / ·) ("." : System.FilePath) / "index.html"
    let plan := ({} : FilePlan HtmlEmitM).add file s!"the page for “{part.titleString}”" page
    if depth > 0 ∧ part.htmlSplit != .never then
      part.subParts.foldl (init := plan) fun plan p =>
        let nextFile := p.metadata.bind (·.file) |>.getD (p.titleString.sluggify.toString)
        let ctxt := { ctxt with path := ctxt.path.push nextFile }.inPart p
        plan.append <| partFiles bookTitle authors authorshipNote bookContents opts ctxt state
          definitionIds linkTargets {} false (depth - 1) dir (path.push nextFile) p
    else plan
  termination_by depth

structure SavedState where
  text : Part Manual
  traverseState : TraverseState
deriving ToJson, FromJson

def SavedState.save (file : System.FilePath) (state : SavedState) : IO Unit := do
  IO.FS.writeFile file (ToJson.toJson state).compress

def SavedState.load (file : System.FilePath) : IO SavedState := do
  let json ← IO.FS.readFile file
  match Json.parse json with
  | .error e => throw <| .userError s!"Error parsing {file}: {e}"
  | .ok json =>
    match FromJson.fromJson? json with
    | .error e => throw <| .userError s!"Error deserializing content from {file}: {e}"
    | .ok st => return st


inductive Mode where | single | multi

/--
Extra steps to be performed after building the manual.

`ExtraStep` is short for `Mode → Config → TraverseState → Part Manual → BuildLogT IO Unit`.

The parameters are:
 * A mode, which is whether the HTML was generated in one or multiple files
 * The configuration, as determined from the initial value passed to `manualMain` and modified via the command line
 * The final state of the traversal pass
 * The final text, post-traversal
-/
abbrev ExtraStep := Mode → Config → TraverseState → Part Manual → BuildLogT IO Unit


open Verso.CLI

def manualMain (text : Part Manual)
    (extensionImpls : ExtensionImpls := by exact extension_impls% (genre := Verso.Genre.Manual))
    (options : List String)
    (config : RenderConfig := {})
    (extraSteps : List ExtraStep := []) : IO UInt32 :=
  ReaderT.run go extensionImpls

where

  opts (cfg : RenderConfig) : List String → IO RenderConfig
    | ("--output"::dir::more) => opts { cfg with destination := dir } more
    | ("--depth"::n::more) => opts { cfg with htmlDepth := n.toNat! } more

    | ("--with-tex"::more) => opts { cfg with emitTeX := true } more
    | ("--without-tex"::more) => opts { cfg with emitTeX := false } more

    | ("--with-html-single"::more) => opts { cfg with emitHtmlSingle := .immediately } more
    | ("--delay-html-single"::more) =>
      match requireFilename "--delay-html-single" more with
      | .ok f more' _ => opts { cfg with emitHtmlSingle := .delay f } more'
      | .error e => throw (↑ e)
    | ("--resume-html-single"::more) =>
      match requireFilename "--resume-html-single" more with
      | .ok f more' _ => opts { cfg with emitHtmlSingle := .resumeFrom f } more'
      | .error e => throw (↑ e)
    | ("--without-html-single"::more) => opts { cfg with emitHtmlSingle := .no } more

    | ("--with-html-multi"::more) => opts { cfg with emitHtmlMulti := .immediately } more
    | ("--delay-html-multi"::more) =>
      match requireFilename "--delay-html-multi" more with
      | .ok f more' _ => opts { cfg with emitHtmlMulti := .delay f } more'
      | .error e => throw (↑ e)
    | ("--resume-html-multi"::more) =>
      match requireFilename "--resume-html-multi" more with
      | .ok f more' _ => opts { cfg with emitHtmlMulti := .resumeFrom f } more'
      | .error e => throw (↑ e)
    | ("--without-html-multi"::more) => opts { cfg with emitHtmlMulti := .no } more

    | ("--with-word-count"::more) =>
      match requireFilename "--with-word-count" more with
      | .ok file more' _ => opts { cfg with wordCount := some file } more'
      | .error e => throw (↑ e)
    | ("--without-word-count"::more) => opts { cfg with wordCount := none } more
    | ("--draft"::more) => opts { cfg with draft := true } more
    | ("--twoside"::more) => opts { cfg with twoside := true } more
    | ("--verbose"::more) => opts { cfg with verbose := true } more
    | ("--remote-config"::more) =>
      match requireFilename "--remote-config" more with
      | .ok file more' _ => opts { cfg with remoteConfigFile := some file } more'
      | .error e => throw (↑ e)
    | (other :: _) => throw (↑ s!"Unknown option {other}")
    | [] => pure cfg


  fixBase (base : String) : String :=
    if base.endsWith "/" then base else base ++ "/"

  go (extensionImpls : ExtensionImpls) : IO UInt32 := do
    let cfg ← opts config options
    runWithLogger <| flip ReaderT.run extensionImpls do
      let appendixErrors := appendixProblems text
      unless appendixErrors.isEmpty do
        for problem in appendixErrors do
          reportError problem
        return

      if cfg.emitTeX then
        if cfg.verbose then
          IO.println s!"Saving TeX"
        emitTeX cfg.toConfig text

      emitHtml cfg.emitHtmlSingle .single cfg text traverseHtmlSingle emitHtmlSingle
      emitHtml cfg.emitHtmlMulti .multi cfg text traverseHtmlMulti emitHtmlMulti

      if let some wcFile := cfg.wordCount then
        if cfg.verbose then
          IO.println s!"Saving word counts to {wcFile}"
        wordCount wcFile cfg.toConfig text

  emitHtml
      (how : EmitHtml) (mode : Mode) (cfg : RenderConfig) (text : Part Manual)
      (traverse : RenderConfig → Part Manual → EmitM (Part Manual × TraverseState))
      (emit : RenderConfig → Part Manual → TraverseState → EmitM Unit) :
      EmitM Unit := do
    let outDir :=
      match mode with | .single => "html-single" | .multi => "html-multi"
    match how with
    | .no => pure ()
    | .immediately =>
      if cfg.verbose then
        IO.println s!"Saving {match mode with | .single => "single" | .multi => "multi"}-page HTML"
      let (text', traverseState) ← traverse cfg text
      emit cfg text' traverseState
      for step in extraSteps do
        step mode cfg.toConfig traverseState text'
    | .delay f =>
      let (text', traverseState) ← traverse cfg text
      emitXrefsJson (cfg.destination / outDir) traverseState
      SavedState.mk text' traverseState |>.save f
    | .resumeFrom f =>
      let {text, traverseState} ← SavedState.load f
      emit cfg text traverseState
      for step in extraSteps do
        step .single cfg.toConfig traverseState text
