/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Basic
public import VersoArticle.Templates.Toc
import VersoArticle.Templates.FrontMatter
import VersoArticle.Abstract
import VersoArticle.Templates.WebFonts
import Verso.Output.Html.Page
import VersoStem.Search
import Verso.FilePlan
import Verso.DataDir
import VersoSearch.DomainSearch
import MultiVerso

set_option doc.verso true

public section

namespace Verso.Genre.Article

open Verso.Doc (Part)
open Verso.Stem
open Verso.Output Html
open Lean (Html)
open Lean (Name ToJson FromJson toJson fromJson?)
open Verso.FS (FilePlan)
open Verso (dataSubdir)

/-- The stylesheet for the page layout of HTML editions. -/
def articleCss : String := include_str "../../../../static-web/article/article.css"

/-- The script that follows the reader's position in the table of contents. -/
def tocJs : String := include_str "../../../../static-web/article/toc.js"

/-- The script that runs the theme switch. -/
def themeJs : String := include_str "../../../../static-web/article/theme.js"

/-- The script that lets keyboard users scroll code blocks that are wider than the text column. -/
def codeScrollJs : String := include_str "../../../../static-web/article/code-scroll.js"

/-- The directory next to {lit}`index.html` that contains the page's support files. -/
def dataDir : String := "-verso-data"

/-- ORCID's iD icon, from {lit}`https://orcid.org/assets/vectors/orcid.logo.icon.svg`. -/
def orcidIdSvg : String := include_str "../../../../static-web/article/orcid-id.svg"

/-- Options for HTML editions. -/
structure HtmlOptions where
  /--
  The number of levels of sections that the table of contents shows. By default, it shows the
  top-level sections and unfolds the subsections of the section that the reader is in.
  -/
  tocDepth : Option Nat := none
  /--
  The URL where the edition is published. The page's metadata for search engines and link previews
  includes the tags that need an absolute URL only when it is set.
  -/
  baseUrl : Option String := none
deriving Repr, ToJson, FromJson

/--
Adds the class {lit}`image-only` to every paragraph that contains an image and nothing else apart
from whitespace, so that the stylesheet can center it.
-/
partial def markImageParagraphs : Html → Html
  | .element "p" attrs children =>
    let children := markImageParagraphs children
    if isLoneImage children then
      let classes := match attrs.find? (·.1 == "class") with
        | some (_, c) => c ++ " image-only"
        | none => "image-only"
      .element "p" (attrs.filter (·.1 != "class") |>.push ("class", classes)) children
    else .element "p" attrs children
  | .element tag attrs children => .element tag attrs (markImageParagraphs children)
  | .seq xs => .seq (xs.map markImageParagraphs)
  | other => other
where
  /-- The parts of some HTML, with sequences flattened and whitespace text left out. -/
  parts : Html → Array Html
    | .seq xs => xs.flatMap parts
    | .text s => if s.trimAscii.isEmpty then #[] else #[.text s]
    | other => #[other]
  isLoneImage (html : Html) : Bool :=
    match parts html with
    | #[.element "img" _ _] => true
    | _ => false

/-- An article rendered as HTML. -/
structure ArticleHtml where
  /-- The article's title. -/
  title : Html
  /-- The authors and the line with the venue, date and DOI. -/
  frontMatter : Html
  /-- The article's abstract, text and sections, and “Authors”. -/
  body : Html
  /-- The text of the abstract, without markup. -/
  abstractText : Option String
  /-- The table of contents. -/
  toc : Html
  /-- The hover data that the body refers to. -/
  hovers : Verso.Code.Hover.State Html

/--
Renders the article's title, front matter, text and table of contents as HTML. An anonymous edition
shows a line that stands in for the authors and leaves out “Authors”.
-/
def renderArticleHtml (doc : Part Article) (state : TraverseState) (options : HtmlOptions)
    (anonymous : Bool) : BuildM ArticleHtml := do
  let md := doc.metadata.getD {}
  let (abstract, doc) := match extractAbstract doc with
    | some (a, rest) => (some a, rest)
    | none => (none, doc)
  let ctxt : TraverseContext := { permalinkHref := (·.anchor) }
  let definitionIds := state.definitionIds ctxt
  let linkTargets := state.localTargets
  let render {α} [Doc.Html.ToHtml Article (ReaderT Multi.AllRemotes BuildM) α]
      (opts : Doc.Html.Options) (ctxt : TraverseContext) (x : α) :=
    Article.toHtml opts ctxt state definitionIds linkTargets {} x
  let act : StateT (Verso.Code.Hover.State Html) (ReaderT Multi.AllRemotes BuildM) (Html × Html × Html) := do
    let title ← Html.seq <$> doc.title.mapM (render {} ctxt)
    let abstract ← abstract.mapM (render {} ctxt)
    let body ← Html.seq <$> doc.content.mapM (render {} ctxt)
    let body := abstract.getD .empty ++ body
    let sections ← Html.seq <$>
      doc.subParts.mapM fun p => render { headerLevel := 2 } (ctxt.inPart p) p
    let renderTitle ctxt (part : Part Article) := Html.seq <$> part.title.mapM (render {} ctxt)
    let (appendices, others) := doc.subParts.partition (·.metadata.any (·.appendix))
    let authorsSection := if anonymous then .empty else authorsSectionHtml dataDir md.authors
    let authorsEntry : Array TocEntry :=
      if authorsSection.isEmpty then #[]
      else #[{ title := .text "Authors", htmlId := some authorsSectionId, children := #[] }]
    let toc := tocHtml options.tocDepth
      (← tocEntries state renderTitle ctxt others) (← tocEntries state renderTitle ctxt appendices)
      authorsEntry
    pure (title, markImageParagraphs (body ++ sections) ++ authorsSection, toc)
  let ((title, body, toc), hovers) ← (act.run {}).run {}
  let authors :=
    if md.authors.isEmpty then .empty
    else if anonymous then anonymousAuthorsHtml
    else authorsHtml dataDir md.authors
  let frontMatter := authors ++ publicationLineHtml md
  let abstractText := abstract.map blockText
  return { title, frontMatter, body, abstractText, toc, hovers }

/--
The script that runs before the page is drawn. It adds the class {lit}`js` to the root element, so
that styles that depend on scripts apply from the first render. It also applies the theme that the
reader chose, so the page is drawn in that theme from the start.
-/
def earlyJs : String :=
  "document.documentElement.classList.add(\"js\");" ++
  "try{const t=localStorage.getItem(\"verso-article-theme\");" ++
  "if(t===\"light\"||t===\"dark\")document.documentElement.dataset.theme=t}catch(e){}"

/--
An HTML comment that credits the typefaces that the page bundles, with their sources and licenses.
Each license's text is next to the font's files in {lit}`-verso-data`.
-/
def fontCredits : Html :=
  let line (name source license : String) := s!"\n  {name}: {source}, {license}"
  let fonts := WebFont.all.toList.map fun f => line f.family f.source f.license
  let math := line "New Computer Modern Math (through MathJax)"
    "https://www.mathjax.org/" "GUST Font License"
  .raw <| "<!-- Typefaces:" ++ String.join fonts ++ math ++ "\n-->"

/-- The switch between the automatic, light and dark themes. -/
def themeSwitch : Html :=
  let choice (value label : String) (icon : Html) : Html :=
    .element "label" #[("title", label)] <|
      .element "input" #[("type", "radio"), ("name", "theme"), ("value", value)] .empty ++
      icon ++ .element "span" #[("class", "visually-hidden")] (.text label)
  let svg (body : Html) : Html :=
    .element "svg" #[("viewBox", "0 0 24 24"), ("width", "16"), ("height", "16"),
      ("aria-hidden", "true"), ("focusable", "false")] body
  let circle (attrs : Array (String × String)) : Html := .element "circle" attrs .empty
  let path (attrs : Array (String × String)) : Html := .element "path" attrs .empty
  let auto := svg <|
    circle #[("cx", "12"), ("cy", "12"), ("r", "8"), ("stroke", "currentColor"),
      ("stroke-width", "2"), ("fill", "none")] ++
    path #[("d", "M12 4a8 8 0 0 1 0 16z"), ("fill", "currentColor")]
  let light := svg <|
    circle #[("cx", "12"), ("cy", "12"), ("r", "4"), ("fill", "currentColor")] ++
    path #[("d", "M12 2v3M12 19v3M2 12h3M19 12h3M4.9 4.9l2.1 2.1M17 17l2.1 2.1M4.9 19.1L7 17M17 7l2.1-2.1"),
      ("stroke", "currentColor"), ("stroke-width", "2"), ("stroke-linecap", "round")]
  let dark := svg <|
    path #[("d", "M20 14.5A8 8 0 0 1 9.5 4a8 8 0 1 0 10.5 10.5z"), ("fill", "currentColor")]
  .element "fieldset" #[("class", "theme-switch")] <|
    .element "legend" #[("class", "visually-hidden")] (.text "Theme") ++
    choice "auto" "Automatic theme" auto ++ choice "light" "Light theme" light ++
    choice "dark" "Dark theme" dark

/-- The page for an HTML edition. -/
def articlePage (textTitle : String) (article : ArticleHtml) (headMeta : Html) (assets : HeadAssets) :
    Html :=
  let title := article.title
  let body := article.body
  html%{
    <html lang="en">
      <head>
        <meta charset="utf-8"/>
        {fontCredits}
        <base href="./"/>
        <meta name="viewport" content="width=device-width, initial-scale=1"/>
        <title>{textTitle}</title>
        {headMeta}
        <script>{Html.raw earlyJs}</script>
        <link rel="stylesheet" href={s!"{dataDir}/verso-vars.css"}/>
        {assets.stylesHtml}
        <link rel="stylesheet" href={s!"{dataDir}/article.css"}/>
        {assets.scriptsHtml}
        <script src={s!"{dataDir}/toc.js"} defer="defer"></script>
        <script src={s!"{dataDir}/theme.js"} defer="defer"></script>
        <script src={s!"{dataDir}/code-scroll.js"} defer="defer"></script>
        {Verso.Search.searchAssetTags}
      </head>
      <body>
        <button type="button" class="article-nav-button" popovertarget="article-nav"
            aria-label="Contents">
          <span class="nav-icon" aria-hidden="true">
            <span class="line"></span><span class="line"></span><span class="line"></span>
          </span>
        </button>
        <div class="article-layout">
          <nav id="article-nav" popover="auto" aria-label="Contents">
            <div class="article-search" data-verso-search-mount=""></div>
            <button type="button" class="article-search-opener">
              <svg viewBox="0 0 24 24" width="16" height="16" aria-hidden="true" focusable="false">
                <circle cx="10" cy="10" r="6" stroke="currentColor" stroke-width="2" fill="none"/>
                <path d="M15 15l5 5" stroke="currentColor" stroke-width="2" stroke-linecap="round"/>
              </svg>
              {Html.text "Search…"}
            </button>
            {article.toc}
            {themeSwitch}
          </nav>
          <div id="article-search-popover" popover="auto" role="dialog" aria-label="Search"></div>
          <main>
            <header class="front-matter">
              <h1>{title}</h1>
              {article.frontMatter}
            </header>
            {body}
          </main>
        </div>
      </body>
    </html>
  }

/--
The HTML template.

It writes {lit}`index.html` to the output directory. The page's scripts, stylesheets, fonts and
math renderer are in {lit}`-verso-data`, and the hover data for Lean code is in
{lit}`-verso-docs.json`. The search box's scripts and the article's search index are in
{lit}`-verso-search`, and {lit}`xref.json` lists the article's sections and other searchable
items.
-/
@[article_template]
def Template.html : Template where
  citations _ := .ok { html? := some { headingNames := ("Section", "Subsection") } }
  build edition doc state outDir := do
    let options ← match fromJson? (α := HtmlOptions) edition.options with
      | .ok o => pure o
      | .error e => throw <| .userError s!"The HTML options of `{edition.name}` are invalid: {e}"
    let state := state.addExtensionResources { features := {.math}, mathRenderer := some .mathJax } [] []
    let article ← renderArticleHtml doc state options edition.anonymous
    let headMeta := headMetaHtml (doc.metadata.getD {}) doc.titleString article.abstractText
      edition.anonymous options.baseUrl
    let page := articlePage doc.titleString article headMeta (state.headAssets dataDir)
    let page ← match finalizePage none page with
      | .ok page => pure page
      | .error e => throw <| .userError e
    let builtIn := "Verso's built-in files"
    let data : System.FilePath := dataDir
    let fontFaces := String.join (WebFont.all.toList.map (·.fontFaces "fonts"))
    let mut site : FilePlan BuildM := {}
    site := site
      |>.add (data / "verso-vars.css") builtIn (.text «verso-vars.css»)
      |>.add (data / "article.css") builtIn
        (.text (fontFaces ++ "\n" ++ permalinkCss ++ "\n" ++ articleCss))
      |>.add (data / "toc.js") builtIn (.text tocJs)
      |>.add (data / "theme.js") builtIn (.text themeJs)
      |>.add (data / "code-scroll.js") builtIn (.text codeScrollJs)
      |>.add (data / "orcid-id.svg") builtIn (.text orcidIdSvg)
    for font in WebFont.all do
      site ← site.addCopies (data / "fonts" / font.directory) s!"the font `{font.directory}`"
        (← (dataSubdir ("fonts" / font.directory) : IO _))
    for (name, contents) in state.toHtmlAssets.files do
      site := site.add (data / name) s!"the asset `{name}`"
        (contents.elim .text .bytes)
    for feature in state.features do
      if let some name := feature.dataDirName? state.math then
        site ← site.addCopies (data / name) s!"Verso's `{name}` files"
          (← (dataSubdir name : IO _))
    for (path, name) in state.imageFiles do
      site := site.add ("images" / name) s!"the image `{path}`" (.copy path)
    site := site
      |>.add "-verso-docs.json" "the hover data" (.text (toString article.hovers.dedup.docJson))
      |>.add "xref.json" "the cross-reference data"
        (.text (Multi.xrefJson state.domains state.externalTags).compress)
    for (name, contents) in searchBoxFiles state.quickJump do
      site := site.add ("-verso-search" / name) "the search box" (contents.elim .text .bytes)
    for (name, contents) in ← searchIndexFiles state ({} : TraverseContext) doc do
      site := site.add ("-verso-search" / name) "the search index" (.text contents)
    site := site.add "index.html" "the article's page" (.text ("<!DOCTYPE html>\n" ++ page.render))
    let clashes := state.toHtmlAssets.conflicts ++ site.clashes
    unless clashes.isEmpty do
      for message in clashes do
        reportError message
      throw <| .userError s!"The output of `{edition.name}` has clashing files"
    site.write outDir
    let index := outDir / "index.html"
    return index

/--
The HTML edition, which every article has unless it lists its editions.
-/
def Edition.html
    (name := "html") (label := "HTML version") (options : HtmlOptions := {})
    (captionPlacements : List (Name × CaptionPlacement) := []) (anonymous : Bool := false)
    : Edition where
  name
  label
  template := ``Template.html
  anonymous
  properties := .ofList [(`format, "HTML")]
  options := toJson options
  captionPlacements := captionPlacementsOfList captionPlacements
