/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Html
public import VersoArticle.Abstract
public import VersoArticle.Only
public import VersoStem.Marginalia
public import Cli

set_option doc.verso true

public section

open Verso.Doc (Part)
open Verso.Stem
open Verso.Stem.Citation (placeBibliography citeDescr bibliographyDescr anonymousCitations)

namespace Verso.Genre.Article

/-- The editions that an article has when its metadata doesn't list any. -/
def defaultEditions : List Edition := [.html]

/-- The editions that an article is built as, which are the default editions if it lists none. -/
def editionsOf (doc : Part Article) : List Edition :=
  match doc.metadata.map (·.editions) with
  | some (e :: es) => e :: es
  | _ => defaultEditions

/-- Settings for building an article. -/
structure Config where
  /-- The directory that contains a subdirectory for each edition. -/
  destination : System.FilePath := "_out"
  /-- The names of the editions to build. An empty list builds every edition. -/
  editions : List String := []
  /-- Whether draft-only content is included. -/
  draft : Bool := false
  /-- The most traversal passes to run before giving up on reaching a fixed point. -/
  maxTraversals : Nat := 20
  /-- Whether to report progress. -/
  verbose : Bool := false

/--
Traverses a particular edition of an article until traversal reaches a fixed point, returning the
traversed article and the final traversal state. Each counter's numbered blocks put their captions
where {name}`captionPlacements` says, or where their kind does.
-/
def traverse
    (doc : Part Article) (config : Config) (captionPlacements : Lean.NameMap CaptionPlacement := {})
    : BuildM (Part Article × TraverseState) := do
  let ctx : TraverseContext := {
    draft := config.draft
    permalinkHref := (·.anchor)
    captionPlacements
  }
  let mut doc := if config.draft then doc else removeDraftParts doc
  let impls ← read
  let mut state : TraverseState :=
    TraverseState.initialize {} |>.addSectionSearch "Sections of the article"
  for ⟨_, descr⟩ in impls.blockDescrs do
    state := descr.init state
  for ⟨_, descr⟩ in impls.inlineDescrs do
    state := descr.init state
  for i in 0...config.maxTraversals do
    if config.verbose then
      IO.println s!"Traversal pass {i}"
    let (doc', state') ← TraverseM.run impls ctx state (Doc.Genre.traverse Article doc)
    if doc' == doc && state' == state then
      return (doc', state')
    doc := doc'
    state := state'
  return (doc, state)

/-- Runs an action, prefixing each message that it logs with the name of an edition. -/
def inEdition (edition : Edition) (act : BuildM α) : BuildM α := do
  let logger ← readThe (Logger IO)
  let prefixed : Logger IO := { logger with
    log severity text loc := logger.log severity s!"In the edition `{edition.name}`: {text}" loc }
  withTheReader (Logger IO) (fun _ => prefixed) act

open Cli in
/-- The command-line interface of an article's executable, which runs {name}`handler`. -/
def articleCmd (handler : Cli.Parsed → IO UInt32) : Cli.Cmd := `[Cli|
  "article" VIA handler;
  "Builds the editions of an article."

  FLAGS:
    o, output : String;          "The directory that contains a subdirectory for each edition."
    e, edition : Array String;   "Builds only the indicated editions, which should be separated by commas."
    draft;                       "Includes draft-only content."
    v, verbose;                  "Reports progress."
]

/-- Applies a parsed command line to the settings for building an article. -/
def Config.ofParsed (config : Config) (p : Cli.Parsed) : Config := {
  config with
  destination := p.flag? "output" |>.map (·.as! String) |>.getD config.destination
  editions := p.flag? "edition" |>.map (·.as! (Array String) |>.toList) |>.getD config.editions
  draft := config.draft || p.hasFlag "draft"
  verbose := config.verbose || p.hasFlag "verbose"
}

/--
Builds an article's editions with their templates, as directed by the command line in
{name}`options`.

Each edition is built in a subdirectory of the output directory with the edition's name. Run the
executable with {lit}`--help` for the command-line options.
-/
def articleMain (doc : Part Article) (options : List String)
    (extensionImpls : ExtensionImpls := by exact extension_impls% (genre := Verso.Genre.Article))
    (templates : Templates := by exact article_templates%)
    (config : Config := {}) : IO UInt32 :=
  (articleCmd fun p => runWithLogger <| ReaderT.run (go (config.ofParsed p)) extensionImpls).validate options
where
  go (cfg : Config) : BuildM Unit := do
    let (fieldWarnings, doc) := withoutSectionDocumentFields doc
    for warning in fieldWarnings do
      reportWarning warning
    reportMisplacedAbstracts doc
    let appendixErrors := appendixProblems doc
    unless appendixErrors.isEmpty do
      for problem in appendixErrors do
        reportError problem
      return
    let all := editionsOf doc
    let names := all.map (·.name)
    let duplicates := names.eraseDups.filter fun n => names.count n > 1
    unless duplicates.isEmpty do
      let list := ", ".intercalate (duplicates.map (s!"`{·}`"))
      reportError s!"The article has more than one edition named {list}. Give each edition its own \
        name, because the name selects the edition and is the name of its output directory."
      return
    let flagged := all.filter (·.properties.flag `anonymous)
    unless flagged.isEmpty do
      for edition in flagged do
        reportError s!"The edition `{edition.name}` sets the flag `anonymous` in its properties. \
          Set the edition's `anonymous` field instead, as in `.html (anonymous := true)`."
      return
    for name in cfg.editions do
      unless all.any (·.name == name) do
        reportError s!"The article has no edition named `{name}`."
    let selected :=
      if cfg.editions.isEmpty then all else all.filter (cfg.editions.contains ·.name)
    for edition in selected do
      let some template := templates.find? edition.template
        | reportError s!"The edition `{edition.name}` uses the template `{edition.template}`, \
            which isn't registered."
      try
        let product ← inEdition edition do
          let renderer ← match template.citations edition with
            | .ok r => pure r
            | .error e => throw <| .userError e
          let view := forEdition edition doc
          -- The names of the cited constants can identify the authors.
          let view := if edition.anonymous then anonymousCitations view else view
          let view := match template.bibliographySection edition with
            | some title => placeBibliography view title (draft := cfg.draft)
            | none => view
          -- The edition's choices override the template's.
          let placements :=
            edition.captionPlacements.foldl (init := template.captionPlacements) (·.insert)
          -- The edition's renderer replaces the descriptors of citations and bibliographies.
          withReader (·.insertInline ``Stem.Inline.cite (citeDescr renderer)
              |>.insertBlock ``Stem.Block.bibliography (bibliographyDescr renderer)) do
            let (view, state) ← traverse (footnotesToMarginNotes view) cfg placements
            template.build edition view state (cfg.destination / edition.name)
        IO.println s!"Built the edition `{edition.name}`: {product}"
      catch e =>
        reportError s!"Building the edition `{edition.name}` failed: {e}"
