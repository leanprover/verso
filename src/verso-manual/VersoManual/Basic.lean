/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Std.Data.HashSet
import Std.Data.TreeSet
import Verso.Doc
public import Verso.Instances
public import Verso.Doc.Html
public import Verso.Doc.TeX
public import MultiVerso
public import MultiVerso.InternalId
public import MultiVerso.NameMap
public import MultiVerso.Slug
public import VersoSearch
public import VersoSearch.DomainSearch
public import VersoStem.Extension
import Verso.Output.Html
public import Verso.Output.TeX
public import Verso.BEq
public import VersoStem
public import VersoManual.Compat
import Verso.Method

set_option doc.verso true

public section

open Lean (Name Json NameMap ToJson FromJson Html)
open Std (HashSet HashMap TreeSet)
open Verso.Doc
open Verso.Multi
open Verso.Output
open Verso.BEq
open Verso.Stem

namespace Verso.Genre.Manual

export Verso.Multi (InternalId)
export Stem (BlockDescr BlockToHtml BlockToTeX BlockTraversal ExtensionImpls InlineDescr InlineToHtml InlineToTeX InlineTraversal isDraft TraverseM)
export Stem (ancestorSearchPriority savePartXref sectionDomain sectionNumberString sectionString)
export Stem (convDomain docstringDomain exampleDomain optionDomain suggestionDomain syntaxKindDomain tacticDomain technicalTermDomain)

/--
A representation of domains.

A domain is a particular namespace of documentable entities.

Generally, domains are identified by their name, but having a representation for them
means that they can be used with Lean's standard namespace features and have docstrings.
-/
structure Domain where
  name : Name := by exact decl_name%

def doc : Domain := {}
def doc.suggestion : Domain := {}
def doc.tactic : Domain := {}
def doc.tech : Domain := {}
def doc.syntaxKind : Domain := {}
def doc.option : Domain := {}
def doc.tactic.conv : Domain := {}


/-- Names defined as examples -/
-- Protected to avoid taking up good namespace
protected def «example» : Domain := {}

inductive Output where
  | /-- LaTeX -/
    tex
  | /-- HTML - one page per part at the given depth -/
    html (depth : Nat)
deriving DecidableEq, BEq, Hashable

export Stem (extraFileName)

def StringSet := HashSet String

@[inherit_doc Stem.Block]
abbrev Block := Stem.Block

@[inherit_doc Stem.Inline]
abbrev Inline := Stem.Inline

/-- When rendering multi-page HTML, should splitting pages follow the depth setting? -/
inductive HtmlSplitMode where
  | /-- Follow the main setting -/ default
  |  /-- Do not split here nor in child parts -/ never
deriving BEq, Hashable, Repr, ToJson, FromJson

instance : Inhabited HtmlSplitMode := ⟨.default⟩

/-- Metadata for the manual -/
structure PartMetadata extends Stem.PartMetadata where
  /-- The book's authors -/
  authors : List String := []
  /-- An extra note to show after the author list -/
  authorshipNote : Option String := none
  /-- The publication date -/
  date : Option String := none
  /-- If this part ends up as the root of a file, use this name for it -/
  file : Option String := none
  /-- If {name}`true`, this part will display a list of subparts that are separate HTML pages. -/
  htmlToc := true
  /-- How should this document be split when rendering multi-page HTML output? -/
  htmlSplit : HtmlSplitMode := .default
deriving BEq, Hashable, Repr, ToJson, FromJson

instance : IsStemPartMetadata PartMetadata :=
  ⟨PartMetadata.toPartMetadata, fun md s => { md with toPartMetadata := s }⟩

end Manual

/-- A genre for writing reference manuals and other book-like documents. -/
@[expose]
def Manual : Genre where
  PartMetadata := Manual.PartMetadata
  Block := Manual.Block
  Inline := Manual.Inline
  TraverseContext := Stem.TraverseContext
  TraverseState := Stem.TraverseState

instance : StemGenre Manual := ⟨rfl, rfl⟩

instance : BEq (Genre.PartMetadata Manual) := inferInstanceAs (BEq Manual.PartMetadata)
instance : Hashable (Genre.PartMetadata Manual) := inferInstanceAs (Hashable Manual.PartMetadata)
instance : Repr (Genre.PartMetadata Manual) := inferInstanceAs (Repr Manual.PartMetadata)
instance : ToJson (Genre.PartMetadata Manual) := inferInstanceAs (ToJson Manual.PartMetadata)
instance : FromJson (Genre.PartMetadata Manual) := inferInstanceAs (FromJson Manual.PartMetadata)

instance : IsStemPartMetadata (Genre.PartMetadata Manual) := inferInstanceAs (IsStemPartMetadata Manual.PartMetadata)
instance : Inhabited (Genre.PartMetadata Manual) := ⟨({} : Manual.PartMetadata)⟩

/--
Lifts highlighted-code rendering for {name}`Manual` into HTML generation for {name}`AnyStem`, the
genre that extensions are written against.
-/
instance [Monad m] : MonadLift (Code.HighlightHtmlM Manual) (Html.HtmlT AnyStem m) where
  monadLift act := monadLift (m := Code.HighlightHtmlM AnyStem) act

namespace Manual

@[deprecated "Use `Verso.reportError` instead." (since := "2026-05-29")]
def logError [MonadBuildLog m] (err : String) : m Unit :=
  Verso.reportError err


def _root_.Verso.Multi.AllRemotes.remoteTargets (remoteContent : AllRemotes) : Code.LinkTargets ρ where
  const := fun x _ctxt? =>
    fromRemoteDomain docstringDomain x.toString (s!"doc ({·})") (s!"Documentation for {x} in {·}")
  option := fun x _ctxt? =>
    fromRemoteDomain optionDomain x.toString (s!"doc ({·})") (s!"Documentation for option {x} in {·}")
  keyword := fun k _ctxt? =>
    fromRemoteDomain tacticDomain k.toString (s!"doc ({·})") (s!"Documentation for tactic in {·}") ++
    fromRemoteDomain syntaxKindDomain k.toString (s!"doc ({·})") (s!"Documentation for syntax in {·}") ++
    fromRemoteDomain convDomain k.toString (s!"doc ({·})") (s!"Documentation for conv tactic in {·}")
where

  fromRemoteDomain (domain : Name) (canonicalName : String) (shortDescription description : String → String) : Array Code.CodeLink := Id.run do
    remoteContent.toArray.filterMap fun (r, info) =>
      let objs := info.getDomainObject? domain canonicalName |>.getD #[]
      if h : objs.size = 1 then
        some {
          shortDescription := shortDescription info.shortName,
          description := description info.longName,
          href := objs[0].link.link
        }
      else none

instance : TraversePart Manual where
  inPart p := (·.inPart p)

instance : TraverseBlock Manual where
  inBlock b := (·.inBlock b)

instance : Traverse Manual TraverseM where
  part p := private
    if p.metadata.isNone then pure (some {}) else pure none
  block _ := private pure ()
  inline _ := private pure ()
  genrePart startMeta part := private do
    let «meta» ← assignPartIdAndTag part startMeta
    let subs? := numberSubparts part.subParts {}
    pure <|
      if subs?.isNone && «meta» == startMeta then none
      else some { part with metadata := some «meta», subParts := subs?.getD part.subParts }

  genreBlock := private traverseExtensionBlock
  genreInline := private traverseExtensionInline

open Verso.Output.TeX in
instance : TeX.GenreTeX Manual (ReaderT ExtensionImpls (BuildLogT IO)) where
  part go metadata txt := do
    let st ← TeX.state
    let label? := do
      let id ← metadata.id
      let link ← st.externalTags[id]?
      pure <| labelForTeX link.htmlId
    go txt label?
  block goI goB b content := extensionBlockToTeX goI goB b content
  inline go i content := extensionInlineToTeX go i content

/--
Links a permalink to the manual's find page, which looks up the object's current location.

Both names are escaped, because they may contain characters with meaning in URLs.
-/
def findPageLink (target : PermalinkTarget) : Option String :=
  let domain := System.Uri.escapeUri (toString target.domain)
  let canonicalName := System.Uri.escapeUri target.canonicalName
  some s!"/find/?domain={domain}&name={canonicalName}"

open Verso.Output.Html in
instance : Html.GenreHtml Manual (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) where
  part go «meta» txt := do
    let st ← Verso.Doc.Html.HtmlT.state
    let ctxt ← Verso.Doc.Html.HtmlT.context
    go txt fun level title => (partHeading st ctxt meta.id level title).toHtml

  block goI goB b content := extensionBlockToHtml goI goB b content

  inline go i content := extensionInlineToHtml go i content
