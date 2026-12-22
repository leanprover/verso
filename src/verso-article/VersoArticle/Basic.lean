/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso
public import VersoStem
public import VersoArticle.Edition

set_option doc.verso true

public section

open Lean (ToJson FromJson)
open Verso.Stem hiding PartMetadata

namespace Verso.Genre

namespace Article

/--
Metadata for a part of an article.

The part that {lit}`articleMain` receives is the document, and every other part is a section. The
document fields apply only to the document. Each of them is unset by default.
-/
structure PartMetadata extends Stem.PartMetadata where
  /-- The article's authors. This is a document field. -/
  authors : List Author := []
  /-- Keywords that describe the article. This is a document field. -/
  keywords : List String := []
  /-- The date shown in the front matter. This is a document field. -/
  date : Option String := none
  /-- The venue where the article is published. This is a document field. -/
  venue : Option String := none
  /-- The article's DOI. This is a document field. -/
  doi : Option String := none
  /-- The URL of the published version. This is a document field. -/
  journalUrl : Option String := none
  /-- The publication date of the published version. This is a document field. -/
  publicationDate : Option String := none
  /--
  The editions that the article is built as. An empty list means the default editions in
  {lit}`Article.defaultEditions`, which contain only the HTML edition. If non-empty, only the
  provided editions are built. This is a document field.
  -/
  editions : List Edition := []
  /--
  The editions that include the section, which by default are all of them. Editions that don't
  match leave out the section and its subsections.
  -/
  only : Condition := {}
deriving BEq, Hashable, Repr, ToJson, FromJson

instance : IsStemPartMetadata PartMetadata :=
  ⟨PartMetadata.toPartMetadata, fun md s => { md with toPartMetadata := s }⟩

/-- The names of the document fields that are set in the metadata. -/
def PartMetadata.setDocumentFields (md : PartMetadata) : List String :=
  (if md.authors.isEmpty then [] else ["authors"]) ++
  (if md.keywords.isEmpty then [] else ["keywords"]) ++
  (if md.date.isNone then [] else ["date"]) ++
  (if md.venue.isNone then [] else ["venue"]) ++
  (if md.doi.isNone then [] else ["doi"]) ++
  (if md.journalUrl.isNone then [] else ["journalUrl"]) ++
  (if md.publicationDate.isNone then [] else ["publicationDate"]) ++
  (if md.editions.isEmpty then [] else ["editions"])

/-- Unsets every document field of the metadata. -/
def PartMetadata.withoutDocumentFields (md : PartMetadata) : PartMetadata :=
  { md with
    authors := [], keywords := [], date := none, venue := none, doi := none, journalUrl := none,
    publicationDate := none, editions := [] }

/-- The author that stands in for the authors of an anonymous edition. -/
def anonymousAuthor : Author := { name := { display := "Anonymous author(s)" } }

end Article

/-- A genre for writing articles that are built for several output targets at once. -/
@[expose]
def Article : Verso.Doc.Genre where
  PartMetadata := Article.PartMetadata
  Block := Block
  Inline := Inline
  TraverseContext := TraverseContext
  TraverseState := TraverseState

namespace Article

instance : StemGenre Article := ⟨rfl, rfl⟩

instance : Doc.LocalImages Article where
  image alt path := .other (Inline.image alt path) #[]

instance : BEq (Doc.Genre.PartMetadata Article) := inferInstanceAs (BEq PartMetadata)
instance : Hashable (Doc.Genre.PartMetadata Article) := inferInstanceAs (Hashable PartMetadata)
instance : Repr (Doc.Genre.PartMetadata Article) := inferInstanceAs (Repr PartMetadata)
instance : ToJson (Doc.Genre.PartMetadata Article) := inferInstanceAs (ToJson PartMetadata)
instance : FromJson (Doc.Genre.PartMetadata Article) := inferInstanceAs (FromJson PartMetadata)
instance : IsStemPartMetadata (Doc.Genre.PartMetadata Article) :=
  inferInstanceAs (IsStemPartMetadata PartMetadata)
instance : Inhabited (Doc.Genre.PartMetadata Article) := ⟨({} : PartMetadata)⟩

instance : Doc.TraversePart Article where
  inPart p := (·.inPart p)

instance : Doc.TraverseBlock Article where
  inBlock b := (·.inBlock b)

/--
Unsets the document fields of an article's sections, warning if any were unset.
-/
partial def withoutSectionDocumentFields (doc : Doc.Part Article) :
    Array String × Doc.Part Article :=
  let results := doc.subParts.map sectionFields
  (results.flatMap (·.1), { doc with subParts := results.map (·.2) })
where
  sectionFields (part : Doc.Part Article) : Array String × Doc.Part Article :=
    let (warnings, metadata) : Array String × Option PartMetadata := match part.metadata with
      | some md =>
        let fields := md.setDocumentFields
        if fields.isEmpty then (#[], some md)
        else
          let noun := if fields.length == 1 then "field" else "fields"
          let fieldList := ", ".intercalate (fields.map (s!"`{·}`"))
          (#[s!"Ignoring the document {noun} {fieldList} on the section “{part.titleString}”. \
              Document fields apply only to the document."],
            some md.withoutDocumentFields)
      | none => (#[], none)
    let results := part.subParts.map sectionFields
    (warnings ++ results.flatMap (·.1), { part with metadata, subParts := results.map (·.2) })

open Verso.Stem in
instance : Doc.Traverse Article TraverseM where
  part p := if p.metadata.isNone then pure (some {}) else pure none
  block _ := pure ()
  inline _ := pure ()
  genrePart startMeta part := do
    let «meta» : PartMetadata ← assignPartIdAndTag part startMeta
    let subs? := numberSubparts part.subParts {}
    pure <|
      if subs?.isNone && «meta» == startMeta then none
      else some { part with metadata := some «meta», subParts := subs?.getD part.subParts }
  genreBlock := traverseExtensionBlock
  genreInline := traverseExtensionInline

open Verso.Stem Verso.Output.TeX in
/--
Replaces each heading command with its starred form so that TeX doesn't number the headings.
-/
def unnumberedHeadings (opts : Doc.TeX.Options Article) : Doc.TeX.Options Article :=
  { opts with
    headerLevels := opts.headerLevels.map (· ++ "*")
    headerLevel := opts.headerLevel.map (Fin.cast (by simp)) }

open Verso.Stem Verso.Output.TeX in
/--
Renders parts to TeX, labeling each with its cross-reference tag. A part that isn't numbered, and
everything inside it, uses starred heading commands.
-/
instance : Doc.TeX.GenreTeX Article (ReaderT ExtensionImpls (BuildLogT IO)) where
  part go metadata txt := do
    let st ← Doc.TeX.state
    let label? := do
      let id ← metadata.id
      let link ← st.externalTags[id]?
      pure <| labelForTeX link.htmlId
    if metadata.number then
      go txt label?
    else
      withReader (fun (opts, ctx, st, texCtx) => (unnumberedHeadings opts, ctx, st, texCtx))
        (go txt label?)
  block goI goB b content := extensionBlockToTeX goI goB b content
  inline go i content := extensionInlineToTeX go i content

open Verso.Stem Verso.Multi in
instance : Doc.Html.GenreHtml Article (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) where
  part go «meta» txt := do
    let st ← Doc.Html.HtmlT.state
    let ctxt ← Doc.Html.HtmlT.context
    go txt fun level title => (partHeading st ctxt «meta».id level title).toHtml
  block goI goB b content := extensionBlockToHtml goI goB b content
  inline go i content := extensionInlineToHtml go i content
