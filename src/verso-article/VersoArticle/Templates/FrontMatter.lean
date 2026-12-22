/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Basic

set_option doc.verso true

namespace Verso.Genre.Article

open Verso.Doc (Part)
open Verso.Stem
open Verso.Output Html
open Lean (Html)

/-- The {lit}`id` of the “Authors” section of an HTML edition. -/
public def authorsSectionId : String := "authors"

/-- The {lit}`id` of an author's entry in “Authors”, by the author's position. -/
def authorEntryId (i : Nat) : String := s!"author-{i + 1}"

/-- The {lit}`id` of the popover with an author's details, by the author's position. -/
def authorDetailsId (i : Nat) : String := s!"author-{i + 1}-details"

/-- The URL of an ORCID record. -/
def orcidUrl (orcid : String) : String := s!"https://orcid.org/{orcid}"

/-- The URL of an organization's ROR record. The ID may be given with or without the URL. -/
def rorUrl (ror : String) : String :=
  if ror.startsWith "https://" then ror else s!"https://ror.org/{ror}"

/-- The URL of a DOI. -/
def doiUrl (doi : String) : String := s!"https://doi.org/{doi}"

/-- An affiliation as one line of text, in the order of a postal address. -/
def affiliationText (aff : Affiliation) : String := ", ".intercalate aff.addressParts

/-- The ORCID iD icon, linked to the record. {name}`dataDir` is the directory of the page's assets. -/
def orcidIcon (dataDir orcid : String) : Html :=
  .element "a" #[("class", "orcid"), ("href", orcidUrl orcid), ("aria-label", s!"ORCID iD {orcid}")]
    (.element "img" #[("src", s!"{dataDir}/orcid-id.svg"), ("alt", ""), ("width", "16"),
      ("height", "16")] .empty)

/-- Links to an author's email address, web page and identifier, as a list of items. -/
def authorLinks (a : Author) : Array Html :=
  let item (label : String) (body : Html) : Html :=
    .element "li" #[] (.element "span" #[("class", "label")] (.text label) ++ .text " " ++ body)
  let link (href text : String) : Html := .element "a" #[("href", href)] (.text text)
  a.email.toArray.map (fun e => item "Email" (link s!"mailto:{e}" e)) ++
  a.url.toArray.map (fun u => item "Web" (link u u)) ++
  a.orcid.toArray.map (fun o => item "ORCID" (link (orcidUrl o) o)) ++
  a.ror.toArray.map (fun r => item "ROR" (link (rorUrl r) r)) ++
  a.notes.toArray.map (fun n => .element "li" #[] (.text n.text))

/--
Renders the authors of an HTML edition: their names, their affiliations, and a popover for each
name with the author's details.

Each name is followed by the numbers of its affiliations when the authors have more than one
affiliation between them. The popovers link to the authors' entries in “Authors”.
-/
public def authorsHtml (dataDir : String) (authors : List Author) : Html :=
  let authors := authors.toArray
  let affiliations := distinctAffiliations authors.toList
  let marked := affiliations.size > 1
  let markers (a : Author) : Html :=
    if !marked then .empty
    else
      let nums := a.affiliation.filterMap fun aff => (affiliations.idxOf? aff).map (· + 1)
      if nums.isEmpty then .empty
      else .element "sup" #[("class", "affiliation-markers")]
        (.text (",".intercalate (nums.map toString)))
  let name (i : Nat) (a : Author) : Html :=
    .element "span" #[("class", "author")] <|
      .element "button" #[("type", "button"), ("class", "author-name opens-details"),
        ("popovertarget", authorDetailsId i), ("style", s!"anchor-name: --{authorEntryId i}")]
        (.text a.displayName) ++
      markers a ++
      (a.orcid.map (orcidIcon dataDir) |>.getD .empty)
  let names := authors.mapIdx name
  let separator (i : Nat) : Html :=
    if i == 0 then .empty
    else if i + 1 == names.size then .text (if names.size == 2 then " and " else ", and ")
    else .text ", "
  let line := .element "p" #[("class", "authors")] (.seq (names.mapIdx fun i n => separator i ++ n))
  let affiliationList :=
    if affiliations.isEmpty then .empty
    else if !marked then
      .element "p" #[("class", "affiliations")] (.text (affiliationText affiliations[0]!))
    else
      .element "ol" #[("class", "affiliations")] <| .seq <| affiliations.mapIdx fun i aff =>
        .element "li" #[] (.element "sup" #[] (.text (toString (i + 1))) ++ .text " " ++
          .text (affiliationText aff))
  let details := .seq <| authors.mapIdx fun i a =>
    .element "div" #[("id", authorDetailsId i), ("class", "author-details"), ("popover", "auto"),
        ("style", s!"position-anchor: --{authorEntryId i}")] <|
      .element "p" #[("class", "author-details-name")] (.text a.displayName) ++
      .element "ul" #[] (.seq (authorLinks a)) ++
      .element "a" #[("href", s!"#{authorEntryId i}")] (.text "Authors")
  .element "div" #[("class", "front-authors")] (line ++ affiliationList ++ details)

/-- The line that stands in for the authors of an anonymous edition. -/
public def anonymousAuthorsHtml : Html :=
  .element "p" #[("class", "authors anonymous")] (.text anonymousAuthor.name.display)

/--
Renders the line with the venue, date and DOI. Only the fields that are set are shown, and the line
is left out when none of them are.
-/
public def publicationLineHtml (md : PartMetadata) : Html :=
  let venue := md.venue.map fun v =>
    match md.journalUrl with
    | some url => Html.element "a" #[("href", url)] (.text v)
    | none => .element "span" #[("class", "venue")] (.text v)
  let date := md.date.map fun d => Html.element "span" #[("class", "date")] (.text d)
  let doi := md.doi.map fun d => Html.element "a" #[("class", "doi"), ("href", doiUrl d)] (.text (doiUrl d))
  let parts := venue.toArray ++ date.toArray ++ doi.toArray
  if parts.isEmpty then .empty
  else
    .element "p" #[("class", "publication")] <| .seq <| parts.mapIdx fun i p =>
      (if i == 0 then .empty else .element "span" #[("class", "separator"), ("aria-hidden", "true")] (.text " · ")) ++ p

/--
Renders the “Authors” section, with each author's affiliations, email address, web page,
identifier and notes.
-/
public def authorsSectionHtml (dataDir : String) (authors : List Author) : Html :=
  if authors.isEmpty then .empty
  else
    let entry (i : Nat) (a : Author) : Html :=
      .element "div" #[("id", authorEntryId i), ("class", "author-entry")] <|
        .element "p" #[("class", "author-entry-name")]
          (.text a.displayName ++ (a.orcid.map (orcidIcon dataDir) |>.getD .empty)) ++
        .seq (a.affiliation.toArray.map fun aff =>
          .element "p" #[("class", "author-entry-affiliation")] (.text (affiliationText aff))) ++
        .element "ul" #[] (.seq (authorLinks a))
    .element "section" #[("id", authorsSectionId), ("class", "authors-section")] <|
      .element "h2" #[] (.text "Authors") ++
      .seq (authors.toArray.mapIdx entry)

mutual
  /-- The text of an inline, without its markup. -/
  public partial def inlineText : Doc.Inline Article → String
    | .text s | .code s | .math _ s | .linebreak s => s
    | .emph xs | .bold xs | .link xs _ | .concat xs | .other _ xs => String.join (xs.toList.map inlineText)
    | .footnote .. | .image .. => ""

  /-- The text of a block, without its markup, with a space between paragraphs. -/
  public partial def blockText : Doc.Block Article → String
    | .para xs => String.join (xs.toList.map inlineText)
    | .code s => s
    | .ul items | .ol _ items => " ".intercalate (items.toList.map fun i => " ".intercalate (i.contents.toList.map blockText))
    | .dl items => " ".intercalate (items.toList.map fun i => " ".intercalate (i.desc.toList.map blockText))
    | .blockquote bs | .concat bs | .other _ bs => " ".intercalate (bs.toList.map blockText)
end

/--
Renders the tags in the page's head that describe the article to search engines and to sites that
show link previews.

Google Scholar reads the {lit}`citation_` tags, and link previews use the Open Graph tags. Tags that
describe the authors are left out when {name}`anonymous` is true. {name}`baseUrl` is the URL where the
edition is published, and the tags that need an absolute URL are included only when it is given.
-/
public def headMetaHtml (md : PartMetadata) (title : String) (description : Option String)
    (anonymous : Bool) (baseUrl : Option String) : Html :=
  let metaTag (name content : String) : Html :=
    .element "meta" #[("name", name), ("content", content)] .empty
  let prop (property content : String) : Html :=
    .element "meta" #[("property", property), ("content", content)] .empty
  let authors := if anonymous then [] else md.authors
  let authorTags := authors.toArray.map fun a =>
    metaTag "citation_author" a.displayName ++
    .seq (a.affiliation.toArray.map fun aff => metaTag "citation_author_institution" (affiliationText aff)) ++
    (a.orcid.map (fun o => metaTag "citation_author_orcid" (orcidUrl o)) |>.getD .empty)
  let url := baseUrl.map fun u => if u.endsWith "/" then u else u ++ "/"
  .seq <| #[metaTag "citation_title" title] ++ authorTags ++
    ((md.publicationDate <|> md.date).map (metaTag "citation_publication_date" ·)).toArray ++
    (md.venue.map (metaTag "citation_journal_title" ·)).toArray ++
    (md.doi.map (metaTag "citation_doi" ·)).toArray ++
    (if md.keywords.isEmpty then #[] else #[metaTag "citation_keywords" ("; ".intercalate md.keywords)]) ++
    (url.map (metaTag "citation_abstract_html_url" ·)).toArray ++
    #[prop "og:type" "article", prop "og:title" title] ++
    (description.map (prop "og:description" ·)).toArray ++
    (url.map (prop "og:url" ·)).toArray ++
    authors.toArray.map (fun a => prop "article:author" a.displayName)
