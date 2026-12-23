/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.TeX

set_option doc.verso true

public section

open Lean (Name ToJson FromJson toJson fromJson?)
open Verso.Doc (Part)
open Verso.Stem
open Verso.Output (TeX)

namespace Verso.Genre.Article

/-- The formats of ACM's {lit}`acmart` document class, each with the name of its class option. -/
inductive AcmFormat where
  | manuscript
  | acmsmall
  | acmlarge
  | acmtog
  | sigconf
  | sigplan
  | acmengage
  | acmcp
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The {lit}`acmart` class option that selects the format. -/
def AcmFormat.classOption : AcmFormat → String
  | .manuscript => "manuscript"
  | .acmsmall => "acmsmall"
  | .acmlarge => "acmlarge"
  | .acmtog => "acmtog"
  | .sigconf => "sigconf"
  | .sigplan => "sigplan"
  | .acmengage => "acmengage"
  | .acmcp => "acmcp"

/-- How significant an ACM CCS concept is to an article. -/
inductive CcsSignificance where
  | low
  | medium
  | high
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The number that ACM uses for the significance: 100, 300 or 500. -/
def CcsSignificance.toNat : CcsSignificance → Nat
  | .low => 100
  | .medium => 300
  | .high => 500

/--
A concept from the ACM Computing Classification System that an article is about.

ACM's classification tool shows each concept's ID and path. A list of concepts can be defined once
and used in the options of several editions.
-/
structure CcsConcept where
  /-- The concept's ID, such as {lit}`10011007.10011006.10011008.10011009.10011012`. -/
  id : String
  /--
  The concept's path from the top of the classification, such as
  {lean}`["Software and its engineering", "Functional languages"]`.
  -/
  path : List String
  /-- How significant the concept is to the article. -/
  significance : CcsSignificance
deriving BEq, Repr, ToJson, FromJson

/-- The concept's description in ACM's notation, with {lit}`~` between the parts of its path. -/
def CcsConcept.description (c : CcsConcept) : String := "~".intercalate c.path

/-- The options of the {lit}`acmart` class. -/
structure AcmartOptions where
  /-- The ACM format. -/
  format : AcmFormat := .acmsmall
  /-- Whether to typeset the article for review, with line numbers. -/
  review : Bool := false
  /--
  Whether the article is anonymous.
  -/
  anonymous : Bool := false
  /-- Whether the article is formatted for reading on screen, with colored links. -/
  screen : Bool := false
  /-- Whether the article is the authors' version, with a note to that effect. -/
  authorVersion : Bool := false
  /--
  Whether the article isn't an ACM publication, so ACM's copyright and reference text are left out.
  This is the case for preprints, which are the default.
  -/
  nonacm : Bool := true
  /-- Whether every page shows the time of typesetting. -/
  timestamp : Bool := false
  /-- Whether the article is a draft for the authors, with a watermark and timestamps. -/
  authorDraft : Bool := false
  /-- Whether citations use the {lit}`natbib` package. -/
  natbib : Bool := true
  /-- Whether the class defines its theorem-like environments. -/
  acmthm : Bool := true
  /-- Whether the columns on the last page are balanced in two-column formats. -/
  balance : Bool := true
  /-- Whether the columns on the last page are balanced with the {lit}`pbalance` package. -/
  pbalance : Bool := false
  /-- Whether the article is typeset as a draft, with overfull lines marked. -/
  draft : Bool := false
  /-- The main font size, or {lean}`none` for the format's own size. -/
  fontSize : Option FontSize := none
  /-- The TeX engine used for builds. -/
  engine : TeXEngine := .lualatex
  /-- The fonts, for XeLaTeX and LuaLaTeX. -/
  fonts : Fonts := .acmart
  /-- The ACM CCS concepts that the article is about. -/
  ccs : List CcsConcept := []
  /--
  Whether CCS concepts and keywords are required. They are required only in ACM publications that
  aren't for review.
  -/
  requireConcepts : Bool := true
deriving Repr, ToJson, FromJson

/-- A preprint, outside ACM's publications. These are the default options. -/
def AcmartOptions.preprint : AcmartOptions := {}

/-- A submission for review: anonymous, with line numbers. -/
def AcmartOptions.submission : AcmartOptions := { nonacm := false, review := true, anonymous := true }

/-- A revision for review, with line numbers and the authors shown. -/
def AcmartOptions.revision : AcmartOptions := { nonacm := false, review := true }

/-- The final version for ACM's publication. -/
def AcmartOptions.cameraReady : AcmartOptions := { nonacm := false }

/-- The authors' own copy of the final version, with a note that says so. -/
def AcmartOptions.authorCopy : AcmartOptions := { nonacm := false, authorVersion := true }

/-- Whether the options require CCS concepts and keywords. -/
def AcmartOptions.conceptsRequired (o : AcmartOptions) : Bool :=
  o.requireConcepts && !o.nonacm && !o.review

/-- The class options that select these settings, separated by commas. -/
def AcmartOptions.classOptions (o : AcmartOptions) : String :=
  ",".intercalate <| o.format.classOption :: ([
    (o.review, "review"),
    (o.anonymous, "anonymous"),
    (o.screen, "screen"),
    (o.authorVersion, "authorversion"),
    (o.nonacm, "nonacm"),
    (o.timestamp, "timestamp"),
    (o.authorDraft, "authordraft"),
    (!o.natbib, "natbib=false"),
    (!o.acmthm, "acmthm=false"),
    (!o.balance, "balance=false"),
    (o.pbalance, "pbalance"),
    (o.draft, "draft")
  ].filterMap fun (on, name) => if on then some name else none) ++
    o.fontSize.toList.map (·.classOption)

open Verso.Output.TeX in
/--
The {lit}`acmart` front matter for the authors: each author's name, followed by their notes,
affiliations, email address, and ORCID.
-/
def acmAuthorsToTeX (authors : List Author) : TeX :=
  .seq <| authors.toArray.map fun a => \TeX{
    \author{\Lean{a.displayName}} "\n"
    \Lean{.seq <| a.notes.toArray.map fun n => \TeX{\authornote{\Lean{n.text}} "\n"}}
    \Lean{.seq <| a.affiliation.toArray.map fun aff => \TeX{
      \affiliation{
        \institution{\Lean{aff.institution}}
        \Lean{aff.department.map (\TeX{\department{\Lean{·}}}) |>.getD .empty}
        \Lean{aff.address.map (\TeX{\streetaddress{\Lean{·}}}) |>.getD .empty}
        \Lean{aff.city.map (\TeX{\city{\Lean{·}}}) |>.getD .empty}
        \Lean{aff.country.map (\TeX{\country{\Lean{·}}}) |>.getD .empty}
      } "\n"}}
    \Lean{a.email.map (\TeX{\email{\Lean{·}} "\n"}) |>.getD .empty}
    \Lean{a.orcid.map (\TeX{\orcid{\Lean{·}} "\n"}) |>.getD .empty}
  }

/-- Escapes the characters that XML gives a meaning to. -/
private def xmlEscape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;"

open Verso.Output.TeX in
/--
The {lit}`acmart` markup for CCS concepts: the {lit}`CCSXML` block for ACM's metadata, followed by a
{lit}`\ccsdesc` for each concept.
-/
def ccsToTeX (concepts : List CcsConcept) : TeX :=
  if concepts.isEmpty then .empty else
  let xml := concepts.map fun c =>
    s!" <concept>\n  <concept_id>{xmlEscape c.id}</concept_id>\n  \
      <concept_desc>{xmlEscape c.description}</concept_desc>\n  \
      <concept_significance>{c.significance.toNat}</concept_significance>\n </concept>\n"
  let ccsxml := "\\begin{CCSXML}\n<ccs2012>\n" ++ String.join xml ++ "</ccs2012>\n\\end{CCSXML}\n"
  .seq <| #[TeX.raw ccsxml] ++ concepts.toArray.map fun c =>
    let desc : TeX := c.path.map TeX.text |>.intersperse (.raw "~")
    \TeX{\ccsdesc[\Lean{toString c.significance.toNat}]{\Lean{desc}} "\n"}

open Verso.Output.TeX in
/--
A complete LaTeX document that uses ACM's {lit}`acmart` class.

The front matter precedes {lit}`\maketitle`, as {lit}`acmart` requires.
-/
def acmartDocument (options : AcmartOptions) (fontPreamble : String) (md : PartMetadata)
    (packages preambleItems : List String) (tex : RenderedTeX) : TeX :=
  \TeX{
    \documentclass[\Lean{options.classOptions}]{"acmart"} "\n"
    \Lean{.raw fontPreamble} "\n"
    \usepackage{"fancyvrb"} "\n"
    \usepackage{"fvextra"} "\n"
    \Lean{leanVerbDefinition}
    \Lean{.seq <| (packages ++ preambleItems).toArray.map (.raw <| · ++ "\n")}
    \begin{document}
      \title{\Lean{tex.title}} "\n"
      \Lean{acmAuthorsToTeX md.authors}
      \Lean{tex.abstract.map (\TeX{\begin{abstract} \Lean{·} \end{abstract} "\n"}) |>.getD .empty}
      \Lean{ccsToTeX options.ccs}
      \Lean{if md.keywords.isEmpty then .empty else \TeX{\keywords{\Lean{", ".intercalate md.keywords}} "\n"}}
      \maketitle "\n\n"
      \Lean{.seq <| (tex.body ++ tex.sections).map (· ++ .paragraphBreak)}
    \end{document}
  }

/-- Describes each affiliation that has no country, because {lit}`acmart` requires one. -/
def acmAffiliationProblems (authors : List Author) : List String :=
  authors.flatMap fun a => a.affiliation.filterMap fun aff =>
    if aff.country.isNone then
      some s!"The affiliation “{aff.institution}” of the author “{a.displayName}” has no country, \
        which the acmart class requires."
    else none

/--
Describes the CCS concepts and keywords that are missing, when the options require them.
-/
def acmConceptProblems (options : AcmartOptions) (md : PartMetadata) : List String :=
  if !options.conceptsRequired then [] else
  let fix := "Add them, or set `requireConcepts := false` in the edition's options."
  (if options.ccs.isEmpty then
    [s!"The article has no ACM CCS concepts, which ACM requires in its publications. {fix}"]
  else []) ++
  (if md.keywords.isEmpty then
    [s!"The article has no keywords, which ACM requires in its publications. {fix}"]
  else [])

/--
How citations are rendered in an {lit}`acmart` edition.

With natbib, which is the class's default, the bibliography uses ACM's BibTeX style. Without it,
citations use biblatex with ACM's author-year style.
-/
def AcmartOptions.citations (o : AcmartOptions) : Citation.Renderer where
  tex? := some <|
    if o.natbib then
      .natbib "acmart with natbib" "ACM-Reference-Format"
        (hint := "Set `natbib := false` in the acmart options to cite with biblatex, which \
          supports full citations.")
    else .biblatexStyle "acmauthoryear" (heading := true)

/--
Writes an article as LaTeX for ACM's {lit}`acmart` class.

Front matter that {lit}`acmart` or ACM would reject, such as an affiliation without a country, stops
the build before anything is written, with a description of every problem.
-/
@[article_template]
def Template.acmart : Template where
  build edition doc state outDir := do
    let options ← match fromJson? (α := AcmartOptions) edition.options with
      | .ok o => pure o
      | .error e => throw <| .userError s!"The acmart options of `{edition.name}` are invalid: {e}"
    let md := doc.metadata.getD {}
    let problems := acmAffiliationProblems md.authors ++ acmConceptProblems options md
    unless problems.isEmpty do
      throw <| .userError ("\n".intercalate problems)
    let tex ← renderArticleTeX doc state options.citations
    let document fontPreamble := acmartDocument options fontPreamble md
      state.texPackages.toList state.texPreambleItems.toList tex
    let fonts ← fontSetup options.engine options.fonts (tex.typesetText (document ""))
    writeTeX outDir options.engine (document fonts.preamble) tex.extraFiles fonts.files tex.images
  citations edition :=
    (fromJson? (α := AcmartOptions) edition.options).map (·.citations) |>.mapError fun e =>
      s!"The acmart options of `{edition.name}` are invalid: {e}"
  bibliographySection _ := none

/--
An edition that uses ACM's {lit}`acmart` class.

The edition has the {lit}`anonymous` flag when the options make the article anonymous.
-/
def Edition.acmart
    (name := "acm") (label := "ACM version") (options : AcmartOptions := {})
    (captionPlacements : List (Name × CaptionPlacement) := [])
    : Edition where
  name
  label
  anonymous := options.anonymous
  properties := .ofList [(`format, "TeX")]
  template := ``Template.acmart
  options := toJson options
  captionPlacements := captionPlacementsOfList captionPlacements
