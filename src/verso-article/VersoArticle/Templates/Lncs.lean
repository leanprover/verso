/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.TeX
import VersoUtil.Strings

set_option doc.verso true

public section

open Lean (Name ToJson FromJson toJson fromJson?)
open Verso.Doc (Part)
open Verso.Stem
open Verso.Output (TeX)
open Verso.Strings (intercalate)

namespace Verso.Genre.Article

/-- The options of the {lit}`llncs` class. -/
structure LncsOptions where
  /-- Whether pages have running heads with the short title and the authors' names. -/
  runningHeads : Bool := true
  /-- Whether all theorem-like environments share one counter. -/
  envCountSame : Bool := false
  /-- Whether theorem-like environments are numbered within sections. -/
  envCountSect : Bool := false
  /-- Whether the counters of theorem-like environments restart at each section. -/
  envCountReset : Bool := false
  /-- Whether citations use the author-year style. -/
  citeAuthorYear : Bool := false
  /-- Whether the bibliography uses LaTeX's standard commands instead of the class's own. -/
  oriBibl : Bool := false
  /-- Whether bibliography entries use the open format, with each part on its own line. -/
  openBib : Bool := false
  /-- Whether {lit}`\vec` keeps LaTeX's original definition instead of a bold vector. -/
  oriVec : Bool := false
  /-- The engine that compiles the edition. -/
  engine : TeXEngine := .lualatex
  /-- The fonts, for XeLaTeX and LuaLaTeX. -/
  fonts : Fonts := .computerModern
deriving Repr, ToJson, FromJson

/-- The class options that select these settings, separated by commas. -/
def LncsOptions.classOptions (o : LncsOptions) : String :=
  ",".intercalate <| [
    (o.runningHeads, "runningheads"),
    (o.envCountSame, "envcountsame"),
    (o.envCountSect, "envcountsect"),
    (o.envCountReset, "envcountreset"),
    (o.citeAuthorYear, "citeauthoryear"),
    (o.oriBibl, "oribibl"),
    (o.openBib, "openbib"),
    (o.oriVec, "orivec")
  ].filterMap fun (on, name) => if on then some name else none

/--
An author's name in the running author line.

A person with given and family names is written with the initials of the given names, followed by
the particle and family name that stay together, as in {lit}`J.-P. van Example`. Any other author is
written with their display name.
-/
def lncsRunningName (a : Author) : String :=
  match a.kind, a.name.parts with
  | .person _, some { given := some given, family := some family, nonDroppingParticle, .. } =>
    let initial (word : String.Slice) : String :=
      intercalate "-" <| (word.split '-').fold (init := #[]) fun initials part =>
        match part.front? with
        | some c => initials.push (c.toString ++ ".")
        | none => initials
    let initials :=
      (given.split ' ').fold (init := #[]) fun initials word =>
        if word.isEmpty then initials else initials.push (initial word)
    let lastName :=
      match nonDroppingParticle with
      | some particle => Author.Name.joinParticle particle family
      | none => family
    intercalate " " (initials.push lastName)
  | _, _ => a.displayName

/--
The running author line: the authors' abbreviated names joined by {lit}`and`, or the first author
followed by {lit}`et al.` when there are more than two.
-/
def lncsAuthorRunning (authors : List Author) : String :=
  match authors with
  | [a, b] => s!"{lncsRunningName a} and {lncsRunningName b}"
  | a :: _ :: _ :: _ => s!"{lncsRunningName a} et al."
  | as => " and ".intercalate (as.map lncsRunningName)

open Verso.Output.TeX in
/--
The argument of LNCS's {lit}`\author`: the authors separated by {lit}`\and`, each followed by the
numbers of their institutes, their ORCID, and their notes.
-/
def lncsAuthorsToTeX (institutes : Array Affiliation) (authors : List Author) : TeX :=
  .seq <| (authors.map author).intersperse \TeX{" " \and " "} |>.toArray
where
  author (a : Author) : TeX :=
    let numbers := a.affiliation.filterMap fun aff =>
      (institutes.idxOf? aff).map (toString <| · + 1)
    \TeX{
      \Lean{a.displayName}
      \Lean{if numbers.isEmpty then .empty else \TeX{\inst{\Lean{",".intercalate numbers}}}}
      \Lean{a.orcid.map (\TeX{\orcidID{\Lean{·}}}) |>.getD .empty}
      \Lean{.seq <| a.notes.toArray.map fun n => \TeX{\thanks{\Lean{n.text}}}}
    }

open Verso.Output.TeX in
/--
The argument of LNCS's {lit}`\institute`: the institutes separated by {lit}`\and`, each followed by
the email addresses of the authors whose first affiliation it is.
-/
def lncsInstitutesToTeX (institutes : Array Affiliation) (authors : List Author) : TeX :=
  .seq <| (institutes.toList.map institute).intersperse \TeX{" " \and " "} |>.toArray
where
  institute (aff : Affiliation) : TeX :=
    let emails := authors.filterMap fun a =>
      if a.affiliation.head? == some aff then a.email else none
    let address := ", ".intercalate aff.addressParts
    \TeX{
      \Lean{address}
      \Lean{if emails.isEmpty then .empty
        else \TeX{\Lean{.raw "\\\\ "} \email{\Lean{", ".intercalate emails}}}}
    }

open Verso.Output.TeX in
/-- LNCS's {lit}`\keywords`, with the keywords separated by {lit}`\and`, if there are any. -/
def lncsKeywords (keywords : List String) : TeX :=
  if keywords.isEmpty then .empty
  else
    let separated := (keywords.map TeX.text).intersperse \TeX{" " \and " "}
    \TeX{\keywords{\Lean{.seq separated.toArray}} "\n"}

/--
Restores {lit}`llncs`'s caption style if the {lit}`caption` package is loaded, as it is for
subfigures. The package doesn't know the class, so it would otherwise use its own style.
-/
def lncsCaptionStyle : String :=
  "\\makeatletter\n\
    \\@ifpackageloaded{caption}{\\captionsetup{font=small,labelfont=bf,labelsep=period}}{}\n\
    \\makeatother\n"

open Verso.Output.TeX in
/--
A complete LaTeX document that uses Springer's {lit}`llncs` class.

The keywords follow the abstract, inside its environment.

The short title, if there is one, is the running title.
-/
def lncsDocument (options : LncsOptions) (fontPreamble : String) (md : PartMetadata)
    (packages preambleItems : List String) (tex : RenderedTeX) : TeX :=
  let institutes := distinctAffiliations md.authors
  let classOptions := options.classOptions
  \TeX{
    \Lean{if classOptions.isEmpty then \TeX{\documentclass{"llncs"}}
      else \TeX{\documentclass[\Lean{classOptions}]{"llncs"}}} "\n"
    \Lean{pdfLaTeXFonts options.engine []}
    \Lean{.raw fontPreamble} "\n"
    \usepackage{"graphicx"} "\n"
    \usepackage{"fancyvrb"} "\n"
    \usepackage{"fvextra"} "\n"
    \usepackage{"hyperref"} "\n"
    \Lean{leanVerbDefinition}
    \Lean{.seq <| (packages ++ preambleItems).toArray.map (.raw <| · ++ "\n")}
    \Lean{.raw lncsCaptionStyle}
    \begin{document}
      \title{\Lean{tex.title}} "\n"
      \Lean{md.shortTitle.map (\TeX{\titlerunning{\Lean{·}} "\n"}) |>.getD .empty}
      \author{\Lean{lncsAuthorsToTeX institutes md.authors}} "\n"
      \authorrunning{\Lean{lncsAuthorRunning md.authors}} "\n"
      \Lean{if institutes.isEmpty then .empty
        else \TeX{\institute{\Lean{lncsInstitutesToTeX institutes md.authors}} "\n"}}
      \maketitle "\n\n"
      \Lean{match tex.abstract, lncsKeywords md.keywords with
        | some abstract, keywords =>
          \TeX{\begin{abstract} \Lean{abstract} \Lean{keywords} \end{abstract} "\n"}
        | none, keywords => keywords}
      \Lean{.seq <| (tex.body ++ tex.sections).map (· ++ .paragraphBreak)}
    \end{document}
  }

/--
How citations are rendered in an {lit}`llncs` edition.

Citations are numbered with Springer's BibTeX style {lit}`splncs04`, as Springer's instructions ask.
With {lit}`citeAuthorYear`, every citation is an error. Springer's author-year mode labels each
bibliography entry with its year and expects the authors' names in the text to be typed by hand, and
Springer distributes no BibTeX style that writes such entries.
-/
def LncsOptions.citations (o : LncsOptions) : Citation.Renderer where
  tex? := some <|
    if o.citeAuthorYear then
      { name := "llncs with author-year citations"
        cite _ _ _ _ := .error "llncs with `citeAuthorYear` can't cite references from Verso. \
          Remove `citeAuthorYear` from the LNCS options to cite with numbers in Springer's style."
        bibliography := .raw "" }
    else
      .numbered "llncs" "splncs04"

/--
Writes an article as LaTeX for Springer's {lit}`llncs` class.

LNCS shows email addresses under institutes. An author who has an email address but no affiliation
produces a warning, because the address isn't shown.
-/
@[article_template]
def Template.lncs : Template where
  build edition doc state outDir := do
    let options ← match fromJson? (α := LncsOptions) edition.options with
      | .ok o => pure o
      | .error e => throw <| .userError s!"The LNCS options of `{edition.name}` are invalid: {e}"
    let md := doc.metadata.getD {}
    for a in md.authors do
      if a.email.isSome && a.affiliation.isEmpty then
        reportWarning s!"The author “{a.displayName}” has an email address but no affiliation, \
          so LNCS can't show the address."
    let tex ← renderArticleTeX doc state options.citations
    let document fontPreamble := lncsDocument options fontPreamble md
      state.texPackages.toList state.texPreambleItems.toList tex
    let fonts ← fontSetup options.engine options.fonts (tex.typesetText (document ""))
    writeTeX outDir options.engine (document fonts.preamble) tex.extraFiles fonts.files tex.images
  citations edition :=
    (fromJson? (α := LncsOptions) edition.options).map (·.citations) |>.mapError fun e =>
      s!"The LNCS options of `{edition.name}` are invalid: {e}"
  bibliographySection _ := none

/--
An edition that uses Springer's {lit}`llncs` class, for Lecture Notes in Computer Science.
-/
def Edition.lncs
    (name := "lncs") (label := "LNCS version") (options : LncsOptions := {})
    (captionPlacements : List (Name × CaptionPlacement) := []) (anonymous : Bool := false)
    : Edition where
  name
  label
  template := ``Template.lncs
  anonymous
  properties := .ofList [(`format, "TeX")]
  options := toJson options
  captionPlacements := captionPlacementsOfList captionPlacements
