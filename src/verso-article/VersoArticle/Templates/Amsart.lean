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

/-- A paper size that {lit}`amsart` offers. -/
inductive AmsPaperSize where
  | a4
  | letter
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Which pages the {lit}`amsart` layout is designed for. -/
inductive AmsSides where
  /-- Every page has the same layout. -/
  | oneSide
  /-- Left and right pages have mirrored layouts. -/
  | twoSide
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The number of text columns in {lit}`amsart`. -/
inductive AmsColumns where
  | one
  | two
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The side on which {lit}`amsart` places equation numbers. -/
inductive AmsEquationNumbers where
  | left
  | right
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The vertical placement of the number of a multi-line equation in {lit}`amsart`. -/
inductive AmsTagPlacement where
  /-- The number is centered vertically. -/
  | centered
  /-- The number is on the first or last line, on the side where it's placed. -/
  | topOrBottom
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/--
The options of the {lit}`amsart` class.

A field that is {lean}`none` leaves the setting at the class's default.
-/
structure AmsartOptions where
  /-- The paper size. -/
  paper : Option AmsPaperSize := none
  /-- Whether the page is in landscape orientation. -/
  landscape : Bool := false
  /-- The main font size. -/
  fontSize : Option FontSize := none
  /-- Whether the layout is one-sided or two-sided. -/
  sides : Option AmsSides := none
  /-- The number of text columns. -/
  columns : Option AmsColumns := none
  /-- The side on which equation numbers appear. -/
  equationNumbers : Option AmsEquationNumbers := none
  /-- The vertical placement of the numbers of multi-line equations. -/
  tagPlacement : Option AmsTagPlacement := none
  /-- Whether displayed equations are aligned on the left instead of centered. -/
  fleqn : Bool := false
  /-- Whether the article is typeset as a draft, with overfull lines marked. -/
  draft : Bool := false
  /-- Whether the title, authors and abstract are on a separate page. -/
  titlePage : Bool := false
  /-- Whether the class leaves out the {lit}`amsfonts` package. -/
  noAmsFonts : Bool := false
  /-- Whether the class leaves out the {lit}`amsmath` package. -/
  noMath : Bool := false
  /-- The engine that compiles the edition. -/
  engine : TeXEngine := .lualatex
  /-- The fonts, for XeLaTeX and LuaLaTeX. -/
  fonts : Fonts := .computerModern
deriving Repr, ToJson, FromJson

/-- The class options that select these settings, separated by commas. -/
def AmsartOptions.classOptions (o : AmsartOptions) : String :=
  ",".intercalate <|
    (o.paper.map fun | .a4 => "a4paper" | .letter => "letterpaper").toList ++
    (if o.landscape then ["landscape"] else []) ++
    (o.fontSize.map (·.classOption)).toList ++
    (o.sides.map fun | .oneSide => "oneside" | .twoSide => "twoside").toList ++
    (o.columns.map fun | .one => "onecolumn" | .two => "twocolumn").toList ++
    (o.equationNumbers.map fun | .left => "leqno" | .right => "reqno").toList ++
    (o.tagPlacement.map fun | .centered => "centertags" | .topOrBottom => "tbtags").toList ++
    ([(o.fleqn, "fleqn"), (o.draft, "draft"), (o.titlePage, "titlepage"),
      (o.noAmsFonts, "noamsfonts"), (o.noMath, "nomath")].filterMap fun (on, name) =>
        if on then some name else none)

open Verso.Output.TeX in
/--
The {lit}`amsart` front matter for the authors: each author's name, followed by their notes,
addresses, email address, and web page.
-/
def amsAuthorsToTeX (authors : List Author) : TeX :=
  .seq <| authors.toArray.map fun a => \TeX{
    \author{\Lean{a.displayName}} "\n"
    \Lean{.seq <| a.notes.toArray.map fun n => \TeX{\thanks{\Lean{n.text}} "\n"}}
    \Lean{.seq <| a.affiliation.toArray.map fun aff =>
      \TeX{\address{\Lean{", ".intercalate aff.addressParts}} "\n"}}
    \Lean{a.email.map (\TeX{\email{\Lean{·}} "\n"}) |>.getD .empty}
    \Lean{a.url.map (\TeX{\urladdr{\Lean{·}} "\n"}) |>.getD .empty}
  }

open Verso.Output.TeX in
/--
A complete LaTeX document that uses the AMS {lit}`amsart` class.

The front matter and the abstract precede {lit}`\maketitle`, as {lit}`amsart` requires. The short
title, if there is one, is the running head.
-/
def amsartDocument (options : AmsartOptions) (fontPreamble : String) (md : PartMetadata)
    (packages preambleItems : List String) (tex : RenderedTeX) : TeX :=
  let classOptions := options.classOptions
  \TeX{
  \Lean{if classOptions.isEmpty then \TeX{\documentclass{"amsart"}}
    else \TeX{\documentclass[\Lean{classOptions}]{"amsart"}}} "\n"
  \Lean{pdfLaTeXFonts options.engine ["\\usepackage{lmodern}"]}
  \Lean{.raw fontPreamble} "\n"
  \usepackage{"graphicx"} "\n"
  \usepackage{"fancyvrb"} "\n"
  \usepackage{"fvextra"} "\n"
  \usepackage{"hyperref"} "\n"
  \Lean{leanVerbDefinition}
  \Lean{.seq <| (packages ++ preambleItems).toArray.map (.raw <| · ++ "\n")}
  \begin{document}
    \Lean{match md.shortTitle with
      | some short => \TeX{\title[\Lean{short}]{\Lean{tex.title}} "\n"}
      | none => \TeX{\title{\Lean{tex.title}} "\n"}}
    \Lean{amsAuthorsToTeX md.authors}
    \Lean{md.date.map (\TeX{\date{\Lean{·}} "\n"}) |>.getD .empty}
    \Lean{if md.keywords.isEmpty then .empty
      else \TeX{\keywords{\Lean{", ".intercalate md.keywords}} "\n"}}
    \Lean{tex.abstract.map (\TeX{\begin{abstract} \Lean{·} \end{abstract} "\n"}) |>.getD .empty}
    \maketitle "\n\n"
    \Lean{.seq <| (tex.body ++ tex.sections).map (· ++ .paragraphBreak)}
  \end{document}
}

/-- Citations in this template use biblatex in author-year style, with a headed bibliography. -/
private def texCitations : Citation.Renderer where
  tex? := some (.biblatexStyle "authoryear" (heading := true))

/-- Writes an article as LaTeX for the AMS {lit}`amsart` class. -/
@[article_template]
def Template.amsart : Template where
  build edition doc state outDir := do
    let options ← match fromJson? (α := AmsartOptions) edition.options with
      | .ok o => pure o
      | .error e => throw <| .userError s!"The amsart options of `{edition.name}` are invalid: {e}"
    let md := doc.metadata.getD {}
    let tex ← renderArticleTeX doc state texCitations
    let document fontPreamble := amsartDocument options fontPreamble md
      state.texPackages.toList state.texPreambleItems.toList tex
    let fonts ← fontSetup options.engine options.fonts (tex.typesetText (document ""))
    writeTeX outDir options.engine (document fonts.preamble) tex.extraFiles fonts.files tex.images
  citations _ := .ok texCitations
  bibliographySection _ := none

/--
An edition that uses the AMS {lit}`amsart` class.
-/
def Edition.amsart
    (name := "amsart") (label := "AMS version") (options : AmsartOptions := {})
    (captionPlacements : List (Name × CaptionPlacement) := []) (anonymous : Bool := false)
    : Edition where
  name
  label
  template := ``Template.amsart
  anonymous
  properties := .ofList [(`format, "TeX")]
  options := toJson options
  captionPlacements := captionPlacementsOfList captionPlacements
