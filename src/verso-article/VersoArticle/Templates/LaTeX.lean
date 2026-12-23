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

/-- Options for the standard LaTeX article class. -/
structure LaTeXArticleOptions where
  /-- The engine that compiles the edition. -/
  engine : TeXEngine := .lualatex
  /-- The fonts, for XeLaTeX and LuaLaTeX. -/
  fonts : Fonts := .computerModern
deriving Repr, ToJson, FromJson

open Verso.Output.TeX in
/--
The argument of {lit}`\author`: the authors separated by {lit}`\and`, each followed by their notes
and by their affiliations on separate lines.
-/
def authorsToTeX (authors : List Author) : TeX :=
  .seq <| (authors.map author).intersperse \TeX{" " \and " "} |>.toArray
where
  author (a : Author) : TeX :=
    let affiliations := a.affiliation.map fun aff =>
      TeX.text (", ".intercalate (aff.department.toList ++ [aff.institution]))
    let notes := a.notes.map fun n => \TeX{\thanks{\Lean{n.text}}}
    .seq <| (\TeX{\Lean{a.displayName} \Lean{.seq notes.toArray}} :: affiliations).intersperse
      (.raw "\\\\ ") |>.toArray

open Verso.Output.TeX in
/--
A complete LaTeX document that uses the standard article class.

The preamble sets up the fonts and characters, loads the packages that Verso's TeX output uses, and
ends with the packages and preamble items that extensions request.
-/
def latexArticleDocument (engine : TeXEngine) (fontPreamble : String) (title authors date : TeX)
    (packages preambleItems : List String) (abstract : Option TeX) (body : Array TeX) : TeX := \TeX{
  \documentclass{"article"} "\n"
  \Lean{pdfLaTeXFonts engine ["\\usepackage{lmodern}"]}
  \Lean{.raw fontPreamble} "\n"
  \usepackage{"graphicx"} "\n"
  \usepackage{"fancyvrb"} "\n"
  \usepackage{"fvextra"} "\n"
  \usepackage{"hyperref"} "\n"
  \Lean{leanVerbDefinition}
  \Lean{.seq <| (packages ++ preambleItems).toArray.map (.raw <| · ++ "\n")}
  \title{\Lean{title}} "\n"
  \author{\Lean{authors}} "\n"
  \date{\Lean{date}} "\n"
  \begin{document}
    \maketitle "\n\n"
    \Lean{abstract.map (\TeX{\begin{abstract} \Lean{·} \end{abstract}}) |>.getD .empty}
    \Lean{.seq <| body.map (· ++ .paragraphBreak)}
  \end{document}
}

/-- Citations in this template use biblatex in author-year style, with a headed bibliography. -/
private def texCitations : Citation.Renderer where
  tex? := some (.biblatexStyle "authoryear" (heading := true))

/-- Writes an article as LaTeX for the standard article class. -/
@[article_template]
def Template.latexArticle : Template where
  build edition doc state outDir := do
    let options ← match fromJson? (α := LaTeXArticleOptions) edition.options with
      | .ok o => pure o
      | .error e => throw <| .userError s!"The LaTeX article options of `{edition.name}` are invalid: {e}"
    let md := doc.metadata.getD {}
    let tex ← renderArticleTeX doc state texCitations
    let date : TeX := md.date.map TeX.text |>.getD .empty
    let document fontPreamble := latexArticleDocument options.engine fontPreamble tex.title
      (authorsToTeX md.authors) date state.texPackages.toList state.texPreambleItems.toList
      tex.abstract (tex.body ++ tex.sections)
    let fonts ← fontSetup options.engine options.fonts (tex.typesetText (document ""))
    writeTeX outDir options.engine (document fonts.preamble) tex.extraFiles fonts.files tex.images
  citations _ := .ok texCitations
  bibliographySection _ := none

/--
An edition that uses the standard LaTeX article class.
-/
def Edition.latexArticle
    (name := "article") (label := "LaTeX article") (options : LaTeXArticleOptions := {})
    (captionPlacements : List (Name × CaptionPlacement) := []) (anonymous : Bool := false)
    : Edition where
  name
  label
  template := ``Template.latexArticle
  anonymous
  properties := .ofList [(`format, "TeX")]
  options := toJson options
  captionPlacements := captionPlacementsOfList captionPlacements
