/-
Copyright (c) 2024-2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Extension
public import VersoStem.InlineLean.Scopes
public meta import VersoStem.InlineLean.Scopes
public import VersoIlluminate
public meta import VersoIlluminate
public meta import Verso.Doc.Elab.Monad
public import VersoStem.Length
public meta import VersoStem.LengthSyntax

public section

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Output
open Verso.Doc.Html (HtmlT)
open Verso.Illuminate (elabAndStoreDiagram)
open Verso.Stem.InlineLean.Scopes (runWithOpenDecls runWithVariables)

namespace Verso.Stem

/--
How a diagram's width is specified for HTML output. The three arms make the
otherwise-mutually-exclusive `cssWidth` and `cssScale` author arguments structurally exclusive.
-/
inductive CssWidth where
  /-- Neither `cssWidth` nor `cssScale` was supplied; HTML output uses `100%`. -/
  | full
  /-- The author supplied `cssWidth := "<length>"`; the CSS length string is used verbatim. -/
  | width (length : String)
  /--
  The author supplied `cssScale := <factor>`; the factor is multiplied by the diagram's natural
  viewBox width and emitted as an `em` value. Useful for keeping line widths consistent across
  several diagrams.
  -/
  | scale (factor : Float)
deriving Quote

/--
Author-facing configuration for the `diagram` code block.

* `cssWidth` — the HTML width, populated by either the `cssWidth` or `cssScale` author
  argument. The two are structurally exclusive via the `CssWidth` inductive; omitting both
  yields `CssWidth.full`.
* `texWidth` — the LaTeX width. Authors supply a valid LaTeX length such as `3.5em` or
  `\textwidth`. Defaults to `\textwidth` when omitted.
* `inline` — layout hint: when `true`, the diagram is being placed inside a composite container
  (e.g. the `row` directive) and the renderer omits standalone framing such as centering.
-/
structure DiagramConfig where
  cssWidth : CssWidth
  texWidth : Option String
  inline : Bool
  /-- The length of one diagram unit, as a term of type {name}`Length`. -/
  unit : Option (ArgParse.WithSyntax Term)
  /-- A description of the diagram for readers who can't see it, which is required. -/
  alt : Option String

open Verso.Stem.LengthSyntax in
/--
A length, given as the name of a definition of type {name}`Length` or as a length in a string, such
as {lit}`"1mm"`. The result is a term of type {name}`Length`.
-/
meta def namedOrStringLength : ValDesc DocElabM Term where
  description := "the name of a length or a length as a string, such as \"1mm\""
  signature := { ident := true, string := true, num := false }
  get
    | .name x => do
      discard <| realizeGlobalConstNoOverloadWithInfo x
      pure x
    | .str s => do
      match ← parseLengthStrLit s with
      | some stx =>
        Verso.Doc.EmbeddedLeanSyntax.save stx
        pure (quote (← elabLength stx))
      | none => pure (quote (0 : Length))
    | other => throwError "Expected the name of a length or a length as a string, got {repr other}"

/-- Argument parser for `DiagramConfig`. -/
meta def DiagramConfig.parse : ArgParse DocElabM DiagramConfig :=
  DiagramConfig.mk <$>
    (CssWidth.width <$> .named' `cssWidth false <|>
      CssWidth.scale <$> .named `cssScale .float false <|>
      pure .full)
    <*> .named' `texWidth true
    <*> .flag `inline false
    <*> .named `unit (.withSyntax namedOrStringLength) true
    <*> .named `alt .string true

meta instance : FromArgs DiagramConfig DocElabM := ⟨DiagramConfig.parse⟩

/-- A rendered diagram, as it's saved in its block. -/
structure DiagramData where
  /-- The diagram as SVG. -/
  svg : String
  /-- The width in HTML, as a CSS length. -/
  cssWidth : String
  /-- The width in TeX, as a TeX length. -/
  texWidth : String
  /-- Whether the diagram is part of a larger layout, which leaves out standalone framing. -/
  inline : Bool
  /-- The diagram's inherent width, which replaces both of the other widths. -/
  width : Option Length
  /-- A description of the diagram for readers who can't see it. -/
  alt : String
deriving ToJson, FromJson

block_extension Block.diagram
    (svg : String) (cssWidth : String) (texWidth : String) (inline : Bool)
    (width : Option Length) (alt : String) where
  data := Lean.toJson { svg, cssWidth, texWidth, inline, width, alt : DiagramData }
  extraCss := [
    r#"
.diagram svg text[font-family="text"] {
  font-family: var(--verso-text-font-family);
}
.diagram svg text[font-family="monospace"] {
  font-family: var(--verso-code-font-family);
}
"#
  ]
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .ok (d : DiagramData) := Lean.fromJson? data
        | reportError "Expected a diagram's JSON" *> pure .empty
      let css := d.width.map (·.toCss) |>.getD d.cssWidth
      let style :=
        ";".intercalate <|
          s!"width: {css}" ::
          (if d.inline then ["display: inline-block"] else [])
      -- The text is the accessible name of the whole diagram, and its SVG is hidden from
      -- assistive technology.
      pure html%{
        <div class="diagram" style={style} role="img" aria-label={d.alt}>
          {Html.raw d.svg}
        </div>
      }
  usePackages := ["\\usepackage{svg}"]
  toTeX :=
    some <| fun _ _ _ data _ => do
      let .ok (d : DiagramData) := Lean.fromJson? data
        | reportError "Expected a diagram's JSON" *> pure .empty
      let tex := d.width.map (·.toTeX) |>.getD d.texWidth
      let filename ← modifyGet fun s =>
        let fn := extraFileName s.extraFiles s!"diagram-{d.svg.hash}" "svg" d.svg
        (fn, { s with extraFiles := s.extraFiles.insert fn d.svg })

      if d.inline then
        pure (.raw s!"\\includesvg[width={tex}]\{{filename}}")
      else
        pure (.raw s!"\\begin\{center}\\includesvg[width={tex}]\{{filename}}\\end\{center}\n")

open Verso.Illuminate in
/--
Renders an Illuminate diagram as a block of SVG, with an InfoView widget for interactive
preview.

The source of the code block is elaborated and evaluated as a term of type
`Illuminate.Diagram Illuminate.SVG`; the result is rendered to an SVG string and embedded in
the output. HTML output inlines the SVG; LaTeX output writes the SVG next to `main.tex` and
includes it via `\includesvg{...}`.

````
```diagram (alt := "A rectangle") (cssWidth := "20em") (texWidth := "20em")
Illuminate.Diagram.rect 30 20
```
````

The available arguments are:

* `alt := "<text>"` — a description of the diagram for readers who can't see it, which is
  required. In HTML, it's the diagram's accessible name.
* `cssWidth := "<length>"` — a CSS length used in HTML output.
* `cssScale := <number>` — instead of `cssWidth`, a scale factor multiplied by the diagram's
  natural viewBox width and emitted as an `em` value. Useful for keeping line widths
  consistent across multiple diagrams. Mutually exclusive with `cssWidth`.
* `texWidth := "<length>"` — a valid LaTeX length used in PDF output.
* `+inline` — layout hint that omits standalone framing when the diagram is being composed
  into a larger layout (e.g. inside the `row` directive).

If neither `cssWidth` nor `cssScale` is supplied, HTML output uses `100%`. If `texWidth` is
omitted, LaTeX output uses `\textwidth`.

**LaTeX build requirements.** The `\includesvg` macro needs the `svg` LaTeX package (added
automatically to the preamble), the `inkscape` binary, and `lualatex -shell-escape`. Without
those, the document compiles to HTML but the PDF build will fail when it reaches a diagram.
-/
@[code_block]
meta def diagram : CodeBlockExpanderOf DiagramConfig
  | cfg, str => do
    let some alt := cfg.alt
      | throwError "Diagrams need an `alt` argument that describes them for readers who can't see \
          them, such as `(alt := \"A circle and a rectangle\")`"
    let (svg, diagramWidth) ←
      elabAndStoreDiagram str
        (scope := fun act => runWithOpenDecls <| runWithVariables fun _ => act)
    let cssWidth : String :=
      match cfg.cssWidth with
      | .full => "100%"
      | .width w => w
      | .scale s => if diagramWidth > 0 then s!"{diagramWidth * s}em" else "100%"
    let width : Term ←
      match cfg.unit with
      | none => `(none)
      | some unit =>
        unless cfg.cssWidth matches .full && cfg.texWidth.isNone do
          throwErrorAt unit.syntax
            "A diagram with a unit can't also have `cssWidth`, `cssScale` or `texWidth`"
        -- The viewBox width, in diagram units, rounded to three decimal places.
        let units : Rat := mkRat (diagramWidth * 1000).round.toUInt64.toNat 1000
        `(some (($(quote units) : Rat) * ($(unit.val) : Length)))
    ``(Verso.Doc.Block.other
        (Block.diagram $(quote svg) $(quote cssWidth)
        $(quote <| cfg.texWidth.getD "\\textwidth") $(quote cfg.inline) $width $(quote alt))
        #[Verso.Doc.Block.code $(quote str.getVersoCodeBlock)])
