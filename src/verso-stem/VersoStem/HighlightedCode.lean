/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Output.Html.CodeBlock
import VersoStem.Extension
public import VersoStem.License
public import VersoStem.LicenseInfo.Licenses
public import VersoStem.Html.JsFile
public import Verso.Code.Highlighted.WebAssets

namespace Verso.Stem

open Verso.Code
open Verso.Code.Highlighted.WebAssets
open Verso.Stem

open Verso.Stem.Licenses

public class CanHighlightCode (α : Type) where
  addDependencies : α → α

/--
Add the necessary dependencies for showing Verso-highlighted Lean code in HTML and TeX
-/
public def withHighlighting [CanHighlightCode α] (blockOrInline : α) : α :=
  CanHighlightCode.addDependencies blockOrInline

public def popperJs : JsFile where
  filename := "popper.min.js"
  contents := Highlighted.WebAssets.popper
  sourceMap? := some {
    filename := "popper.min.js.map"
    contents := popper.map
  }

public def tippyJs : JsFile where
  filename := "tippy-bundle.umd.min.js"
  after := #[popperJs.filename]
  contents := tippy
  sourceMap? := some {
    filename := "tippy-bundle.umd.min.js.map"
    contents := tippy.map
  }

public def tippyCss : CssFile where
  filename := "tippy-border.css"
  contents := tippy.border.css

/--
The assets for highlighted Lean code and its hovers. They enable math rendering because docstring
hovers may include math.
-/
public def highlightAssets : HtmlAssets where
  features := {.math}
  extraCss := { CSS.mk highlightingStyle }
  extraJs := { JS.mk highlightingJs }
  extraJsFiles := .ofArray #[popperJs, tippyJs]
  extraCssFiles := .ofArray #[tippyCss]
  licenseInfo := { tippy.js, popper.js }

/-- The TeX packages that highlighted Lean code uses. -/
public def highlightTeXPackages : List String := [
  "\\usepackage{fancyvrb}",
  "\\usepackage{fvextra}",
  "\\usepackage{xcolor}",
  "\\usepackage[normalem]{ulem}"
]

/--
The TeX definitions that highlighted Lean code uses: verbatim environments for code and files, the
decorations for messages, and the environments for traces.
-/
public def highlightTeXPreamble : String := r##"\newcommand{\coloredwave}[2]{\textcolor{#1}{\uwave{\textcolor{black}{#2}}}}
\definecolor{errorColor}{HTML}{B91C1C}
\definecolor{infoColor}{HTML}{1E6BB8}
\definecolor{warningColor}{HTML}{D97706}
\newcommand{\errorDecorate}[1]{\coloredwave{errorColor}{#1}}
\newcommand{\infoDecorate}[1]{\coloredwave{infoColor}{#1}}
\newcommand{\warningDecorate}[1]{\coloredwave{warningColor}{#1}}
% Code sets this flag for documents that show characters differently in code.
\providecommand{\versocodetrue}{}
\DefineVerbatimEnvironment{LeanVerbatim}{Verbatim}
  {commandchars=\\\{\},fontsize=\small,breaklines=true,formatcom=\versocodetrue}
\DefineVerbatimEnvironment{FileVerbatim}{Verbatim}{commandchars=\\\{\},fontsize=\small,breaklines=true,frame=single,framesep=2mm,numbers=left,formatcom=\versocodetrue}
\CustomVerbatimCommand{\FileListingVerb}{Verb}
  {commandchars=\\\{\},fontsize=\small,frame=single,framesep=2mm, numbers=left,formatcom=\versocodetrue}

%%% Trace messages
\newlength{\traceindent}
\setlength{\traceindent}{1.5em}

\newcommand{\expandedIndicator}{\ifdefined\blacktriangledown$\blacktriangledown$\else$\bigtriangledown$\fi\hspace{2pt}}
\newcommand{\collapsedIndicator}{\ifdefined\blacktriangleright$\blacktriangleright$\else$\triangleright$\fi\hspace{2pt}}

\newenvironment{expandedtrace}[1]{%
  \par\noindent\expandedIndicator #1\par
  \advance\leftskip by \traceindent
}{%
}

\newenvironment{collapsedtrace}[1]{%
  \par\noindent\collapsedIndicator #1\par
  \advance\leftskip by \traceindent
}{%
}
%%% End Trace messages"##

public instance : CanHighlightCode BlockDescr where
  addDependencies b :=
    { b with
      toHtmlAssets := b.toHtmlAssets.combine highlightAssets
      usePackages := b.usePackages ++ highlightTeXPackages
      preamble := b.preamble ++ [highlightTeXPreamble] }

public instance : CanHighlightCode InlineDescr where
  addDependencies i :=
    { i with
      toHtmlAssets := i.toHtmlAssets.combine highlightAssets
      usePackages := i.usePackages ++ highlightTeXPackages
      preamble := i.preamble ++ [highlightTeXPreamble] }
