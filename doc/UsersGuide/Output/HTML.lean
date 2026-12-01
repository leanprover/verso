/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Lean.DocString.Syntax
import VersoManual
import VersoBlog
import Verso.Output.Html.Nesting
import Verso.Output.Html.Page

open Verso Genre Manual

open Verso.Genre.Blog (Page Post)

open InlineLean
open Verso.Doc

open Verso.Output
open Lean (Html)

open Verso.Code

#doc (Manual) "HTML" =>
%%%
tag := "output-html"
%%%

While most users of Verso don't need to worry about the specific details of the HTML that it produces, authors of new {tech}[genres] or of substantial extensions to existing genres may need to produce custom HTML.
Verso's HTML output follows a number of conventions and uses built-in libraries and features.

Lean's {name}`Html` type represents HTML documents.

{docstring Html}

{docstring Html.empty}

{docstring Html.ofArray}

{docstring Html.ofList}

{docstring Html.append}

{docstring Html.rewritePostM}

{docstring Html.render}


HTML documents are typically produced using an embedded DSL, accessible via the `html%{…}` literal syntax.
For example, this definition creates a `<ul>` list:
```lean -keep (name := htmllist)
def mkList (xs : List Html) : Html :=
  html%{<ul>{ xs.map fun x => html%{<li>{x}</li>} }</ul>}

#eval mkList ["A", html%{<emph>B</emph>}, "C"]
  |>.render
  |> IO.println
```

```leanOutput htmllist
<ul><li>A</li><li><emph>B</emph></li><li>C</li></ul>
```

# Conventions
%%%
tag := "html-conventions"
%%%

:::paragraph
While Verso genres may generate whatever output is necessary, some aspects of the Verso infrastructure make assumptions about generated HTML.
In particular, Verso assumes that HTML follows these conventions:
* Each page contains a `<base>` tag that points at the site root, and all URLs are {ref "html-relative"}[relative] to the site root.
* Pages are served as directories that contain an `index.html` file, rather than as bare HTML files. In other words, instead of `page.html`, the page should be served as `page/index.html`. This affects the meaning of relative URLs.
:::

## CSS
%%%
tag := "html-conventions-css"
%%%
The names of CSS variables that are intended for customization begin with `--verso-`, with a single `-` before the variable's name.
Variables that are a part of the Verso implementation and are not intended to be directly customized use two `-` characters, and thus begin with `--verso--`.

The customizable variables and their default values are defined in `verso-vars.css`, which is included as the string constant {name}`Html.«verso-vars.css»`.
Each page should include this stylesheet.

{docstring Html.«verso-vars.css»}

## Lean Code in HTML
%%%
tag := "html-conventions-lean-code"
%%%

Lean code is rendered using a set of built-in CSS rules.
The colors and fonts that they use are controlled by CSS variables, documented in `verso-vars.css`.

Each category of token that can be highlighted supports customization of its color, font weight, font style, and font family.
Constants (such as `List` or `id`) are controlled by the `--verso-code-const-` family, keywords (such as `def` or `induction`) by the `--verso-code-keyword-` family, and local bindings (such as `x` in `let x := 5`) by the `--verso-code-var-` family.
For example, keywords are styled by `--verso-code-keyword-color`, `--verso-code-keyword-weight`, `--verso-code-keyword-style`, and `--verso-code-keyword-font-family`.

:::paragraph
Each message severity (info, warning, and error) has four sets of related styles, exemplified here for the `error` severity:

* the affected code itself, via `--verso-code-error-color`, `--verso-code-error-bg-color`, `--verso-code-error-hover-color`, and `--verso-code-error-hover-bg-color`, plus `--verso-error-indicator-color` for the wavy underline that marks the presence of a message,
* the text of the message, via `--verso-message-error-color`,
* the tooltip that displays the message, via `--verso-tooltip-error-color`, `--verso-tooltip-error-bg-color`, and `--verso-tooltip-error-border-color`, and
* the marker bar on output blocks, via `--verso-output-error-color`.
:::

For readability, message text is rendered in a single color.
Syntax highlighting of embedded Lean code is limited to typographic properties such as weight.

Tooltips share a generic palette (`--verso-tooltip-color`, `--verso-tooltip-bg-color`, `--verso-tooltip-border-color`, and `--verso-tooltip-separator-color`) that the severity-specific tooltip colors default to.
Proof states are styled by the `--verso-tactic-state-` and `--verso-tactic-toggle-` variable families, and the hover highlight on interactive code by `--verso-code-hover-bg-color`.

Data intended for hovers is deduplicated while generating HTML.
The content of all hovers is saved in `-verso-docs.json` in the site root.
The `data-verso-hover` attribute stores the index of the hover information in this file.

:::paragraph
Rendering highlighted code requires supporting CSS and JavaScript on each page that contains it:

* {name}`highlightingStyle` contains the CSS rules that style highlighted code.
* {name}`highlightingJs` produces JavaScript code that displays hovers and highlights other occurrences of an identifier. By default, it obtains hover content using {name}`fetchDocsJson`.
* Hovers are displayed using the `tippy.js` and `popper.js` libraries. Copies of them are included as the string constants {name}`Highlighted.WebAssets.tippy` and {name}`Highlighted.WebAssets.popper`, with source maps {name}`Highlighted.WebAssets.tippy.map` and {name}`Highlighted.WebAssets.popper.map` and a stylesheet {name}`Highlighted.WebAssets.tippy.border.css`.
* Markdown in documentation shown in hovers is rendered to HTML when the site is built.
:::

{docstring highlightingStyle}

{docstring highlightingJs}

{docstring fetchDocsJson}

## Math
%%%
tag := "html-conventions-math"
%%%

TeX-style mathematical notation (written `` $`f(x)` `` or `` $$`f(x)` ``, and represented by the {name}`Inline.math` constructor) is rendered to a `<code>` element with the class `math`, together with the class `inline` or `display` according to the requested mode.
The element's text content is the TeX code, which is not processed while generating HTML.
For example, `` $`\frac{1}{2}` `` is represented in HTML as `<code class="math inline">\frac{1}{2}</code>`.

Math is typeset in the browser using the bundled KaTeX library.
When a page has loaded, the script in {name}`Html.math.js` renders every element with these classes.
Pages that contain mathematical notation should include this script together with KaTeX itself: its stylesheet ({name}`Html.katex.css`), its code ({name}`Html.katex.js`), and its fonts ({name}`Html.katexFonts`).
The stylesheet refers to the fonts by relative paths, so the file layout described in their docstrings should be preserved.
The helper function {name}`Html.writeKaTeX` writes all of these files to a directory with that layout and should be called by the code that writes a genre's HTML.

{docstring Html.katex.css}

{docstring Html.katex.js}

{docstring Html.katexFonts}

{docstring Html.math.js}

{docstring Html.writeKaTeX}

# Page Finalization
%%%
tag := "html-finalize"
%%%

Verso provides a number of general-purpose tools that assist genre authors in producing better HTML.
These tools are bundled in a general-purpose function called {name Verso.Output.Html.finalizePage}`finalizePage`, which authors of Verso genres should call on each page as the last step before writing it to a file.
It optionally makes the page's links relative to a path in the site, moves hoisted content such as marginal notes to its destination, repairs the nesting of the page's elements, and then applies the {ref "html-content-security-policy"}[content security policy].
Each of these passes can be disabled.

{docstring Verso.Output.Html.finalizePage}

## Relative Links
%%%
tag := "html-relative"
%%%

Verso's HTML utilities assume that URLs within the generated site are relative to the site root, and that a `<base>` tag in each page points at said root.
Addresses that start with `/` may need to be rewritten to relative addresses.

{docstring Verso.Output.Html.relativize}

## Element Nesting
%%%
tag := "html-nesting"
%%%

Browsers restructure some combinations of nested elements while they parse a page.
For example, a link inside a link becomes two adjacent links, and a list inside a paragraph ends the paragraph.
The resulting HTML has a structure that's different from the one generated by Verso.

To work around this, Verso provides {name Verso.Output.Html.repairNesting}`repairNesting`, which replaces each element that would be incorrectly interpreted with one that would not be (either a `<span>` or `<div>`, depending on context).
In the replacement element, the attribute `data-verso-former` contains the original tag.
Global attributes such as `class` and `id` stay on the replacement, and every other attribute is renamed with the prefix `data-verso-former-` and the original tag, so the `href` attribute of an inner `<a>` becomes `data-verso-former-a-href`.
Elements in SVG and MathML are left as they are, as is raw HTML.

{docstring Verso.Output.Html.repairNesting}

Authors of Verso genres should typically repair nesting through {name Verso.Output.Html.finalizePage}`finalizePage` rather than directly.

## Hoisting
%%%
tag := "html-hoisting"
%%%

It is sometimes easiest to _emit_ HTML content in a context where it cannot actually occur in the document.
For example, marginal notes may need to be outside of a containing box to function correctly, but the content that emits the note is logically contained in the box.
Verso provides tools to _hoist_ this content to a higher level so that it becomes a peer of its container.
The outer container up to which content should be hoisted is referred to as the _barrier_.
Both barriers and elements to be hoisted are marked with HTML attributes.
Once HTML is generated, the hoisting postprocessor ({name Verso.Output.Html.Hoist.postprocess}`Hoist.postprocess`) actually hoists content up to barriers, removing the marker attributes.

{docstring Verso.Output.Html.Hoist.postprocess}

Each barrier and hoisted element has a _kind_.
Content is only hoisted to barriers when their kinds match.
This allows multiple hoisting regimes to occur in the same document.
Verso's {name Verso.Genre.Manual}`Manual` genre uses the kind `"margin"` to hoist marginalia.

{docstring Verso.Output.Html.Hoist.barrier}

{docstring Verso.Output.Html.Hoist.noBarrier}

{docstring Verso.Output.Html.Hoist.hoist}

In some cases, the same content occurs multiple times.
For example, section headers appear both in the page and in the table of contents.
Hoistable content may be _suppressed_, which means that it is deleted during postprocessing instead of being hoisted.
This is used for tasks like removing marginal note markers from section headers in a table of contents while preserving them in the text.
Similarly, nodes may be marked _suppressible_, in which case they are removed from contexts in which their kind is suppressed but are not otherwise hoisted.

{docstring Verso.Output.Html.Hoist.suppress}

{docstring Verso.Output.Html.Hoist.suppressible}

Some use cases require special styling to be applied to hoisted content.
For example, Verso's manual genre does this to remove the top margin of the first marginal note that's hoisted before a barrier.
This styling can be applied using the `data-verso-hoisted` attribute.
The value of the attribute is given by {name Verso.Output.Html.Hoist.Direction.attrValue}`Direction.attrValue`.

{docstring Verso.Output.Html.Hoist.hoistedAttr}

{docstring Verso.Output.Html.Hoist.Direction}

{docstring Verso.Output.Html.Hoist.Direction.attrValue}

Authors of Verso genres should typically apply hoisting through {name Verso.Output.Html.finalizePage}`finalizePage` rather than directly.

## Content Security Policy
%%%
tag := "html-content-security-policy"
%%%

To reduce the risk of cross-site scripting vulnerabilities even for users who write their own document extensions, Verso applies a [content security policy](https://developer.mozilla.org/en-US/docs/Web/HTTP/Guides/CSP) by default to every HTML page it generates.
This policy restricts the set of scripts that can be executed in the page, which makes it much more difficult for a bad actor to take over the page by injecting HTML through a bug, such as an extension that doesn't escape its input.
In particular, an inline script runs only if its content is identical to an inline script in the HTML that Verso generated, and an external script runs only if it loads from the page's own origin or from an origin that is listed in the policy.
An injected `<script>` element that loads a file from one of these origins still runs, so the policy doesn't protect against an attacker who can place files on the site or on one of the origins allowed by the policy.

:::paragraph
This feature does not usually require configuration because Verso automatically ensures that the right scripts are allowed to run.
If configuration is needed, each genre has a means of specifying it, which is described in the appropriate section of this guide:
* {ref "manual-content-security-policy"}[manuals and tutorials]
* {ref "blog-content-security-policy"}[websites]
* {ref "literate-content-security-policy"}[literate programs]

Pages from `verso-html` always use the default policy.
:::

:::paragraph
Verso's content security policy `<meta>` tag restricts only scripts and the page's `<base>` URL.
Stylesheets, images, fonts, connections, frames, and objects are not restricted by the policy.
The script policy allows the following scripts:

* Those from the site's own [origin](https://developer.mozilla.org/en-US/docs/Glossary/Origin)
* Browser-processed inline scripts in the structured HTML, including classic scripts, modules, import maps, and speculation rules
* The origins of external scripts in the structured HTML
* Any additional configured script sources and trusted inline script bodies

The `'unsafe-eval'` and `'wasm-unsafe-eval'` keywords are controlled by the {name Verso.Output.Html.ContentSecurityPolicy.Config.allowEval}`allowEval` and {name Verso.Output.Html.ContentSecurityPolicy.Config.allowWebAssemblyCompilation}`allowWebAssemblyCompilation` flags in the configuration.
:::

Because the policy trusts the page's origin, scripts from other sites that share the same origin can run.
For example, two separate GitHub Pages sites that are under the same account share an origin.

Classic scripts that are marked `nomodule` provide fallbacks for browsers without JavaScript module support.
Verso includes the fallback in the page's policy so those browsers can run it.
If the fallback loads from a CDN, the policy allows scripts from that CDN even in browsers that skip the fallback.
Serving the fallback from the page's own origin avoids granting that permission to another host.

If a genre or user extensions generate content embedded in an `<iframe>`, care is required.
The generated policy restricts scripts in the Verso document.
A separate document loaded over HTTP or HTTPS in an iframe has its own policy, and scripts in a same-origin frame can normally access the parent document.
When embedding content you don't fully trust, serve it from a separate origin or use an iframe sandbox that prevents same-origin access.

:::paragraph
By default, browsers block the following and report each violation in the developer console:

* Inline `<script>` elements inside raw HTML strings as well as those that load scripts from origins that the policy does not permit
* Inline event handler attributes, such as `onclick`
* `javascript:` URLs
* Further scripts from origins that are not listed in the policy, but are loaded by a script that is allowed.

Verso doesn't warn about such scripts when it generates the site.
Data blocks and scripts inside inert content, such as ordinary `<template>` and `<noscript>` elements, are not included in the policy.
Scripts in a declarative shadow root are collected with the rest of the page.
Extensions can explicitly authorize an exact trusted inline script body with {name Verso.Output.Html.ContentSecurityPolicy.Config.extraInlineScripts}`extraInlineScripts`.
Scripts that load other scripts from remote hosts need those hosts to be listed in {name Verso.Output.Html.ContentSecurityPolicy.Config.extraScriptSources}`extraScriptSources`.
Event handlers can be attached with `addEventListener` in a script instead of using attributes like `onclick`.
:::

{docstring Verso.Output.Html.ContentSecurityPolicy.Config}

{docstring Verso.Output.Html.ContentSecurityPolicy.Source}

{docstring Verso.Output.Html.ContentSecurityPolicy.Scheme}

{docstring Verso.Output.Html.ContentSecurityPolicy.Host}

{docstring Verso.Output.Html.ContentSecurityPolicy.Host.ofString}

{docstring Verso.Output.Html.ContentSecurityPolicy.Port}

{docstring Verso.Output.Html.ContentSecurityPolicy.Port.ofInt}

## Policies in Genres
%%%
tag := "html-content-security-policy-genres"
%%%

Authors of Verso genres can enable content security policies for HTML content by calling {name Verso.Output.Html.finalizePage}`finalizePage` on each HTML page, which calls {name Verso.Output.Html.ContentSecurityPolicy.apply}`ContentSecurityPolicy.apply` as its final pass.
This should be the last step in the pipeline, immediately prior to writing the HTML to a file, after all scripts have been added.
{name Verso.Output.Html.ContentSecurityPolicy.apply}`ContentSecurityPolicy.apply` collects browser-processed inline scripts and adds their hashes to the set of allowed scripts.
It inserts the policy into the document's first `<head>` element, immediately after the first `<meta charset>` tag (if present).
If a plain `<meta charset="utf-8">` occurs later among the head's children, Verso moves it to the front so the policy cannot push the encoding declaration past the first 1024 bytes.
When enabled, it returns an error if it cannot locate that head. Custom templates should construct the document head as structured HTML.
If the {name Verso.Output.Html.ContentSecurityPolicy.Config.enabled}`enabled` flag in the configuration is not set, then the HTML is not modified.

Genre authors who need to examine or modify the policy before applying it should call {name Verso.Output.Html.ContentSecurityPolicy.collect}`ContentSecurityPolicy.collect` to collect the inline scripts in the page.
If Verso cannot determine the text of an inline SVG script, collection returns an error.
On success, the resulting {name Verso.Output.Html.ContentSecurityPolicy.Policy}`Policy` includes sources for the page's external scripts, the code of its inline scripts, and the provided configuration values.
Use {name Verso.Output.Html.ContentSecurityPolicy.Policy.render}`Policy.render` to construct a string that's suitable for the `<meta>` tag, in which inline scripts are allowed based on hashes of their source.

{docstring Verso.Output.Html.ContentSecurityPolicy.apply}

{docstring Verso.Output.Html.ContentSecurityPolicy.collect}

{docstring Verso.Output.Html.ContentSecurityPolicy.Policy}

{docstring Verso.Output.Html.ContentSecurityPolicy.Policy.render}
