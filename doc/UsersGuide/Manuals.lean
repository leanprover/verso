/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Lean.DocString.Syntax
import VersoManual
import VersoBlog

open Verso Genre Manual
open Verso.Stem

open InlineLean
open Verso.Doc

#doc (Manual) "Manuals and Books" =>
%%%
tag := "manual"
htmlSplit := .never
%%%

Verso's {name}`Manual` genre can be used to write reference manuals, textbooks, or other book-like documents.
It supports generating both HTML and PDFs via LaTeX, but the PDF support is relatively immature and untested compared to the HTML support.

{docstring Manual}

{docstring Manual.PartMetadata}

{docstring Manual.HtmlSplitMode}

The {name}`Manual` genre's block and inline element types are extensible.
In the document, they consist of instances of {name}`Manual.Block` and {name}`Manual.Inline`, respectively:

{docstring Manual.Block}

{docstring Manual.Inline}

The fields {name}`Block.name` and {name Stem.Inline.name}`Inline.name` are used to look up concrete implementations of traversal and output generation in run-time tables that contain descriptions:

{docstring Manual.BlockDescr}

{docstring Manual.InlineDescr}

Typically, the `inline_extension` and `block_extension` commands are used to simultaneously define an element and its descriptor, registering them for use by {name}`manualMain`.

:::paragraph
The type {name}`HtmlAssets` contains CSS and JavaScript code.
{name}`TraverseState`, {name}`Manual.BlockDescr`, and {name}`Manual.InlineDescr` all inherit from this structure.
During traversal, HTML assets are collected; they are all included in the final rendered document.

{docstring HtmlAssets}

Use {name}`HtmlAssets.combine` to combine multiple assets.

{docstring HtmlAssets.combine}

:::

# Content Security Policy
%%%
tag := "manual-content-security-policy"
%%%

The {ref "html-content-security-policy"}[content security policy] for manuals and tutorials is configured in {name}`HtmlConfig.contentSecurityPolicy`.
The scripts that it allows include those in {name}`HtmlAssets.extraJs`, {name}`HtmlAssets.extraJsFiles`, and `<script>` elements in {name}`HtmlConfig.extraHead`.
It also automatically allows scripts that are part of block and inline extensions, as configured through their {name}`HtmlAssets` fields.

# Tags and References
%%%
tag := "manual-tags"
%%%

The {name}`Manual` genre maintains a table of link targets for various namespaces, such as documented constants, documented syntax, technical terminology, and sections.
In this table, domain-specific names are mapped to their documentation location.
For items such as document sections that don't have a clear, unambiguous, globally-unique name, Verso requires such a name to be manually specified before it is in the table.
Extensions and parts for which names should be manually specified take a `tag` parameter.

:::paragraph
Specifying a tag has the following benefits:
 * The item is included in the quick-jump box and the index.
 * The tag can be used to construct permalinks that will continue to work even if the document is reorganized, so long as the tag is maintained.
 * The item can be linked to automatically from other documents.

Tags should be specified for all sections that the author considers to have a stable identity.
:::

:::paragraph
To refer to a tag, use the {name}`ref` role.
It takes the following parameters:
 * A mandatory _canonical name_, which is the tag assigned to some content.
  By default, this is expected to be a section tag; specifying alternative domains allows the cross reference to be resolved in some other namespace.
 * An optional named argument `domain`, which determines the namespace in which the canonical name is looked up. If no domain is provided, then `domain` defaults to section tags, but other kinds of content may add their cross-references to other namespaces.
 * An optional named argument `remote`, which causes the name to be looked up in data loaded from some other Verso document.
:::

:::paragraph
A {ref "manual-tags"}[reference to this very section] can be created using its tag `"manual-tags"`:
```
{ref "manual-tags"}[reference to this very section]
```
:::

# Paragraphs
%%%
tag := "paragraph-directive"
%%%

The {name}`paragraph` directive indicates that a sequence of blocks form a logical paragraph.
Verso's markup language shares one key limitation with Markdown and HTML: bulleted lists and code blocks cannot be contained within paragraphs.
However, there's no _a priori_ reason to reject this, and many real documents include lists in paragraphs.
When using the {name}`paragraph` directive, HTML output wraps the contents in a suitable element that causes their internal margins to be a bit smaller, and TeX output omits the blank line that would signal a paragraph break to TeX.

# Tables
%%%
tag := "table-directive"
%%%

The {name}`table` directive is used to implement tables.
Tables are written as bulleted list of bulleted lists; the outer lists are rows, and the inner lists are columns; each row must contain the same number of columns.

The flag `header` determines whether the first row should be considered as table data or as headers for the remaining rows.
The named parameter `align`, which may be {name TableConfig.Alignment.left}`left`, {name TableConfig.Alignment.center}`center`, or {name TableConfig.Alignment.right}`right`, determines the alignment of the table with respect to the surrounding text.

::::paragraph
This table maps $`n` to $`n!`:
```
:::table +header (align := center)
*
  * $`n`
  * $`n!`
*
  * 0
  * 1
*
  * 1
  * 1
*
  * 2
  * 2
*
  * 3
  * 6
*
  * 4
  * 24
:::
```

It is rendered as follows:
:::table +header (align := center)
*
  * $`n`
  * $`n!`
*
  * 0
  * 1
*
  * 1
  * 1
*
  * 2
  * 2
*
  * 3
  * 6
*
  * 4
  * 24
:::
::::

# Docstrings
%%%
tag := "docstrings"
%%%

Docstrings can be included using the `docstring` directive. For instance,

```
{docstring List.forM}
```

results in

{docstring List.forM}

When using the module system, docstrings from imported modules are not available by default when building from the command line.
To include these docstrings in a document, use `import all` to import them.

The {name}`docstring` command takes a positional parameter which is the documented name.
It also accepts the following optional named parameters:

: `allowMissing : Bool`

  If `true`, missing docstrings are a warning rather than an error.

: `hideFields : Bool`

  If `true`, fields or methods of structures or classes are not shown.

: `hideStructureConstructor : Bool`

  If `true`, constructors of structures or classes are not shown.

: `label : String`

  A label to show instead of the default.

::::paragraph
The {name}`tactic` directive and the {name}`optionDocs` command can be used to show documentation for tactics and compiler options, respectively.

```
:::tactic "induction"
:::
```

results in

:::tactic "induction"
:::

and

```
{optionDocs pp.deepTerms.threshold}
```

results in

{optionDocs pp.deepTerms.threshold}
::::


# Technical Terminology
%%%
shortTitle := "Glossary"
tag := "tech-terms"
%%%

The `deftech` role can be used to annotate the definition of a {tech}[technical term].
Elsewhere in the document, `tech` can be used to annotate a use site of a technical term.
A {deftech}_technical term_ is a term with a specific meaning that's used precisely, like this one.
References to technical terms are valid both before and after their definition sites.

{docstring deftech}

{docstring tech}


# Open-Source Licenses
%%%
tag := "oss-licenses"
%%%

To facilitate providing appropriate credit to the authors of open-source JavaScript, CSS, and HTML libraries used to render a Verso document, inline and block elements can specify the licenses of components that they include in their rendered output.
This is done using the {name HtmlAssets.licenseInfo}`licenseInfo` field that {name}`BlockDescr` and {name}`InlineDescr` inherit from {name}`HtmlAssets`.
The licenses of bundled features, such as the math renderer, are included whenever the feature is enabled, either by the configuration or by an element.
These contain a {name}`LicenseInfo`:

{docstring LicenseInfo}

The {name}`licenseInfo` command displays the licenses for all components that were included in the generated document:

{docstring licenseInfo}

# Diagrams
%%%
tag := "diagrams"
%%%

Diagrams can be defined using the `illuminate` library and added to documents using the {name}`diagram` code block.
*This library is experimental, and its API is subject to change.*

:::paragraph
For example, a diagram with a connected circle and rectangle can be rendered using the following code:
````
```diagram (alt := "A circle and a rectangle, joined by a curved line") (cssWidth := "50%") (texWidth := "0.5\\textwidth")
open Illuminate Diagram in
let c := circle 50 (name := `c)
let r := rect 80 90 (name := `r)
hsep 10 [c, r]
  |>.connectEdge
    { point := `c, angle := some (pi / 4), pull := 0.5 }
    { point := `r, angle := some (2 * pi / 3), pull := 1 }
```
````

It results in the following output:

```diagram (alt := "A circle and a rectangle, joined by a curved line") (cssWidth := "50%") (texWidth := "0.5\\textwidth")
open Illuminate Diagram in
let c := circle 50 (name := `c)
let r := rect 80 90 (name := `r)
hsep 10 [c, r]
  |>.connectEdge
    { point := `c, angle := some (pi / 4), pull := 0.5 }
    { point := `r, angle := some (2 * pi / 3), pull := 1 }
```
:::
:::paragraph
The {name}`diagram` code block accepts an `inline` flag that marks it for inline rendering in CSS. It also accepts the following named arguments:

: `cssWidth`

  A width in CSS format that is copied verbatim to the width of the output image in HTML.

: `cssScale`

  A scaling factor that relates the diagram's width to `em` in rendered HTML. Use this to have consistent sizing between multiple diagrams.

: `texWidth`

  The `width` parameter passed verbatim to `\includesvg` in TeX output.

: `unit`

  The length of one diagram unit, either as a length in a string constant (such as `"0.5mm"`) or as the name of a Lean definition of type {name}`Length`.
  The diagram's width is its width in diagram units multiplied by this length, in both HTML and TeX.
  Diagrams with the same unit are drawn at the same scale.
  Diagram with the `unit` option can't also use `cssWidth`, `cssScale` or `texWidth`.

:::

Building PDFs from LaTeX output relies on the `svg` LaTeX package, which calls Inkscape to convert each emitted SVG to PDF at build time.
This requires `inkscape` on the `PATH` as well as running `lualatex` with the `-shell-escape` flag.
This flag allows LaTeX to execute arbitrary commands during compilation.

# Citations
%%%
tag := "citations"
%%%

Manuals cite references in author-year form.
A reference is a {name Verso.Stem.Reference}`Reference`, which follows biblatex's data model.
References come from BibTeX databases or are written in Lean.

The `bibtex_database` command loads `.bib` files while its Lean module is elaborated:
```
bibtex_database "strings.bib" "refs.bib"
```
Each path is relative to the directory of the Lean file that contains the command.
The files of one command load together, in order, so `refs.bib` can use the `@string` definitions of `strings.bib`.
Each entry becomes a constant in the current namespace, named by its key, and every document that imports the module can cite it.
A key that is already the name of a constant is an error, and placing the command in a `namespace` block avoids such collisions.
Errors and warnings in a `.bib` file are reported at the file's name in the command, with the line and column in the file.

TeX in a field value becomes Unicode text and rich text, and the macros that the database's `@preamble` defines are expanded.
In fields that the reference model doesn't name, such as `abstract`, a TeX command that isn't understood is left out of the value, with a warning.
Fields that belong to the author's own tools, such as `file`, `keywords` and `annote`, are left out.

In other fields, a TeX command that isn't understood or a malformed value is an import error.
The entry is still defined, and the field keeps the part that is understood: its text without the commands.
The entry's docstring lists its import errors.
By default, the command gives one warning that lists such entries.
The option `onImportError` sets how the command reports them: `.silent` doesn't report them, `.warn` lists them in one warning, and `.error` gives an error for each field:
```
bibtex_database (onImportError := .error) "refs.bib"
```

Citing an entry that has import errors gives a warning when the document is elaborated and an error when output is generated.
The flag `+allowImportErrors` on a citation cites the parts of the entry that are understood instead, with a warning when output is generated, as in `{citep broken +allowImportErrors}[]`.
The warning at such a citation suggests adding the flag.
Both HTML and TeX output, including the database that goes out with the document, show only the understood parts.

Lake rebuilds the module when a `.bib` file changes if the library declares the file as an input:
```
input_file refs where
  text := true
  path := "MyBook/refs.bib"

lean_lib MyBook where
  needs := #[refs]
```

A reference that is written in Lean is an ordinary definition.
Names are strings that are split with BibTeX's rules, and rich text can use `inlines!`:
```
def lamport78 : Verso.Stem.Reference where
  type := .article
  author := "Lamport, Leslie"
  title := inlines!"Time, Clocks, and the _Ordering_ of Events in a Distributed System"
  journal := "Communications of the ACM"
  date := 1978
```
Each citation of a reference that is written in Lean warns about the fields that its entry type requires and that it lacks.

:::paragraph
Three roles cite works:

: {name}`citet`

  A textual citation, such as “Knuth (1984)”, written `{citet knuth84}[]`.

: {name}`citep`

  A parenthetical citation, such as “(Knuth, 1984)”, written `{citep knuth84}[]`.

: {name}`citehere`

  The full bibliography entry in the text, written `{citehere knuth84}[]`.
:::

A role takes one or more references, as identifiers or as strings.
A string stands for a name with one component, which suits keys such as `"DBLP:journals/cj/Knuth84"` that aren't identifiers.
A name that doesn't resolve is an error, and the editor offers the names of references that are close to it as code actions.
The named arguments `kind` and `index` point to a part of the work, as in `{citet knuth84 (kind := section) (index := 3)}[]`.
The kinds are `chapter`, `section`, `theorem`, `proposition`, `lemma`, `corollary`, `page`, `equation`, and `figure`.
The text in brackets is a note that follows the citation, as in `{citep knuth84}[for the original account]`.
An identifier can also name a value of the deprecated {name Bibliography.Citable}`Citable` type, which is converted to a reference.

A manual that cites works gets an unnumbered bibliography section after its main matter, before the first appendix and before any unnumbered parts at its end, such as an index.
The `bibliographyTitle` field of the configuration sets its heading, which is “References” by default.
In HTML, a citation shows the full entry in the margin and links to its entry in the bibliography, and each entry links back to the places that cite it.

In TeX, citations use `biblatex` with `biber`, and Verso writes the cited entries to `verso-works-cited.bib` next to `main.tex`.
Run `biber main` after the first `lualatex` run, and then run `lualatex` again.
