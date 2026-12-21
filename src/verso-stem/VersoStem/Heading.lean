/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Output.Html
public import MultiVerso
public import VersoStem.Traverse
public import VersoStem.Sections
public import VersoStem.AnyStem
public import Verso.Doc.Html

set_option doc.verso true

open Lean (Name)
open Verso.Output
open Verso.Multi
open Verso.Genre (AnyStem)

namespace Verso.Stem

open Html in
/--
Creates a permalink widget for the object with the given ID, with {name}`href` building the link's
URL and {name}`label` as its accessible label.
-/
def permalinkWidget (href : PermalinkTarget → Option String) (id : InternalId)
    (st : TraverseState) (label : Option String) (inline : Bool) : Html := Id.run do
  let mut candidates := #[]
  for (dom, {objectsById, ..}) in st.domains do
    if let some canonicalNames := objectsById[id]? then
      for n in canonicalNames do
        candidates := candidates.push (dom, n)
  if h : candidates.size = 0 then .empty
  else
    -- If there's multiple, select one arbitrarily.
    let (domain, canonicalName) := candidates[0]
    let htmlId := st.externalTags[id]? |>.map (·.htmlId)
    let some url := href { id, domain, canonicalName, htmlId } | .empty
    let classes := "permalink-widget " ++ if inline then "inline" else "block"
    let label := label.getD s!"Permalink to {canonicalName}"
    html%{<span class={classes}>
        <a href={url} title={label} aria-label={label}>🔗</a>
      </span>
    }

/--
Creates a permalink widget for sharing links to content.

The traversal context's {name}`TraverseContext.permalinkHref` turns the object's domain and
canonical name into the link's URL, so the link fits the genre that renders the document. When the
object has no canonical name, or there is no URL for it, the result is empty. If the object has
multiple names, or has names in multiple domains, then one of them is selected arbitrarily.

The link's accessible label defaults to {lit}`Permalink to` followed by the canonical name.

The returned HTML should be included within the HTML that represents the object, rather than
adjacent to it.
-/
public def permalink [Monad m] (id : InternalId) (label : Option String := none)
    (inline : Bool := true) : Doc.Html.HtmlT AnyStem m Html := do
  let ctxt : TraverseContext ← Doc.Html.HtmlT.context
  let st : TraverseState ← Doc.Html.HtmlT.state
  return permalinkWidget ctxt.permalinkHref id st label inline

/--
The stylesheet for permalink widgets.

An inline widget appears beside its heading while the reader hovers over the heading. A block
widget sits at the top right of its block, offset by {lit}`--verso--permalink-block-right`, which
defaults to {lit}`0`. Up to 700px, a block widget stays inside its block and is always visible.
-/
public def permalinkCss : String := r#"
/******** Permalink widgets ********/

.permalink-widget.inline {
    opacity: 0;
    text-decoration: none;
    font-size: 50%;
    vertical-align: 10%;
    margin-left: 0.5rem;
    width: 0;
    position: relative;
}

.permalink-widget.inline > a {
    position: absolute;
    bottom: 0;
    left: 0;
}

:hover > .permalink-widget.inline {
    opacity: 1;
}

:has(> .permalink-widget.block) {
    position: relative;
}

:hover > .permalink-widget.block {
    opacity: 1;
}

.permalink-widget.block {
    position: absolute;
    right: var(--verso--permalink-block-right, 0);
    top: 0;
    opacity: 0.1;
    transition: opacity 0.5s;
}

/* On narrow screens, float the widget over the block instead of
   putting it in the margin to avoid horizontal scrolling. */
@media screen and (width <= 700px) {
    .permalink-widget.block {
        right: 0;
        opacity: 1;
    }
}

.permalink-widget > a {
    /* Don't show the colors here */
    color: transparent;
    text-shadow: 0 0 0 gray;
    text-decoration: none;
}

.permalink-widget > a:hover {
    text-decoration: none;
}
"#

/--
Renders the section number of the current part, followed by a non-breaking space, in a
{lit}`span` with the class {lit}`section-number`.
-/
public def sectionHtml (ctxt : TraverseContext) : Html :=
  match sectionString ctxt with
  | none => .empty
   -- Non-breaking space because section numbers shouldn't end up on a line alone
  | some s => .element "span" #[("class", "section-number")] (.text (s ++ " "))

/-- A section heading: its level, the value of its {lit}`id` attribute, and its contents. -/
public structure Heading where
  /-- The HTML heading level. -/
  level : Nat
  /-- The value of the heading's {lit}`id` attribute, when one was registered. -/
  htmlId : Option Slug
  /-- The heading contents, including any section number and permalink widget. -/
  content : Html

/--
Renders the heading element, with its {lit}`id` attribute when it has one.

Levels beyond six, which have no HTML element, are a {lit}`div` with {lit}`role="heading"` and an
{lit}`aria-level` attribute.
-/
public def Heading.toHtml (heading : Heading) : Html :=
  let attrs := heading.htmlId.map (fun id => #[("id", id.toString)]) |>.getD #[]
  if heading.level ≤ 6 then
    .element s!"h{heading.level}" attrs heading.content
  else
    .element "div" (attrs ++ #[("role", "heading"), ("aria-level", toString heading.level)])
      heading.content

/--
Constructs a section heading with its registered {lit}`id` attribute, section number, and
permalink.

The context is the section's own context, and its {name}`TraverseContext.permalinkHref` builds the
permalink's URL. The permalink's label is {lit}`Permalink to this section`, because the heading
already gives the section's number and title. The optional parameters {name}`showNumber` and
{name}`showPermalink` control the display of the section number and permalink widget, respectively.
-/
public def partHeading (state : TraverseState) (ctxt : TraverseContext) (id : Option InternalId)
    (level : Nat) (title : Html) (showNumber : Bool := true) (showPermalink : Bool := true) :
    Heading :=
  let numberHtml := if showNumber then sectionHtml ctxt else .empty
  let label := some "Permalink to this section"
  let permalinkHtml :=
    if showPermalink then
      id.map (permalinkWidget ctxt.permalinkHref · state label true) |>.getD .empty
    else .empty
  { level,
    htmlId := id.bind (fun id => state.externalTags[id]?) |>.map (·.htmlId),
    content := numberHtml ++ title ++ permalinkHtml }
