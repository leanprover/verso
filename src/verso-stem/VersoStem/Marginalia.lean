/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab.Monad
public import Verso.Code
public import VersoStem.Extension
public import Verso.Output.Html.Hoist
public import VersoStem.StemGenre
public meta import Verso.Doc.Elab.Inline
meta import Verso.Doc.Elab.InlineString
meta import MultiVerso.Slug

public section

namespace Verso.Stem

open Lean Elab
open Verso ArgParse Doc Elab Html Code Highlighted.WebAssets
open Verso.Output.Html
open SubVerso.Highlighting Highlighted
open Verso.Stem

/--
The stylesheet for margin notes and their numbers.

Up to 700px, a note is a popover that opens from its number. At wider widths, a note floats at the
right of the text column. The internal CSS variables {lit}`--verso--margin-note-width` and
{lit}`--verso--margin-note-margin` set its width and its margin shorthand. By default, the note
takes 40% of the text column and overlaps the text. A negative right margin moves it into the page
margin.

The genre's page stylesheet sets these properties for its layout. It also resets the counters
{lit}`margin-note-reference-counter` and {lit}`margin-note-body-counter` on an element that
contains all of the page's notes.
-/
def Marginalia.css := r#"
.marginalia-note {
  box-sizing: border-box;
  padding: 0.5rem;
  font-family: var(--verso-text-font-family);
  font-size: 1rem;
  font-weight: normal;
  font-style: normal;
  line-height: 1.45;
  color: var(--verso-text-color);
  text-align: left;
  white-space: normal;
}

/* Neutralize the user-agent popover box when the note is participating in document layout.
   The user agent makes popovers scroll containers, which would clip the number that ::before
   places to the left of the note. */
.marginalia-note[popover] {
  border: 0;
  background: transparent;
  color: inherit;
  box-shadow: none;
  overflow: visible;
}

/* Narrow viewport (e.g. phone) without popover support: the note spans the text column. The
   popover rules below take over where popovers are supported. */
@media screen and (width <= 700px) {
  .marginalia-note[popover] {
    position: static;
    float: left;
    clear: left;
    width: 90%;
    margin: 1rem 5%;
  }
}

/* Wider than a phone: the note floats at the right of the text column. Its width and margins
   come from the page stylesheet's custom properties. The defaults place it inside the text
   column, overlapping the content, and a negative right margin moves it into the page margin. */
@media screen and (width > 700px) {
  .marginalia-note[popover] {
    display: block;
    position: relative;
    inset: auto;
    float: right;
    clear: right;
    width: var(--verso--margin-note-width, 40%);
    margin: var(--verso--margin-note-margin, 1rem 0 1rem 10%);
  }

  /* The first note moved immediately before a barrier starts at the barrier's position. */
  .marginalia-note[data-verso-hoisted="before"]:not(.marginalia-note + .marginalia-note) {
    margin-top: 0;
  }
}

.marginalia-reference.marginalia-highlight, .marginalia-note.marginalia-highlight {
  background-color: var(--verso-selected-color, #def);
  border-radius: 0.2rem;
}

.marginalia-reference {
  counter-increment: margin-note-reference-counter;
}
.marginalia-note {
  counter-increment: margin-note-body-counter;
}
.marginalia-note::before {
  content: counter(margin-note-body-counter) ".";
  position: absolute;
  vertical-align: baseline;
  font-size: 0.9em;
  font-weight: bold;
  left: -3rem;
  width: 3rem;
  text-align: right;
}
.marginalia-marker::after {
  content: counter(margin-note-reference-counter);
  vertical-align: super;
  font-size: 0.7em;
  font-weight: bold;
  margin-right: 0.5em;
}

.marginalia-marker-mobile {
  display: none;
}

.marginalia-accessible-label {
  position: absolute;
  width: 1px;
  height: 1px;
  padding: 0;
  margin: -1px;
  overflow: hidden;
  clip: rect(0, 0, 0, 0);
  white-space: nowrap;
  border: 0;
}

@supports selector(:popover-open) {
  @media screen and (width <= 700px) {
    .marginalia-marker-desktop {
      display: none;
    }

    .marginalia-marker-mobile {
      display: inline;
      appearance: none;
      border: 0;
      padding: 0;
      color: inherit;
      background: transparent;
      font: inherit;
      cursor: pointer;
    }

    .marginalia-marker-mobile:focus-visible {
      outline: 2px solid currentColor;
      outline-offset: 2px;
    }

    .marginalia-note[popover] {
      position: fixed;
      float: none;
      inset: 50% auto auto 50%;
      width: calc(100vw - 2rem);
      max-width: min(32rem, calc(100vw - 2rem));
      max-height: calc(100vh - 2rem);
      margin: 0;
      transform: translate(-50%, -50%);
      overflow: auto;
      border: 1px solid currentColor;
      background: var(--verso-code-background-color, white);
      color: inherit;
      box-shadow: 0 0.5rem 2rem rgb(0 0 0 / 30%);
    }

    .marginalia-note[popover]::before {
      content: none;
    }

    .marginalia-note[popover]::backdrop {
      background: rgb(0 0 0 / 18%);
    }
  }
}
"#

def Marginalia.js := include_str "../../../static-web/marginalia.js"

open Verso.Output Html in
/--
Renders marginal content with desktop and mobile markers that refer to the note by {name}`id`, which
must be unique.

The note is hoistable up to {lean}`"margin"` barriers, and its markers are removed when marginal
content is suppressed. The note is itself a {lean}`"margin"` barrier, so a note inside it is placed
directly after it.
-/
def Marginalia.html (content : Html) (id : String) : Html :=
  let reference := Hoist.suppressible "margin" html%{
    <span class="marginalia-reference">
      <span class="marginalia-marker marginalia-marker-desktop" aria-details={id}>
        <span class="marginalia-accessible-label">Marginal note</span>
      </span>
      <button class="marginalia-marker marginalia-marker-mobile"
              type="button"
              aria-details={id}
              popovertarget={id}>
        <span class="marginalia-accessible-label">Show marginal note</span>
      </button>
    </span>
  }
  let note := Hoist.hoist "margin" <| Hoist.barrier "margin" (before := false) html%{
    <span class="marginalia-note" id={id} role="note" popover="auto">{content}</span>
  }
  reference ++ note

/-
This is a slight misnomer as it is not literally rendered as a margin
note, but rather a footnote. Nonetheless this code is here as it is
the TeX/PDF analogue of the marginal notes that we render in HTML for
bibliographic citations, and probably if there are other things that
we wish to render as marginal notes in HTML, arguably it makes more
stylistic sense to render them as footnotes in a fundamentally
paginated format.
-/
open Verso.Output TeX in
def Marginalia.TeX (content : TeX) : TeX :=
  \TeX{ \footnote{ \Lean{ content } } }

inline_extension Inline.margin (idSlug : String) where
  data := ToJson.toJson idSlug
  traverse id data _ := do
    let path ← (·.path) <$> read
    let hint := s!"--marginalia-{(FromJson.fromJson? data (α := String)).toOption.getD ""}"
    let _ ← externalTag id path hint
    pure none
  toTeX :=
  open Verso.Output.TeX in
  some <| fun goI _ _ content => do
    pure <| Marginalia.TeX (← content.mapM goI)
  extraCss := [Marginalia.css]
  extraJs := [Marginalia.js]
  toHtml :=
    open Verso.Output.Html Doc.Html.HtmlT in
    some <| fun goI id inl content  => do
      let some link := (← state).externalTags[id]?
        | panic! s!"Untagged marginalia with data {inl}"
      pure <| Marginalia.html (← content.mapM goI) link.htmlId.toString

namespace Marginalia
open Verso.Multi

/-- The number of characters from a note's text to use in its HTML `id` attribute. -/
meta def idSlugLength : Nat := 32

/--
Computes the text that seeds a margin note's HTML id from its plain-text preview: the sluggified
text, truncated to {name}`idSlugLength` characters, so that ids on a page with many notes stay
short and distinct.
-/
meta def idSlug (preview : String) : String :=
  preview.sluggify.toString.take idSlugLength |>.copy

end Marginalia

open Marginalia in
@[role]
meta def margin : RoleExpanderOf Unit
  | (), inlines => do
    let slug := idSlug <| inlineToString (← getEnv) <| mkNullNode inlines
    let content ← inlines.mapM elabInline
    ``(Doc.Inline.other (Inline.margin $(quote slug)) #[$content,*])

/--
Margin notes should be dropped from plain-text previews.
-/
@[inline_to_string Lean.Doc.Parser.Inline.role]
meta def margin.inline_to_string : InlineToString
  | _, stx => do
    let v ← Lean.Doc.RoleView.of ⟨stx⟩
    if v.name.getId ∈ [`margin, ``margin] then some "" else none

section
variable {g : Genre} [StemGenre g]

/-- Rewrites each footnote in some inline content into a margin note with the same contents. -/
partial def Marginalia.inlinesWithNotes (inlines : Array (Doc.Inline g)) : Array (Doc.Inline g) :=
  inlines.map fun
    | .footnote name content =>
      .other (StemGenre.ofInline (Inline.margin s!"footnote-{name}")) (inlinesWithNotes content)
    | .other i content => .other i (inlinesWithNotes content)
    | .emph content => .emph (inlinesWithNotes content)
    | .bold content => .bold (inlinesWithNotes content)
    | .link content url => .link (inlinesWithNotes content) url
    | .concat content => .concat (inlinesWithNotes content)
    | i => i

/-- Rewrites each footnote in some blocks into a margin note with the same contents. -/
partial def Marginalia.blocksWithNotes (blocks : Array (Doc.Block g)) : Array (Doc.Block g) :=
  blocks.map fun
    | .other b content => .other b (blocksWithNotes content)
    | .para content => .para (inlinesWithNotes content)
    | .ul items => .ul (items.map fun i => { i with contents := blocksWithNotes i.contents })
    | .ol start items => .ol start (items.map fun i => { i with contents := blocksWithNotes i.contents })
    | .dl items => .dl (items.map fun i => { term := inlinesWithNotes i.term, desc := blocksWithNotes i.desc })
    | .blockquote content => .blockquote (blocksWithNotes content)
    | .concat content => .concat (blocksWithNotes content)
    | b => b

/--
Rewrites every footnote in a document into a margin note with the same contents, including footnotes
in titles and inside other footnotes.

Each use of a footnote becomes a margin note of its own.
-/
partial def footnotesToMarginNotes (part : Part g) : Part g :=
  { part with
    title := Marginalia.inlinesWithNotes part.title
    content := Marginalia.blocksWithNotes part.content
    subParts := part.subParts.map footnotesToMarginNotes }

end
