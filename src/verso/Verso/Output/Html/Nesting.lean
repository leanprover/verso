/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Html
import Verso.Output.Html.Namespace

set_option doc.verso true

namespace Verso.Output.Html

open Lean (Html)

namespace Nesting

/-- The position of an element, as far as it affects how a browser parses the element's start tag. -/
structure Context where
  /-- The namespace of an element at this position. -/
  elementNamespace : Namespace := .html
  /-- The lowercase tag of the parent element, if there is one. -/
  parent : Option String := none
  /-- Whether an HTML {lit}`a` element is open. -/
  inLink : Bool := false
  /-- Whether an HTML {lit}`button` element is open. -/
  inButton : Bool := false
  /-- Whether an HTML {lit}`p` element is open. -/
  inParagraph : Bool := false
  /--
  Whether an HTML {lit}`form` element is open. This is always {lean}`false` inside a
  {lit}`template`, where a browser's parser keeps nested forms. See
  [the standard](https://html.spec.whatwg.org/multipage/parsing.html#form-element-pointer) for more
  information.
  -/
  inForm : Bool := false
  /-- Whether an HTML {lit}`template` element is open. -/
  inTemplate : Bool := false

/--
The elements that end the scope of an open link.

A browser's parser keeps a link that is inside one of these elements, even when another link is
open around the element. See
[the standard](https://html.spec.whatwg.org/multipage/parsing.html#the-list-of-active-formatting-elements)
for more information.
-/
def endsLinkScope : String → Bool
  | "applet" | "object" | "marquee" | "template" | "td" | "th" | "caption" => true
  | _ => false

/--
The HTML elements that end the scope of an open button.

See [the standard](https://html.spec.whatwg.org/multipage/parsing.html#has-an-element-in-scope)
for more information.
-/
def endsButtonScope : String → Bool
  | "applet" | "caption" | "html" | "table" | "td" | "th" | "marquee" | "object" | "template" => true
  | _ => false

/--
The elements whose start tags close an open paragraph.

See [the standard](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inbody) for more
information.
-/
def closesParagraph : String → Bool
  | "address" | "article" | "aside" | "blockquote" | "center" | "details" | "dialog" | "dir"
  | "div" | "dl" | "fieldset" | "figcaption" | "figure" | "footer" | "header" | "hgroup" | "main"
  | "menu" | "nav" | "ol" | "p" | "search" | "section" | "summary" | "ul" | "h1" | "h2" | "h3"
  | "h4" | "h5" | "h6" | "pre" | "listing" | "form" | "li" | "dd" | "dt" | "plaintext" | "table"
  | "hr" | "xmp" => true
  | _ => false

/--
Whether a browser's parser moves or drops an element with the tag {name}`tag` because its parent
has the tag {name}`parent`.

This applies to the elements that belong at a particular place in a table: {lit}`caption`,
{lit}`colgroup`, {lit}`col`, {lit}`thead`, {lit}`tbody`, {lit}`tfoot`, {lit}`tr`, {lit}`td`, and
{lit}`th`. Each of them is kept directly inside a {lit}`template`.
-/
def isMisplacedInTable (tag parent : String) : Bool :=
  parent != "template" &&
  match tag with
  | "caption" | "colgroup" | "thead" | "tbody" | "tfoot" => parent != "table"
  | "col" => parent != "colgroup" && parent != "table"
  | "tr" =>
    match parent with
    | "table" | "thead" | "tbody" | "tfoot" => false
    | _ => true
  | "td" | "th" =>
    match parent with
    | "tr" | "table" | "thead" | "tbody" | "tfoot" => false
    | _ => true
  | _ => false

/--
The tag that replaces an HTML element with the lowercase tag {name}`tag` in the context
{name}`context`, if a browser's parser would restructure the tree at the element's start tag.
-/
def replacement? (context : Context) (tag : String) : Option String :=
  let misplacedInTable :=
    if let some parent := context.parent then isMisplacedInTable tag parent else false
  if misplacedInTable then some "span"
  else if tag == "a" && context.inLink then some "span"
  else if tag == "button" && context.inButton then some "span"
  else if context.inParagraph && closesParagraph tag then some "span"
  else if tag == "form" && context.inForm then some "div"
  else none

/-- The attributes that every HTML element accepts. -/
def isGlobalAttribute (name : String) : Bool :=
  name.startsWith "data-" || name.startsWith "aria-" || name.startsWith "on" ||
  match name with
  | "accesskey" | "autocapitalize" | "autocorrect" | "autofocus" | "class" | "contenteditable"
  | "dir" | "draggable" | "enterkeyhint" | "hidden" | "id" | "inert" | "inputmode" | "itemid"
  | "itemprop" | "itemref" | "itemscope" | "itemtype" | "lang" | "nonce" | "part" | "popover"
  | "role" | "slot" | "spellcheck" | "style" | "tabindex" | "title" | "translate"
  | "writingsuggestions" => true
  | _ => false

/--
The attributes of the element that replaces an element with the lowercase tag {name}`tag` and the
attributes {name}`attrs`.

The {lit}`data-verso-former` attribute records {name}`tag`. Global attributes stay as they are.
Every other attribute is renamed to {lit}`data-verso-former-TAG-ATTR`.
-/
def formerAttributes (tag : String) (attrs : Array (String × String)) : Array (String × String) :=
  #[("data-verso-former", tag)] ++ attrs.map fun (name, value) =>
    let lower := name.toLower
    if isGlobalAttribute lower then (name, value)
    else (s!"data-verso-former-{tag}-{lower}", value)

/-- The context of the children of an element that is emitted with the lowercase tag {name}`tag`. -/
def Context.enter (context : Context) (tag : String) (attrs : Array (String × String)) : Context :=
  let childrenNamespace := childNamespace context.elementNamespace tag attrs
  let children := { context with elementNamespace := childrenNamespace, parent := some tag }
  if context.elementNamespace == .html then
    let endsScope := endsButtonScope tag
    let inTemplate := tag == "template" || context.inTemplate
    { children with
      inTemplate
      inLink := tag == "a" || context.inLink && !endsLinkScope tag
      inButton := tag == "button" || context.inButton && !endsScope
      inParagraph := tag == "p" || context.inParagraph && !endsScope && tag != "button"
      inForm := !inTemplate && (tag == "form" || context.inForm) }
  -- An SVG or MathML element with HTML children ends the same scopes as `table` does.
  else if childrenNamespace == .html then { children with inButton := false, inParagraph := false }
  else children

end Nesting

open Nesting in
/--
Replaces each element that a browser's parser would move or drop because of its ancestors, so that
the parsed document has the same shape as {name}`html`.

A replaced element becomes a {lit}`span` or {lit}`div` that records its former tag and attributes.
The former tag is in {lit}`data-verso-former`, and former attributes are saved as
{lit}`data-verso-former-TAG-ATTR`.
-/
public def repairNesting (html : Html) : Html :=
  go {} html
where
  go (context : Context) : Html → Html
    | .seq contents => .seq (contents.map (go context))
    | .element tag attrs children =>
      let lower := tag.toLower
      let replaced := if context.elementNamespace == .html then replacement? context lower else none
      match replaced with
      | some newTag =>
        .element newTag (formerAttributes lower attrs) (go (context.enter newTag attrs) children)
      | none => .element tag attrs (go (context.enter lower attrs) children)
    | .text content => .text content
    | .raw content => .raw content
