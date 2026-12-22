/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Basic
import Verso.Output.Html.Hoist

set_option doc.verso true

namespace Verso.Genre.Article

open Verso.Doc (Part)
open Verso.Stem
open Verso.Output Html
open Lean (Html)

/-- An entry in an HTML edition's table of contents. -/
public structure TocEntry where
  /-- The entry's text. -/
  title : Html
  /-- The {lit}`id` of the heading that the entry links to, if it has one. -/
  htmlId : Option String
  /-- The entries of the section's subsections. -/
  children : Array TocEntry

/--
Renders an entry as a list item, with at most {name}`depth` levels when {name}`depth` is set.
-/
public partial def TocEntry.html (depth : Option Nat) (entry : TocEntry) : Html :=
  let title := match entry.htmlId with
    | some id => .element "a" #[("href", "#" ++ id)] entry.title
    | none => .element "span" #[] entry.title
  let children :=
    if entry.children.isEmpty || depth == some 1 then .empty
    else .element "ol" #[] (.seq (entry.children.map (·.html (depth.map (· - 1)))))
  .element "li" #[] (title ++ children)

/--
Computes the table of contents entries for sections.

An entry's text is the section's short title when it has one, and its title rendered by
{name}`renderTitle` otherwise.
-/
public partial def tocEntries [Monad m] (state : TraverseState)
    (renderTitle : TraverseContext → Part Article → m Html) (ctxt : TraverseContext)
    (parts : Array (Part Article)) : m (Array TocEntry) :=
  parts.mapM fun part => do
    let ctxt := ctxt.inPart part
    let md : Option PartMetadata := part.metadata
    let title : Html ← match md.bind (·.shortTitle) with
      | some short => pure (.text short)
      | none => renderTitle ctxt part
    let htmlId := md.bind (·.id) |>.bind (state.externalTags[·]?) |>.map (·.htmlId.toString)
    let children ← tocEntries state renderTitle ctxt part.subParts
    return { title, htmlId, children : TocEntry }

/--
Renders the table of contents of an article's top-level sections.

Appendices are listed in a group with the label “Appendices” after the other sections, and the
entries in {name}`after` follow the group. When
{name}`depth` is set, the list shows that many levels of sections and has the attribute
{lit}`data-fixed-depth`. Margin notes in section titles are left out, and content in them that's
marked as suppressible navigation is replaced by its fallback.
-/
public def tocHtml (depth : Option Nat) (sections appendices : Array TocEntry)
    (after : Array TocEntry := #[]) : Html :=
  let appendixGroup :=
    if appendices.isEmpty then .empty
    else
      .element "li" #[("class", "appendices")] <|
        .element "span" #[("class", "toc-label")] (.text "Appendices") ++
        .element "ol" #[] (.seq (appendices.map (·.html depth)))
  let attrs := #[("class", "article-toc")] ++
    (depth.map (fun d => #[("data-fixed-depth", toString d)]) |>.getD #[])
  Hoist.suppress "navigation" <| Hoist.suppress "margin" <|
    .element "ol" attrs
      (.seq (sections.map (·.html depth)) ++ appendixGroup ++ .seq (after.map (·.html depth)))
