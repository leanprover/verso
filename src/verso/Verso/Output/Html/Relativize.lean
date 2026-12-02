/-
Copyright (c) 2023-2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Output.Html
public import MultiVerso.Path

set_option doc.verso true

namespace Verso.Output.Html

open Lean (Html)
open Verso.Multi (Path)

/--
Rewrites the URLs in {name}`html` that start with {lit}`/` so that they are relative to
{name}`path`, the path of the page that contains {name}`html`.

The rewritten attributes are {lit}`href`, {lit}`src`, {lit}`data`, and {lit}`poster`. The
{lit}`base` element and elements with the {lit}`data-verso-remote` attribute are left as they are.
-/
public def relativize (path : Path) (html : Html) : Html :=
  html.rewritePostM (m := ReaderT Path Id)
    (fun | .element t a c => rwTag t a c | h => return h) |>.run path
where
  urlAttr (name : String) : Bool := name ∈ ["href", "src", "data", "poster"]
  rwAttr (attr : String × String) : ReaderT Path Id (String × String) := do
    if urlAttr attr.fst && "/".isPrefixOf attr.snd then
      let path := (← read)
      pure { attr with
        snd := path.relativize attr.snd
      }
    else
      pure attr
  rwTag (tag : String) (attrs : Array (String × String)) (content : Html) : ReaderT Path Id Html := do
    if tag == "base" then return .element tag attrs content
    -- Don't rewrite URLs that come from remote content. This attribute is inserted by the `ref`
    -- role when referring to remote content.
    if attrs.any (·.1 == "data-verso-remote") then return .element tag attrs content
    return .element tag (← attrs.mapM rwAttr) content
