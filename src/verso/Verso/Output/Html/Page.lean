/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Html
public import Verso.Output.Html.ContentSecurityPolicy
import Verso.Output.Html.Hoist
import Verso.Output.Html.Nesting
import Verso.Output.Html.Relativize
public import MultiVerso.Path

set_option doc.verso true

namespace Verso.Output.Html

open Lean (Html)
open Verso.Multi (Path)

/--
Applies the final passes to a complete HTML page before it is written.

The passes run in the following order:
1. {name}`relativize` makes the URLs that start with {lit}`/` relative to the path of the page, if
   {name}`relativizeLinks` is a path. The empty path suits a page with a {lit}`<base>` element that
   refers to the root of the site.
2. {name}`Hoist.postprocess` moves hoisted content to its destination, if {name}`hoist` is
   {lean}`true`.
3. {name}`Verso.Output.Html.repairNesting` replaces incorrectly nested elements, if
   {name}`repairNesting` is {lean}`true`.
4. {name}`ContentSecurityPolicy.apply` inserts a content security policy, if
   {name}`contentSecurityPolicy` is a configuration. This pass returns an error if the page doesn't
   have a suitable {lit}`<head>`.
-/
public def finalizePage (contentSecurityPolicy : Option ContentSecurityPolicy.Config) (html : Html)
    (relativizeLinks : Option Path := none) (hoist : Bool := true) (repairNesting : Bool := true) :
    Except String Html := do
  let html := if let some path := relativizeLinks then relativize path html else html
  let html := if hoist then Hoist.postprocess html else html
  let html := if repairNesting then Verso.Output.Html.repairNesting html else html
  match contentSecurityPolicy with
  | some config => ContentSecurityPolicy.apply config html
  | none => pure html
