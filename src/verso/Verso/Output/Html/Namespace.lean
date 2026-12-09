/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

set_option doc.verso true

namespace Verso.Output.Html

/-- Finds the value of the first attribute with the given lowercase name. -/
public def attribute? (attrs : Array (String × String)) (name : String) : Option String :=
  attrs.find? (·.1.toLower == name) |>.map (·.2)

/-- The namespace in which a browser's parser creates an element. -/
public inductive Namespace where
  /-- The HTML namespace. -/
  | html
  /-- The SVG namespace. -/
  | svg
  /-- The MathML namespace. -/
  | math
deriving BEq

/--
The namespace of the children of an element with the lowercase tag {name}`tag` in the namespace
{name}`ns`.

The children of an HTML integration point or a MathML text integration point are parsed as HTML.
See [the standard](https://html.spec.whatwg.org/multipage/parsing.html#html-integration-point) for
more information.
-/
public def childNamespace (ns : Namespace) (tag : String) (attrs : Array (String × String)) :
    Namespace :=
  match ns, tag with
  | .html, "svg" => .svg
  | .html, "math" => .math
  | .html, _ => .html
  | .svg, "foreignobject" | .svg, "desc" | .svg, "title" => .html
  | .svg, _ => .svg
  | .math, "mi" | .math, "mo" | .math, "mn" | .math, "ms" | .math, "mtext" => .html
  | .math, "annotation-xml" =>
    match (attribute? attrs "encoding").map (·.toLower) with
    | some "text/html" | some "application/xhtml+xml" => .html
    | _ => .math
  | .math, _ => .math
