/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Html

namespace Verso.Output.Html

private def escapeXml (text : String) (attributeValue := false) : String :=
  text.foldl (init := "") fun out c =>
    match c with
    | '&' => out ++ "&amp;"
    | '<' => out ++ "&lt;"
    | '>' => out ++ "&gt;"
    | '"' => if attributeValue then out ++ "&quot;" else out.push c
    | '\r' => out ++ "&#13;"
    | '\t' => if attributeValue then out ++ "&#9;" else out.push c
    | '\n' => if attributeValue then out ++ "&#10;" else out.push c
    | _ =>
      if c.toNat < 32 || c.toNat == 0xfffe || c.toNat == 0xffff then out.push '�'
      else out.push c

/--
Writes a tree in XML syntax. The caller supplies XML names and namespace declarations.
Attribute values are always quoted. Raw HTML nodes are written as text.
-/
public partial def renderXml (tree : Lean.Html) : String :=
  write "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" tree
where
  write out
    | .text text | .raw text => out ++ escapeXml text
    | .seq nodes => nodes.foldl write out
    | .element tag attrs children =>
      let start := attrs.foldl (init := out ++ "<" ++ tag) fun out (key, value) =>
        out ++ s!" {key}=\"{escapeXml value true}\""

      if children.isEmpty then start ++ "/>"
      else write (start ++ ">") children ++ s!"</{tag}>"

end Verso.Output.Html
