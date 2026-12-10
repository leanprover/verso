/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import Lean.Data.Html.Basic
meta import Verso.Output.Html.Xml

open Lean (Html)
open Verso.Output.Html (renderXml)

private def declaration := "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"

-- Empty attributes need values in XML. Character references preserve attribute whitespace.
#guard renderXml (.element "img" #[("alt", ""), ("title", "<\"&\t\n\r>")] .empty) ==
  declaration ++ "<img alt=\"\" title=\"&lt;&quot;&amp;&#9;&#10;&#13;&gt;\"/>"

-- Keep text line breaks and do not pass raw HTML through the XML writer.
#guard renderXml (.element "pre" #[] (.seq #[.text "α\r\n  β", .raw "<&lt;>"])) ==
  declaration ++ "<pre>α&#13;\n  β&lt;&amp;lt;&gt;</pre>"
