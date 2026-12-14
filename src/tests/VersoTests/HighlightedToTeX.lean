/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Jason Reed
-/
module
import Errata
meta import all Verso.Code.HighlightedToTex
open Verso.Doc.TeX (escapeForVerbatim)

open SubVerso.Highlighting

/-- info: "\\symbol{123}\\symbol{124}\\symbol{125}\\symbol{92}" -/
#test_msgs in
#eval escapeForVerbatim "{|}\\"

private meta def kw (s : String) : Highlighted := .token ⟨.keyword none none none, s⟩

private meta def err (content : Highlighted) : Highlighted := .span #[(.error, .text "e")] content

private meta def info (content : Highlighted) : Highlighted := .span #[(.info, .text "i")] content

-- A message that spans two lines decorates each line, without its indentation.
/--
info: \errorDecorate{\textbf{rfl}}
  \errorDecorate{\textbf{done}}
-/
#test_msgs in
#eval IO.println (err (.seq #[kw "rfl", .text "\n  ", kw "done"])).toVerbatimTeX.asString

-- Nested messages close and reopen together at a line break.
/--
info: \infoDecorate{a \errorDecorate{b}}
\infoDecorate{\errorDecorate{c} d}
-/
#test_msgs in
#eval IO.println (info (.seq #[.text "a ", err (.text "b\nc"), .text " d"])).toVerbatimTeX.asString

-- Blank lines are outside the decoration.
/--
info: \errorDecorate{x}

\errorDecorate{y}
-/
#test_msgs in
#eval IO.println (err (.text "x\n\ny")).toVerbatimTeX.asString

/--
info: \errorDecorate{\textbf{one line}}
-/
#test_msgs in
#eval IO.println (err (kw "one line")).toVerbatimTeX.asString
