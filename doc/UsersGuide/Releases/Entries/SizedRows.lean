/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases
open Verso.Stem (image cell)

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "sized-rows"
  prs := [1202]

#doc (Manual) "Rows Scaling Update" =>

The {name}`row` directive now takes element sizes into account.
Each child of the row has an associated size, and all are scaled equally to fit the row's width.
Row children may be images built with the {name}`image` role, Illuminate {name}`diagram`s, or the {name}`cell` directive.
To migrate an old-style row, give each Illuminate diagram a `unit` instead of `cssWidth` and `texWidth`, and put other contents in a `cell`.
The `inline` flag of diagrams is no longer needed in rows.
