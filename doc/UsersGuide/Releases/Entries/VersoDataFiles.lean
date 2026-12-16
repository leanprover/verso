/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import Verso.Output.Html.KaTeX

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 38, 0⟩
  breaking := true
  tag := "verso-data-files"
  prs := [1173]

#doc (Manual) "Data Files No Longer Embedded" =>

KaTeX is no longer embedded in Verso's compiled code.
Instead, it is located in Verso's build directory.
This greatly decreases the size of the Verso library and speeds up initialization.

When Lake builds Verso, it copies KaTeX to the directory `verso-data` next to Verso's `.olean` files.
{name}`Verso.dataDir` finds it there through the Lean search path, which Lake sets in `LEAN_PATH` when it runs a program with `lake exe`, `lake env` or `lake run`.
Programs that run without `LEAN_PATH` should set the environment variable `VERSO_DATA_DIR` to the `verso-data` directory instead.

Breaking changes:
* The constants `Html.katex.css`, `Html.katex.js`, `Html.katexFonts` and `Html.math.js` no longer exist. {name}`Verso.Output.Html.writeKaTeX` writes the same files as before.
* Programs that write KaTeX must run with `LEAN_PATH` or `VERSO_DATA_DIR` set.
