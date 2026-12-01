/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := true
  tag := "html-page-finalization"
  prs := [1132]

#doc (Manual) "HTML Page Finalization" =>

The new function {name}`Verso.Output.Html.finalizePage` bundles the passes that prepare a generated HTML page to be written to a file.
It optionally makes the page's links relative, moves hoisted content to its destination, repairs the nesting of the page's elements, and applies the content security policy.
Authors of Verso genres should call it on each page as the last step before writing HTML to a file.
The {ref "html-finalize"}[section on page finalization] describes each pass.
This is a *breaking change* because some utilities were upstreamed from the Manual genre to Verso itself.

In particular, hoisting and link relativization moved from the manual genre to Verso's HTML library.
Code that uses the namespace `Verso.Genre.Manual.Html.Hoist` should instead open `Verso.Output.Html.Hoist`, and hoisting is now imported from {module}`Verso.Output.Html.Hoist`.
Similarly, `Verso.Genre.Manual.Html.relativize` is now {name}`Verso.Output.Html.relativize`, imported from the module `Verso.Output.Html.Relativize`.
