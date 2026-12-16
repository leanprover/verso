/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.DataDir

set_option linter.missingDocs true

namespace Verso.Output.Html

/--
Writes KaTeX's script, stylesheet, and fonts, along with a script that renders Verso's math with
KaTeX, to {name}`dir`.

The files are {lit}`katex.css`, {lit}`katex.js`, and {lit}`math.js`. The fonts are in the
{lit}`fonts` subdirectory, where the stylesheet expects them. The files come from Verso's data
directory.
-/
public def writeKaTeX (dir : System.FilePath) : IO Unit :=
  Verso.copyDataDir "katex" dir
