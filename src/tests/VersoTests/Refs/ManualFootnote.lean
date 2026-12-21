/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoManual

/-!
Three {lit}`Manual` documents for the tests in `VersoTests.Refs.DocCommand`, each with a
{lit}`{lean}` role inside a footnote. The {lit}`verso` term elaborates the first all at once.
{lit}`#docs` elaborates the second block by block, and {lit}`#doc` the third.
-/

open Verso Genre Manual Stem.InlineLean Verso.Doc.Concrete

namespace Verso.RefsTest.ManualFootnote

def allAtOnce : Verso.Doc.VersoDoc Manual := verso (Manual) "Footnote with Lean code"
:::::::
Text.[^note]

[^note]: A note about {lean}`Nat.succ 2`.
:::::::

#docs (Manual) inDocsCommand "Footnote with Lean code" :=
:::::::
Text.[^note]

[^note]: A note about {lean}`Nat.succ 2`.
:::::::

end Verso.RefsTest.ManualFootnote

#doc (Manual) "Footnote with Lean code" =>

[example]: https://example.com

Text.[^note]

[^note]: A note about {lean}`Nat.succ 2`, with a [link][example].
