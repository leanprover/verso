/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Verso
import VersoManual

namespace Verso.Integration.CitationDoc

open Verso Genre Manual

bibtex_database "../../bibtex/citations.bib"

--------------------

#docs (Manual) doc "Citations" :=
:::::::

%%%
authors := ["A robot"]
%%%

# Citing

Literate programming {citep knuth84}[] interleaves prose and code.
{citet lamport94 (kind := section) (index := "4.3")}[on bibliographies] describes how LaTeX documents cite.

# Details
%%%
appendix := true
%%%

The bibliography comes before this appendix and is unnumbered.

:::::::
