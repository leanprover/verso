/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoManual
open Verso.Genre.Manual

namespace PackageManual

-- The entries of `papers.bib` become citation labels. The library declares the file as an input in
-- the Lake configuration, so a change to the file rebuilds this module.
bibtex_database "papers.bib"
