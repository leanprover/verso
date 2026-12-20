/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoArticle

open Verso.Genre

/-!
An article module that another article includes. Its root sets a document field, which is ignored
once the root is included as a section.
-/

#doc (Article) "Included Module" =>
%%%
tag := "included"
date := "2026-12-11"
%%%

Text of the included module.
