/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoArticle
import ArticleExample

open Verso.Genre.Article

def main (args : List String) : IO UInt32 :=
  articleMain (%doc ArticleExample) args
