/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoManual
open Verso.Genre.Manual

open Verso.Stem (Reference)

-- Each reference is a `Reference`. Rich text, such as a title with emphasis, can use `inlines!`,
-- which parses a string constant into Verso inline elements.

def someThesis : Reference where
  type := .phdThesis
  title := "A Great Thesis"
  author := "A. Great Student"
  date := 2025
  institution := ["A University"]

def somePaper : Reference where
  type := .inproceedings
  title := inlines!"Grommulation of _Flying_ Lambdas"
  author := "A. Great Student"
  date := 2025
  booktitle := "Proceedings of the Best Conference Ever"

def someArXiv : Reference where
  type := .online
  title := "Grommulation of Flying Lambdas"
  author := "A. Great Student"
  date := 2025
  eprint := some { id := "...insert arXiv id here...", archive := some "arXiv" }
