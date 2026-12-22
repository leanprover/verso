/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoArticle

open Verso Doc Stem

namespace ArticleExample

-- The entries of `lean.bib` become references. The library declares the file as an input in the
-- Lake configuration, so a change to the file rebuilds this module.
bibtex_database "lean.bib"

/-- The Lighthouse Keepers' Mutual Society's handbook. Its author's name has a von part. -/
def keepersGuide : Reference where
  type := .book
  author := "van der Vuurtoren, Henrik"
  title := inlines!"A Keeper's Guide to the Turning of the Lamp"
  subtitle := inlines!"With Rules for the Composition of Couplets"
  edition := 3
  publisher := "Lighthouse Keepers' Mutual Society"
  location := "Nordre Fyrtoft"
  date := 1851

/-- A study of the logbooks, by authors whose names aren't ASCII. -/
def logbooks : Reference where
  type := .article
  author := "Fyrtårn, Agnete and Lampe, Bartholomæus"
  title := inlines!"Rhyme and Reason in the Logbooks of the _North Sea_ Stations"
  journal := inlines!"Journal of Maritime Versification"
  volume := "12"
  number := "3"
  pages := "4112--4113"
  date := 1903

/-- An analysis of the fines that the Society levied for poor rhymes. -/
def dampness : Reference where
  type := .article
  author := "Gull, S. E."
  title := inlines!"On the Dampness of North Sea Stations, as Measured in Shillings"
  journal := inlines!"Proceedings of the Society for Applied Moisture"
  volume := "2"
  pages := "1--2"
  date := 1888
