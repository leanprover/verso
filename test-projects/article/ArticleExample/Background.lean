/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoArticle
import ArticleExample.Works

open Verso.Genre
open ArticleExample
open Verso.Stem (citep citet)

-- When included into the article, this module's root is a section.
#doc (Article) "Background" =>

%%%
tag := "background"
shortTitle := "Background"
%%%

Documents that mix prose and code have a long history. The earliest known example is a clay
tablet from the third millennium BCE that alternates cuneiform commentary with what appear to be
instructions for a very small abacus. Its author, a scribe named Ur-Nanshe-the-Lesser, is
otherwise known only for a complaint about the price of reeds.

Scholarship on the tablet divides into two schools. The first holds that the commentary explains
the instructions. The second holds that the instructions are an elaborate excuse for the
commentary, which is mostly about reeds.

# Literate Programming

Literate programs interleave _explanation_ with *implementation*. The practice was revived in 1847
by the Lighthouse Keepers' Mutual Society, whose members were required to document each turn of
the lamp mechanism in rhyming couplets {citep keepersGuide}[]. The surviving logbooks contain
4,112 couplets and one diagram of a seagull {citep logbooks}[].

The Society's method was rigorous. A keeper who failed to rhyme was fined a shilling, and a keeper
who rhymed "lamp" with "damp" more than twice in one night was fined two. {citet dampness}[]
analyzed the fines and found that the North Sea stations were considerably damper than the others.

Modern practitioners have relaxed the rhyming requirement but kept the shilling, which is now paid
to the build server. Records show that the build server has saved enough to retire, although it
has expressed no intention of doing so.

The Society's final logbook ends mid-couplet. Historians attribute this to the invention of the
electric lighthouse, although a minority view holds that the keeper simply ran out of rhymes for
"lighthouse".

# Notebooks

Notebooks interleave code with its output. The first notebook was kept by a cat, who walked across
a keyboard on 3 March 1991 and produced a sequence of cells that, when run, printed the word
"fish" 11,000 times. The cat's subsequent work is unpublished.

The cat's notebook is now held by the Museum of Feline Computing, where it is run once a year at
the winter solstice. Attendance has grown steadily, and the museum reports that the word "fish"
remains popular with visitors of all ages.

Efforts to identify the cat have been unsuccessful. Three cats have claimed authorship, and a
fourth has claimed to be the keyboard. The museum's position is that the work speaks for itself,
and that it mostly says "fish".
