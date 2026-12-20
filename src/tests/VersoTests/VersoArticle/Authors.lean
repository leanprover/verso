/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Genre Output Stem
open Verso.Genre.Article

namespace Verso.Tests.VersoArticle.Authors

/-! Tests for how the templates show authors, affiliations and author notes. -/

/-- A person with an ORCID iD, a department, a street address and notes. -/
def ada : Author where
  name := "Ada van Example"
  kind := .person (orcid := some "0000-0002-1825-0097")
  email := some "ada@example.org"
  affiliation := [{
    institution := "Example University", department := some "Department of Examples",
    address := some "1 Example Street", city := some "Eksempelby", country := some "Denmark" }]
  notes := [.corresponding, .equalContribution]

/-- An organization, which is never abbreviated. -/
def developers : Author :=
  .organization "The Lean Developers" (ror := some "https://ror.org/0example")

/-- The authors in every test. A string works as an author. -/
def authors : List Author := [ada, developers, "Grace Example"]

/-- info: "A. van Example et al." -/
#test_msgs in
#eval lncsAuthorRunning authors

/-- info: "The Lean Developers and G. Example" -/
#test_msgs in
#eval lncsAuthorRunning [developers, "Grace Example"]

/-- info: [some "0000-0002-1825-0097", none, none] -/
#test_msgs in
#eval authors.map (·.orcid)

/-- info: [none, some "https://ror.org/0example", none] -/
#test_msgs in
#eval authors.map (·.ror)

/--
info: Ada van Example\thanks{Corresponding author.}\thanks{Equal contribution.}\\ Department of Examples, Example University \and The Lean Developers \and Grace Example
-/
#test_msgs in
#eval IO.println (authorsToTeX authors).asString

/--
info: \author{Ada van Example}
\authornote{Corresponding author.}
\authornote{Equal contribution.}
\affiliation{\institution{Example University}\department{Department of Examples}\streetaddress{1 Example Street}\city{Eksempelby}\country{Denmark}}
\email{ada@example.org}
\orcid{0000-0002-1825-0097}
\author{The Lean Developers}
\author{Grace Example}
-/
#test_msgs in
#eval IO.println (acmAuthorsToTeX authors).asString

/--
info: \author{Ada van Example}
\thanks{Corresponding author.}
\thanks{Equal contribution.}
\address{Department of Examples, Example University, 1 Example Street, Eksempelby, Denmark}
\email{ada@example.org}
\author{The Lean Developers}
\author{Grace Example}
-/
#test_msgs in
#eval IO.println (amsAuthorsToTeX authors).asString
