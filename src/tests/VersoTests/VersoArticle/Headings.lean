/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Verso Doc Genre Stem Output

namespace Verso.Tests.VersoArticle.Headings

/-! Tests for the heading levels of HTML editions. -/

open Article

#docs (Article) paper "Paper" :=
:::::::

# One

## Two

### Three

#### Four

##### Five

###### Six
:::::::

/-- Prints the heading elements of an HTML tree with their levels, in document order. -/
partial def headings : Html → Array String
  | .element tag attrs children =>
    let here :=
      if tag.length == 2 && tag.front == 'h' && tag.back.isDigit then #[tag]
      else match attrs.find? (·.1 == "role") with
        | some (_, "heading") =>
          #[s!"{tag} aria-level={(attrs.find? (·.1 == "aria-level")).map (·.2) |>.getD "?"}"]
        | _ => #[]
    here ++ headings children
  | .seq xs => xs.flatMap headings
  | .text _ | .raw _ => #[]

/-- Traverses and renders an article, and prints the headings of its body. -/
def showHeadings (doc : Part Article) : IO Unit := do
  let impls := ExtensionImpls.fromLists [] []
  let logger : Logger IO := { log _ _ _ := pure (), errors := pure #[], warnings := pure #[] }
  let (view, state) ← ((traverse doc {}).run impls).run logger
  let article ← ((renderArticleHtml view state {} false).run impls).run logger
  IO.println (headings article.body)

/-
The page's title is its first-level heading, so sections start at the second level. Levels beyond
six are headings by role, with their level as an attribute.
-/
/--
info: #[h2, h3, h4, h5, h6, div aria-level=7]
-/
#test_msgs in
#eval showHeadings paper.toPart
