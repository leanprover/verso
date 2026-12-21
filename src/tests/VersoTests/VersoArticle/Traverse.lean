/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle
import VersoTests.VersoArticle.Included

open Verso Doc Genre Stem

namespace Verso.Tests.VersoArticle.Traverse

/-! Tests for traversing articles, in which the root is the document and every other part is a section. -/

#docs (Article) paper "Paper" :=
:::::::
%%%
authors := ["A. Author"]
keywords := ["documents"]
%%%

Text of the paper.

# Introduction
%%%
keywords := ["misplaced"]
doi := "10.0000/misplaced"
%%%

Text of the introduction.

{include 1 VersoTests.VersoArticle.Included}
:::::::

/--
Traverses an article with no extensions, returning the traversed document and the text of the
logged warnings.
-/
def traverseArticle (doc : Part Article) : IO (Part Article × Array String) := do
  let warnings ← IO.mkRef #[]
  let logger : Logger IO := {
    log severity text _ := if severity == .warning then warnings.modify (·.push text) else pure ()
    errors := pure #[]
    warnings := pure #[]
  }
  let (doc', _) ←
    (TraverseM.run (ExtensionImpls.fromLists [] []) {} (TraverseState.initialize {})
      (Genre.traverse Article doc)).run logger
  return (doc', ← warnings.get)

/-- The title and metadata of a part and its subparts, in order. -/
partial def parts (p : Part Article) : Array (String × Option Article.PartMetadata) :=
  p.subParts.foldl (fun acc s => acc ++ parts s) #[(p.titleString, p.metadata)]

/-
A section that sets document fields, including the root of an included module, produces one warning
that lists the offending fields. The document's own fields are kept, and the sections' are unset.
-/
/--
info: Ignoring the document fields `keywords`, `doi` on the section “Introduction”. Document fields apply only to the document.
Ignoring the document field `date` on the section “Included Module”. Document fields apply only to the document.
Paper: ["authors", "keywords"]
Introduction: []
Included Module: []
-/
#test_msgs in
#eval show IO Unit from do
  let (warnings, doc) := Article.withoutSectionDocumentFields paper.toPart
  warnings.forM IO.println
  for (title, md?) in parts doc do
    IO.println s!"{title}: {repr (md?.getD {}).setDocumentFields}"

/-
Traversal doesn't warn about document fields.
-/
/-- info: #[] -/
#test_msgs in
#eval show IO Unit from do
  let (_, warnings) ← traverseArticle paper.toPart
  IO.println (repr warnings)

/-
After two traversal passes, every part has an HTML ID for links and is registered in the section
domain. The included module's root is registered under its own tag.
-/
/--
info: [some "Paper", some "Paper--Introduction", some "included"]
true
-/
#test_msgs in
#eval show IO Unit from do
  let logger : Logger IO := default
  let traverse (doc : Part Article) (state : TraverseState) : IO (Part Article × TraverseState) :=
    (TraverseM.run (ExtensionImpls.fromLists [] []) {} state (Genre.traverse Article doc)).run logger
  let (doc, state) ← traverse paper.toPart (TraverseState.initialize {})
  let (doc, state) ← traverse doc state
  IO.println <| repr <| (parts doc).toList.map fun (_, md?) =>
    (md?.getD {}).id.bind (state.externalTags[·]?) |>.map (fun (link : Multi.Link) => link.htmlId.toString)
  IO.println (state.resolveDomainObject sectionDomain "included" |>.toOption |>.isSome)

/-
Every part is assigned an ID, and the included module's root keeps its tag.
-/
/-- info: [(true, none), (true, none), (true, some "included")] -/
#test_msgs in
#eval show IO Unit from do
  let (doc, _) ← traverseArticle paper.toPart
  IO.println <| repr <| (parts doc).toList.map fun (_, md?) =>
    let md := md?.getD {}
    (md.id.isSome, md.tag)
