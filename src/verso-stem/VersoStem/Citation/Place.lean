/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Citation.Cite

set_option doc.verso true

/-!
The place of the bibliography in a document.

A document that cites works gets a bibliography section after its main matter. The genre adds the
section before traversal, so the section has a tag, an entry in the table of contents and a link
target like any other.
-/

namespace Verso.Stem.Citation

open Verso.Doc

public section

variable {g : Genre} [h : StemGenre g]

/-- Converts one of the genre's inline elements to a STEM inline element. -/
private def toStemInline (i : Genre.Inline g) : Stem.Inline := h.inline ▸ i

/-- Converts one of the genre's block elements to a STEM block element. -/
private def toStemBlock (b : Genre.Block g) : Stem.Block := h.block ▸ b

/--
Checks whether inline content contains a citation. Outside of drafts, the contents of draft-only
elements are hidden, so their citations don't count.
-/
private partial def inlineCites (draft : Bool) (i : Doc.Inline g) : Bool :=
  match i with
  | .other x content =>
    let name := (toStemInline x).name
    if name == `Verso.Stem.Inline.draft && !draft then
      false
    else
      name == `Verso.Stem.Inline.cite || content.any (inlineCites draft)
  | .emph xs | .bold xs | .concat xs | .link xs _ | .footnote _ xs => xs.any (inlineCites draft)
  | .text .. | .code .. | .math .. | .linebreak .. | .image .. => false

/--
Checks whether a block contains a citation. Outside of drafts, the contents of draft-only blocks are
hidden, so their citations don't count.
-/
private partial def blockCites (draft : Bool) (b : Doc.Block g) : Bool :=
  match b with
  | .para xs => xs.any (inlineCites draft)
  | .ul items | .ol _ items => items.any (·.contents.any (blockCites draft))
  | .dl items =>
    items.any fun item => item.term.any (inlineCites draft) || item.desc.any (blockCites draft)
  | .other x bs =>
    if (toStemBlock x).name == `Verso.Stem.Block.draft && !draft then
      false
    else
      bs.any (blockCites draft)
  | .blockquote bs | .concat bs => bs.any (blockCites draft)
  | .code .. => false

/--
Checks whether a block is or contains a bibliography. Outside of drafts, the contents of draft-only
blocks are hidden, so their bibliographies don't count.
-/
private partial def blockHasBibliography (draft : Bool) (b : Doc.Block g) : Bool :=
  match b with
  | .other x bs =>
    let name := (toStemBlock x).name
    if name == `Verso.Stem.Block.draft && !draft then
      false
    else
      name == `Verso.Stem.Block.bibliography || bs.any (blockHasBibliography draft)
  | .ul items | .ol _ items => items.any (·.contents.any (blockHasBibliography draft))
  | .dl items => items.any (·.desc.any (blockHasBibliography draft))
  | .blockquote bs | .concat bs => bs.any (blockHasBibliography draft)
  | .para .. | .code .. => false

variable [IsStemPartMetadata g.PartMetadata]

/-- STEM's metadata of a part. -/
private def stemMetadata (part : Part g) : Option PartMetadata :=
  part.metadata.map IsStemPartMetadata.toStemPartMetadata

/--
Checks whether a part or one of its subparts contains a bibliography that is shown. Outside of
drafts, bibliographies in draft-only content and draft-only parts are hidden.
-/
partial def partHasBibliography (part : Part g) (draft : Bool := false) : Bool :=
  if !draft && (stemMetadata part).any (·.draft) then
    false
  else
    part.content.any (blockHasBibliography draft) || part.subParts.any (partHasBibliography · draft)

/--
Checks whether a part or one of its subparts contains a citation that is shown. Outside of drafts,
citations in draft-only content and draft-only parts are hidden.
-/
partial def partCites (part : Part g) (draft : Bool := false) : Bool :=
  if !draft && (stemMetadata part).any (·.draft) then
    false
  else
    part.title.any (inlineCites draft) || part.content.any (blockCites draft)
      || part.subParts.any (partCites · draft)

variable [Inhabited g.PartMetadata]

/--
Adds a bibliography section to a document that cites works.

The section follows the main matter: it comes before the first appendix. With
{name}`beforeTrailingUnnumbered`, it also comes before the unnumbered parts at the end of the
document, such as an index. A document without citations that are shown is unchanged, and so is a
document that already has a bibliography. Outside of drafts ({name}`draft` is false), citations in
draft-only content are hidden.

The section is unnumbered, and it is tagged like any other section without a tag.
{name}`withOutputName` adds the genre's own metadata for the name of the section's output, such as
its file. That name is {lit}`bibliography`, or {lit}`bibliography-2` and so on when that name is
already the {name}`outputName` of a top-level part.
-/
def placeBibliography
    (part : Part g) (title : String)
    (beforeTrailingUnnumbered := false) (draft := false)
    (withOutputName : String → g.PartMetadata → g.PartMetadata := fun _ md => md)
    (outputName : Part g → Option String := fun _ => none)
    : Part g := Id.run do
  unless partCites part draft && ! partHasBibliography part draft do
    return part
  let subParts := part.subParts
  let mut place := (subParts.findIdx? fun p => (stemMetadata p).any (·.appendix)).getD subParts.size
  if beforeTrailingUnnumbered then
    while h : 0 < place ∧ place ≤ subParts.size do
      if (stemMetadata subParts[place - 1]).any (!·.number) then place := place - 1 else break
  let names := subParts.filterMap outputName
  let mut name := "bibliography"
  let mut n := 2
  while names.contains name do
    name := s!"bibliography-{n}"
    n := n + 1
  let metadata :=
    withOutputName name (IsStemPartMetadata.withStemPartMetadata default { number := false })
  let bibliography : Part g := {
    title := #[.text title]
    titleString := title
    metadata := some metadata
    content := #[.other (StemGenre.ofBlock Block.bibliography) #[]]
    subParts := #[]
  }
  return {
    part with
    subParts := subParts.extract 0 place |>.push bibliography |>.append (subParts.extract place)
  }

end
