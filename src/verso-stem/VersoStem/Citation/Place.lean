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
    if name == `Verso.Stem.Inline.draft && !draft then false
    else name == `Verso.Stem.Inline.cite || content.any (inlineCites draft)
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
  | .dl items => items.any fun item =>
    item.term.any (inlineCites draft) || item.desc.any (blockCites draft)
  | .other x bs =>
    if (toStemBlock x).name == `Verso.Stem.Block.draft && !draft then false
    else bs.any (blockCites draft)
  | .blockquote bs | .concat bs => bs.any (blockCites draft)
  | .code .. => false

/-- Checks whether a block is or contains a bibliography. -/
private partial def blockHasBibliography (b : Doc.Block g) : Bool :=
  match b with
  | .other x bs => (toStemBlock x).name == `Verso.Stem.Block.bibliography || bs.any blockHasBibliography
  | .ul items | .ol _ items => items.any (·.contents.any blockHasBibliography)
  | .dl items => items.any (·.desc.any blockHasBibliography)
  | .blockquote bs | .concat bs => bs.any blockHasBibliography
  | .para .. | .code .. => false

/-- Checks whether a part or one of its subparts contains a bibliography. -/
partial def partHasBibliography (part : Part g) : Bool :=
  part.content.any blockHasBibliography || part.subParts.any partHasBibliography

variable [IsStemPartMetadata g.PartMetadata]

/-- STEM's metadata of a part. -/
private def stemMetadata (part : Part g) : Option PartMetadata :=
  part.metadata.map IsStemPartMetadata.toStemPartMetadata

/--
Checks whether a part or one of its subparts contains a citation that is shown. Outside of drafts,
citations in draft-only content and draft-only parts are hidden.
-/
partial def partCites (part : Part g) (draft : Bool := false) : Bool :=
  if !draft && (stemMetadata part).any (·.draft) then false
  else
    part.title.any (inlineCites draft) || part.content.any (blockCites draft) ||
      part.subParts.any (partCites · draft)

variable [Inhabited g.PartMetadata]

/-- The tags of a part and its subparts. -/
private partial def partTags (part : Part g) : Array String :=
  ((stemMetadata part).bind (·.tag)).toArray ++ part.subParts.flatMap partTags

/--
Adds a bibliography section to a document that cites works.

The section follows the main matter: it comes before the first appendix. With
{name}`beforeTrailingUnnumbered`, it also comes before the unnumbered parts at the end of the
document, such as an index. A document without citations that are shown is unchanged. Outside of
drafts ({name}`draft` is false), citations in draft-only content are hidden.

The section is unnumbered, and its tag is {lit}`bibliography` unless another part has that tag.
-/
def placeBibliography (part : Part g) (title : String) (beforeTrailingUnnumbered := false)
    (draft := false) : Part g := Id.run do
  unless partCites part draft do return part
  let subParts := part.subParts
  let mut place := (subParts.findIdx? fun p => (stemMetadata p).any (·.appendix)).getD subParts.size
  if beforeTrailingUnnumbered then
    while place > 0 && (stemMetadata subParts[place - 1]!).any (!·.number) do
      place := place - 1
  let tags := partTags part
  let mut tag := "bibliography"
  let mut n := 2
  while tags.contains tag do
    tag := s!"bibliography-{n}"
    n := n + 1
  let metadata := IsStemPartMetadata.withStemPartMetadata default
    { tag := some tag, number := false }
  let bibliography : Part g := {
    title := #[.text title]
    titleString := title
    metadata := some metadata
    content := #[.other (StemGenre.ofBlock Block.bibliography) #[]]
    subParts := #[]
  }
  return { part with subParts := subParts.insertIdx! place bibliography }

end
