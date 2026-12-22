/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Citation.Cite

set_option doc.verso true

/-!
Citation labels that don't identify the authors of a document.

A citation's label is the name of the Lean constant that holds the reference, and it appears in HTML
identifiers, TeX citation keys and the generated BibTeX file. Its namespace or module can identify
the document's authors, so anonymous versions of a document replace the labels. The fields of a
reference that Verso doesn't interpret are exported as they are written, so anonymous versions omit
them.
-/

namespace Verso.Stem.Citation

open Verso.Doc

variable {g : Genre} [h : StemGenre g]

/-- The labels that have been replaced, with their replacements. -/
private abbrev AnonM := StateM (Std.HashMap Lean.Name Lean.Name)

/-- The replacement of a label, which is {lit}`work1` for the first label that is replaced. -/
private def anonymousLabel (label : Lean.Name) : AnonM Lean.Name := do
  if let some l := (← get)[label]? then
    return l
  let l := Lean.Name.mkSimple s!"work{(← get).size + 1}"
  modify (·.insert label l)
  return l

private partial def anonymousInline (i : Doc.Inline g) : AnonM (Doc.Inline g) := do
  match i with
  | .other x content =>
    let content ← content.mapM anonymousInline
    let s := StemGenre.toInline x
    if s.name == `Verso.Stem.Inline.cite then
      if let .ok (refs, rest) := CiteData.fromJson? s.data then
        -- Other fields are exported as they are written, and they can contain anything, such as
        -- the paths of files or the keys of other entries.
        let refs ←
          refs.mapM fun (label, r) => (·, { r with fields := #[] }) <$> anonymousLabel label
        return .other (StemGenre.ofInline { s with data := CiteData.toJson (refs, rest) }) content
    return .other x content
  | .emph xs => .emph <$> xs.mapM anonymousInline
  | .bold xs => .bold <$> xs.mapM anonymousInline
  | .concat xs => .concat <$> xs.mapM anonymousInline
  | .link xs url => (.link · url) <$> xs.mapM anonymousInline
  | .footnote name xs => .footnote name <$> xs.mapM anonymousInline
  | other => pure other

private partial def anonymousBlock (b : Doc.Block g) : AnonM (Doc.Block g) := do
  match b with
  | .para xs => .para <$> xs.mapM anonymousInline
  | .ul items =>
    .ul <$> items.mapM fun i => ({ i with contents := · }) <$> i.contents.mapM anonymousBlock
  | .ol start items =>
    .ol start <$> items.mapM fun i => ({ i with contents := · }) <$> i.contents.mapM anonymousBlock
  | .dl items =>
    .dl <$> items.mapM fun i => do
      return { term := ← i.term.mapM anonymousInline, desc := ← i.desc.mapM anonymousBlock }
  | .blockquote bs => .blockquote <$> bs.mapM anonymousBlock
  | .concat bs => .concat <$> bs.mapM anonymousBlock
  | .other x bs => .other x <$> bs.mapM anonymousBlock
  | other => pure other

private partial def anonymousPart (p : Part g) : AnonM (Part g) := do
  return {
    p with
    title := ← p.title.mapM anonymousInline
    content := ← p.content.mapM anonymousBlock
    subParts := ← p.subParts.mapM anonymousPart
  }

/--
Replaces the labels of a document's citations with {lit}`work1`, {lit}`work2`, and so on, in the
order of their first citations.

Each citation of a label gets the same replacement, so the document's citations and bibliography
still agree. The cited references lose the BibTeX fields that they keep without interpreting them.
-/
public def anonymousCitations (part : Part g) : Part g := (anonymousPart part).run' {}
