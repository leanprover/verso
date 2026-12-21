/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.BuildLog
public import MultiVerso
public import MultiVerso.InternalId
public import VersoStem.Traverse
public import VersoStem.Font

set_option doc.verso true

public section

open Lean (Name Json)
open Verso.Multi

namespace Verso.Stem

/-- Renders a section number, such as {lit}`2.1.`, from the numbers of a section and its ancestors. -/
def sectionNumberString (num : Array Numbering) : String := Id.run do
  let mut out := ""
  for n in num do
    out := out ++
      match n with
      | .nat n => s!"{n}."
      | .letter a => s!"{a}."
  out

/-- The section number of the current part, if it and all its ancestors are numbered. -/
def sectionString (ctxt : TraverseContext) : Option String :=
  ctxt.sectionNumber.mapM id |>.map sectionNumberString

/--
The domain of sections, in which every tagged part is registered for cross-references.

The name is part of published cross-reference data.
-/
def sectionDomain := `Verso.Genre.Manual.section

open Verso.Search in
/-- Shows sections in the search box, with their numbers and titles. -/
def sectionDomainMapper : DomainMapper := {
  displayName := "Section",
  className := "section-domain",
  dataToSearchables :=
    "(domainData) =>
    Object.entries(domainData.contents).map(([key, value]) => ({
      searchKey: `${value[0].data.sectionNum ?? ''} ${value[0].data.title}`,
      address: `${value[0].address}#${value[0].id}`,
      domainId: 'Verso.Genre.Manual.section',
      ref: value,
      priority: value[0].data.searchPriority ?? 50,
    }))"
  : DomainMapper }.setFont { family := .structure, weight := .bold }

/--
Adds the section domain to the search box.

The title describes the domain to readers.
-/
def TraverseState.addSectionSearch (state : TraverseState) (title : String) : TraverseState :=
  state.setDomainTitle sectionDomain title |>.addQuickJumpMapper sectionDomain sectionDomainMapper

/--
Sums the search-priority deviations from the neutral 50 across an array of part headers (typically
a part's ancestor chain including itself) and recenters on 50. The result is consumed by the
client as a log-space contribution $`\frac{p - 50}{50}`, so summing deviations here lets a chain of
ancestor priorities influence a section's final boost additively: a long or extreme chain can
drift outside $`[0, 99]`, but the downstream math handles that uniformly.
-/
def ancestorSearchPriority (headers : Array PartHeader) : Int :=
  headers.foldl (init := 50) fun acc h =>
    let p : Int := (h.metadata.map (·.searchPriority.val) |>.getD 50 : Nat)
    acc + (p - 50)

/--
Registers a part in the section domain under the given name, with its title, short title, section
number, and search priority.
-/
def savePartXref [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m]
    [IsStemPartMetadata α]
    (name : String) (id : InternalId) (part : Lean.Doc.Part i b α) : m Unit := do
  let ctxt := (← readThe TraverseContext).inPart part
  let jsonMetadata :=
    Json.arr (ctxt.headers.map (fun h => json%{
      "title": $h.titleString,
      "shortTitle": $(h.metadata.bind (·.shortTitle)),
      "number": $(h.metadata.bind (·.assignedNumber) |>.map toString)
    }))
  let title := ctxt.headers.back? |>.map (·.titleString)
  let shortTitle := ctxt.headers.back? |>.bind (·.metadata) |>.bind (·.shortTitle)
  -- During the traverse pass, the root section (which is unnumbered) is in the header stack.
  -- Including it causes all sections to be unnumbered, so it needs to be dropped here.
  let num :=
    (ctxt.headers[1:]).toArray.map (fun (h : PartHeader) => h.metadata.bind (·.assignedNumber))
      |>.mapM _root_.id |>.map sectionNumberString
  let searchPriority := ancestorSearchPriority ctxt.headers
  modify fun (st : TraverseState) =>
    st.saveDomainObject sectionDomain name id |>.saveDomainObjectData sectionDomain name (json%{
      "context": $jsonMetadata,
      "title": $title,
      "shortTitle": $shortTitle,
      "sectionNum": $num,
      "searchPriority": $searchPriority
    })

/--
Assigns a part an ID and a cross-reference tag, returning its updated metadata.

An ID that the metadata already contains is kept. The tag prioritizes the user's chosen tag, and
the part is registered in the section domain once its tag is external.
-/
def assignPartIdAndTag [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m]
    [MonadBuildLog m] [IsStemPartMetadata α]
    (part : Lean.Doc.Part i b α) (metadata : α) : m α := do
  let stem := IsStemPartMetadata.toStemPartMetadata metadata
  let id ← if let some i := stem.id then pure i else freshId
  let metadata := IsStemPartMetadata.withStemPartMetadata metadata { stem with id := some id }
  let getStem := IsStemPartMetadata.toStemPartMetadata (α := α)
  let tag ← tagPart part metadata (getStem · |>.id) (getStem · |>.xrefTag) (getStem · |>.tag) savePartXref
  return IsStemPartMetadata.withStemPartMetadata metadata { stem with id := some id, xrefTag := some tag }

/--
Assigns numbers to a part's subparts, returning them if any number changed.

Numbered subparts get consecutive numbers starting at 1. Numbered appendices get consecutive letters
starting at A. A subpart without metadata is treated as having the metadata {name}`empty`.
-/
def numberSubparts [IsStemPartMetadata α] [BEq α] (subParts : Array (Lean.Doc.Part i b α))
    (empty : α) : Option (Array (Lean.Doc.Part i b α)) := Id.run do
  let mut nextNumber := 1
  let mut nextLetter := 'A'
  let mut changed := false
  let mut result := #[]
  for s in subParts do
    let md := s.metadata.getD empty
    let stem := IsStemPartMetadata.toStemPartMetadata md
    let mut assigned := none
    if stem.number then
      if stem.appendix then
        assigned := some (Numbering.letter nextLetter)
        nextLetter := Char.ofNat (nextLetter.toNat + 1)
      else
        assigned := some (Numbering.nat nextNumber)
        nextNumber := nextNumber + 1
    if stem.assignedNumber == assigned then
      result := result.push s
    else
      let md := IsStemPartMetadata.withStemPartMetadata md { stem with assignedNumber := assigned }
      result := result.push { s with metadata := some md }
      changed := true
  return if changed then some result else none

/--
Describes each appendix that is out of place in a document.

Appendices are top-level parts, and they come after every other top-level part. Each problem
identifies the part that is out of place.
-/
partial def appendixProblems [IsStemPartMetadata α] (doc : Lean.Doc.Part i b α) : Array String :=
  let isAppendix (p : Lean.Doc.Part i b α) : Bool :=
    p.metadata.any (IsStemPartMetadata.toStemPartMetadata · |>.appendix)
  let (_, problems) := doc.subParts.foldl (init := (false, #[])) fun (inAppendices, problems) p =>
    if isAppendix p then (true, problems)
    else if inAppendices then
      (true, problems.push
        s!"The section “{p.titleString}” follows an appendix. Appendices come after every other \
          top-level section.")
    else (false, problems)
  problems ++ doc.subParts.flatMap (nested isAppendix)
where
  nested (isAppendix : Lean.Doc.Part i b α → Bool) (p : Lean.Doc.Part i b α) : Array String :=
    p.subParts.flatMap fun s =>
      (if isAppendix s then
        #[s!"The section “{s.titleString}” is an appendix inside the section “{p.titleString}”. \
          Only top-level sections can be appendices."]
      else #[]) ++ nested isAppendix s
