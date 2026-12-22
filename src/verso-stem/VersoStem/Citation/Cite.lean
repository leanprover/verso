/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Extension
public import VersoStem.Marginalia
public import VersoStem.Citation.Html
public import VersoStem.Citation.TeX
public import VersoStem.Citation.State
public import VersoStem.Citation.Source
public import VersoStem.Reference
public import VersoStem.BibTeX.Export
import VersoUtil.Strings

set_option doc.verso true

/-!
Citations and bibliographies in STEM genres.

A citation records the references that it cites, how it cites them, and the part of the work that
it points to. Traversal collects the cited works and the places that cite them, the same way for
every genre. A renderer turns citations and bibliographies into HTML and TeX, and
each genre or edition chooses its renderer.
-/

namespace Verso.Stem
open Verso.Strings (intercalate)

open Lean (Json ToJson FromJson)
open Verso.Doc
open Verso.Multi
open Verso.Genre (AnyStem)

public section

/--
An element of rich text from a reference that is specific to the {lit}`RefText` genre.

Case protection shows its content. Superscript, subscript and small capitals have their usual
appearance.
-/
inline_extension Inline.refText (kind : RefText.Inline) where
  data := ToJson.toJson kind
  traverse _ _ _ := pure none
  toTeX :=
    some <| fun go _ data content => do
      let inner : Output.TeX := .seq (← content.mapM go)
      match FromJson.fromJson? (α := RefText.Inline) data with
      | .ok .nocase => pure inner
      | .ok .superscript => pure (.raw "\\textsuperscript{" ++ inner ++ .raw "}")
      | .ok .subscript => pure (.raw "\\textsubscript{" ++ inner ++ .raw "}")
      | .ok .smallCaps => pure (.raw "\\textsc{" ++ inner ++ .raw "}")
      | .error e => reportError s!"Failed to deserialize reference text: {e}"; pure inner
  toHtml :=
    open Verso.Output.Html in
    some <| fun go _ data content => do
      let inner : Output.Html := .seq (← content.mapM go)
      match FromJson.fromJson? (α := RefText.Inline) data with
      | .ok .nocase => pure inner
      | .ok .superscript => pure html%{<sup>{inner}</sup>}
      | .ok .subscript => pure html%{<sub>{inner}</sub>}
      | .ok .smallCaps => pure html%{<span style="font-variant: small-caps">{inner}</span>}
      | .error e => reportError s!"Failed to deserialize reference text: {e}"; pure inner

/-- Rich text from references becomes STEM inline elements. -/
instance {g : Genre} [StemGenre g] : EmbedRefText g where
  embedOther kind content := .other (StemGenre.ofInline (Inline.refText kind)) content

namespace Citation

/--
A type whose values can be cited.

{name}`Reference` is an instance. Other types convert their values to references.
-/
class ToReference (α : Type) where
  /-- Converts a value to a reference. -/
  toReference : α → Reference
  /-- Describes each part of a value that the conversion can't represent. -/
  problems : α → Array String := fun _ => #[]

instance : ToReference Reference where
  toReference := id

/--
The data of a citation: the cited references with their names, the style, the locator, and whether
the citation allows references that couldn't be imported completely.
-/
abbrev CiteData := Array (Lean.Name × Reference) × Style × Option Locator × Bool

/--
Encodes a name as a JSON array of its components.

Every name survives this encoding, including names that Lean can't read back from their text, such
as {lit}`«#»`.
-/
def nameToJson (name : Lean.Name) : Json := .arr (go name)
where
  go : Lean.Name → Array Json
    | .anonymous => #[]
    | .str p s => (go p).push (.str s)
    | .num p n => (go p).push (.num n)

/-- Decodes a name encoded by {name}`nameToJson`. -/
def nameFromJson? (json : Json) : Except String Lean.Name := do
  let parts ← json.getArr?
  parts.foldlM (init := Lean.Name.anonymous) fun name part =>
    match part with
    | .str s => pure (.str name s)
    | .num _ => .num name <$> FromJson.fromJson? (α := Nat) part
    | _ => throw s!"bad name component {part}"

/-- A name that is stored in the traversal state with the encoding of {name}`nameToJson`. -/
structure StoredName where
  name : Lean.Name

instance : ToJson StoredName := ⟨(nameToJson ·.name)⟩

instance : FromJson StoredName := ⟨fun json => StoredName.mk <$> nameFromJson? json⟩

/-- Encodes a citation's data as JSON. -/
def CiteData.toJson (data : CiteData) : Json :=
  let (refs, rest) := data
  ToJson.toJson (refs.map (fun (name, r) => (nameToJson name, r)), rest)

/-- Decodes a citation's data encoded by {name}`CiteData.toJson`. -/
def CiteData.fromJson? (json : Json) : Except String CiteData := do
  let (refs, rest) ←
    FromJson.fromJson? (α := Array (Json × Reference) × Style × Option Locator × Bool) json
  return (← refs.mapM fun (name, r) => (·, r) <$> nameFromJson? name, rest)

/--
Reports the cited references that couldn't be imported completely. Each is an error, unless the
citation allows them, in which case it's a warning.
-/
def reportImportErrors
    [Monad m] [MonadBuildLog m] (refs : Array (Lean.Name × Reference)) (allow : Bool)
    : m Unit := do
  for (name, reference) in refs do
    for e in reference.importErrors do
      if allow then
        reportWarning s!"The citation of '{name}' leaves out the part of a field that couldn't be \
          imported: {e.describe}"
      else
        reportError s!"'{name}' can't be cited, because a field couldn't be imported: \
          {e.describe}"

/-!
The traversal state keeps everything about citations under keys of their own, so recording or
rendering a citation reads and writes a fixed number of keys:

* each cited name has its reference, its entry in the bibliography, and a count of its uses;
* each use of a name has a key by its position among the name's uses, and a key by its identifier
  that holds the position;
* the cited names have a count, and a key for each by its position, in the order of their first
  citations;
* the names whose references have a hash have a key by the hash.
-/

/--
Appends the parts of a name to a key. A numeric part, as in the names of private declarations,
becomes a part that holds its digits.
-/
private def appendParts (key : Lean.Name) : Lean.Name → Lean.Name
  | .anonymous => key
  | .str p s => .str (appendParts key p) s
  | .num p n => .str (appendParts key p) (toString n)

private theorem appendParts_public (h : NameMap.isPublic key)
    : NameMap.isPublic (appendParts key name) := by
  induction name with
  | anonymous => exact h
  | str p s ih => exact NameMap.PublicName.isPublic_str ih
  | num p n ih => exact NameMap.PublicName.isPublic_str ih

/-- The key of a value of some kind about a cited name. -/
private def nameKey (kind : String) (name : Lean.Name) : Lean.Name :=
  appendParts (.str `Verso.Stem kind) name

/-- The key of a value of some kind, by a number. -/
private def numberKey (kind : String) (n : Nat) : Lean.Name :=
  .str (.str `Verso.Stem kind) (toString n)

/-- The traversal state key of a value of the kind {name}`kind`, identified by a string. -/
private def stringKey (kind : String) (s : String) : Lean.Name := .str (.str `Verso.Stem kind) s

/-- The key of a value about a use of a cited name. -/
private def useKeyOf (kind : String) (name : Lean.Name) (use : String) : Lean.Name :=
  .str (nameKey kind name) use

private theorem nameKey_public : NameMap.isPublic (nameKey kind name) :=
  appendParts_public (NameMap.PublicName.isPublic_str (by grind))

private theorem numberKey_public : NameMap.isPublic (numberKey kind n) :=
  NameMap.PublicName.isPublic_str (NameMap.PublicName.isPublic_str (by grind))

private theorem stringKey_public : NameMap.isPublic (stringKey kind s) :=
  NameMap.PublicName.isPublic_str (NameMap.PublicName.isPublic_str (by grind))

private theorem useKeyOf_public : NameMap.isPublic (useKeyOf kind name use) :=
  NameMap.PublicName.isPublic_str nameKey_public

/-- Reads a value from the traversal state, or the default when it is missing. -/
private def getD [FromJson α] (state : TraverseState) (key : Lean.Name) (default : α) : α :=
  match state.get? key with
  | some (.ok v) => v
  | _ => default

/-- The key of a cited reference. -/
private def referenceKey (name : Lean.Name) := nameKey "citedReference" name

/-- The key of a cited reference's bibliography entry. -/
private def entryKey (name : Lean.Name) := nameKey "citationEntry" name

/-- The key of the number of uses of a cited name. -/
private def useCountKey (name : Lean.Name) := nameKey "citationUseCount" name

/-- The key of a use of a cited name, by its position among the name's uses. -/
private def useKey (name : Lean.Name) (i : Nat) := useKeyOf "citationUse" name (toString i)

/-- The key of the position of a use of a cited name, by the use's identifier. -/
private def usePositionKey (name : Lean.Name) (id : InternalId) :=
  useKeyOf "citationUsePosition" name (ToJson.toJson id).compress

/-- The key of a cited name, by its position in the order of first citations. -/
private def citedNameKey (i : Nat) := numberKey "citedName" i

/-- The key of the cited names whose references have a hash. -/
private def hashKey (h : UInt64) := numberKey "citedHash" h.toNat

/-- The key of the cited names whose BibTeX keys are equal up to letter case. -/
private def sameTeXKeyKey (name : Lean.Name) := stringKey "citedTeXKey" (TeX.keyText name).toLower

/-- The number of names that a document cites. -/
def citedCount (state : TraverseState) : Nat := getD state `Verso.Stem.citedCount 0
/-- The reference that a document cites under a name. -/
def citedReference? (state : TraverseState) (name : Lean.Name) : Option Reference :=
  match (state.get? (referenceKey name) : Option (Except String Reference)) with
  | some (.ok reference) => some reference
  | _ => none

/-- The places that cite a name, in the order of their first citations. -/
def citationUses (state : TraverseState) (name : Lean.Name) : Array CiteUse :=
  (Array.range (getD state (useCountKey name) 0)).filterMap fun i =>
    (getD state (useKey name i) (none : Option CiteUse))

/-- A cited reference's entry in the bibliography: its year suffix and its HTML identifier. -/
structure BibliographyEntry where
  yearSuffix : String
  htmlId : Slug
deriving ToJson, FromJson

/-- The bibliography entry of a cited name, once the bibliography has been traversed. -/
def bibliographyEntry? (state : TraverseState) (name : Lean.Name) : Option BibliographyEntry :=
  match (state.get? (entryKey name) : Option (Except String BibliographyEntry)) with
  | some (.ok entry) => some entry
  | _ => none

/-- The names that a document cites, ordered by name. -/
def citedNames (state : TraverseState) : Array Lean.Name :=
  (Array.range (citedCount state)).filterMap
      (fun i => (getD state (citedNameKey i) (none : Option StoredName)).map (·.name))
    |>.qsort (·.cmp · == .lt)

/-- The citations of a document. -/
def citationState (state : TraverseState) : CitationState Reference :=
  let names := citedNames state
  {
    cited := names.filterMap fun name => (citedReference? state name).map (name, ·)
    uses := names.map fun name => (name, citationUses state name)
  }

/-- The key of a cited name in the generated BibTeX file. -/
def citedTeXKey (state : TraverseState) (name : Lean.Name) : String :=
  TeX.texKey ((getD state (sameTeXKeyKey name) (#[] : Array StoredName)).map (·.name)) name

/--
The name under which a document cites a reference.

A reference that is equal to one that the document already cites under another name is cited under
that name, so it appears once in the bibliography.
-/
def canonicalName (state : TraverseState) (name : Lean.Name) (reference : Reference) : Lean.Name :=
  if (citedReference? state name).isSome then
    name
  else
    let others : Array StoredName := getD state (hashKey (hash reference)) #[]
    (others.find? (citedReference? state ·.name == some reference)).map (·.name) |>.getD name

/--
The position of a citation among the uses of a cited name: the position that it already has, or the
next one.
-/
def usePosition (state : TraverseState) (name : Lean.Name) (id : InternalId) : Nat :=
  (getD state (usePositionKey name id) (none : Option Nat)).getD (getD state (useCountKey name) 0)

/--
Records a citation of a reference under a name, at a place. A use replaces the earlier use with the
same identifier.
-/
def recordCitation
    (state : TraverseState) (name : Lean.Name) (reference : Reference) (use : CiteUse)
    : TraverseState := Id.run do
  let name := canonicalName state name reference
  let mut state := state
  if (citedReference? state name).isNone then
    let count := citedCount state
    state := state.set (referenceKey name) reference nameKey_public
    state := state.set (citedNameKey count) (StoredName.mk name) numberKey_public
    state := state.set `Verso.Stem.citedCount (count + 1)
    let h := hash reference
    let others : Array StoredName := getD state (hashKey h) #[]
    state := state.set (hashKey h) (others.push ⟨name⟩) numberKey_public
    let sameKeys : Array StoredName := getD state (sameTeXKeyKey name) #[]
    state := state.set (sameTeXKeyKey name) (sameKeys.push ⟨name⟩) stringKey_public
  match (getD state (usePositionKey name use.id) (none : Option Nat)) with
  | some i => return state.set (useKey name i) use useKeyOf_public
  | none =>
    let i := getD state (useCountKey name) 0
    state := state.set (useKey name i) use useKeyOf_public
    state := state.set (usePositionKey name use.id) i useKeyOf_public
    return state.set (useCountKey name) (i + 1) nameKey_public

/--
Reports an error for each reference of a citation that has a name that the document already cites
with a different reference.
-/
def reportConflicts
    [Monad m] [MonadBuildLog m] (state : TraverseState) (refs : Array (Lean.Name × Reference))
    : m Unit := do
  for (name, reference) in refs do
    if let some earlier := citedReference? state name then
      if earlier != reference then
        let describe (r : Reference) := s!"{r.authorText} ({r.yearText})"
        reportError s!"'{name}' is cited with two different references: {describe earlier} and \
          {describe reference}"

/-- The domain of cited works. Each work's canonical name is the name that it is cited under. -/
def citedWorkDomain : Lean.Name := `Verso.Stem.citedWork

/-- The part of a bibliography that is the entry of a cited name. -/
private def entryPart (name : Lean.Name) : String := s!"entry-{(nameToJson name).compress}"

/-- The part of a bibliography that is the popover of a cited name's entry. -/
private def entryDetailsPart (name : Lean.Name) : String :=
  s!"entry-details-{(nameToJson name).compress}"

/--
Tags each cited reference's entry in the bibliography with the identifier {name}`id`, saves it in
the domain of cited works, and stores the entry's year suffix and HTML identifier.
-/
def tagBibliographyEntries
    [Monad m] [MonadStateOf TraverseState m]
    (id : InternalId) (path : Path) (references : Array (CitedReference Reference))
    : m Unit := do
  for r in references do
    let work ← partId id (entryPart r.label)
    let details ← partId id (entryDetailsPart r.label)
    discard <| generatedTag details path s!"{r.htmlId}-details"
    let tag? ← generatedTag work path r.htmlId.toString
    modify (·.saveDomainObject citedWorkDomain r.label.toString work)
    if let some htmlId := tag? then
      modify (·.set (entryKey r.label) ({ yearSuffix := r.yearSuffix, htmlId } : BibliographyEntry)
        nameKey_public)

/-- The link to the document's bibliography, when it has one. -/
def bibliographyLink? (state : TraverseState) : Option Link := do
  let id ← (state.get? `Verso.Stem.bibliography : Option (Except String InternalId))
  state.resolveId (← id.toOption)

/-- Records the element that shows the document's bibliography. -/
def setBibliography (state : TraverseState) (id : InternalId) : TraverseState :=
  state.set `Verso.Stem.bibliography id

/--
The address of a bibliography entry, relative to the root of the site, given the link to the
bibliography.
-/
def referenceHref (bibliography : Link) (htmlId : Slug) : String :=
  ({ bibliography with htmlId } : Link).relativeLink

/-- The chapter and the innermost section that contain the current element. -/
def citeHeadings (ctxt : TraverseContext) : Option Heading × Option Heading := Id.run do
  let mut out : Array Heading := #[]
  let mut numbers : Array String := #[]
  -- The first header is the title of the document.
  for h in ctxt.headers.extract 1 ctxt.headers.size do
    let title :=
      (h.metadata.bind (·.shortContextTitle) <|> h.metadata.bind (·.shortTitle)).getD h.titleString
    -- An unnumbered heading has no number, even inside a numbered one.
    let mut number := none
    if let some n := h.metadata.bind (·.assignedNumber) then
      numbers := numbers.push (toString n)
      number := some (intercalate "." numbers)
    out := out.push { title, number }
  return (out[0]?, if out.size > 1 then out.back? else none)

/-- A cited work, as a TeX renderer receives it. -/
structure CitedWork where
  /-- The key of the work in the generated BibTeX file. -/
  key : String
  /-- The short text for the work's authors, such as {lit}`Knuth` or {lit}`Knuth et al.`. -/
  authorText : String

/-- How citations and bibliographies become TeX. -/
structure TeXRenderer where
  /-- The name of the renderer, for messages. -/
  name : String
  /-- The {lit}`\usepackage` lines that the renderer needs. -/
  usePackages : List String := []
  /-- The preamble items that the renderer needs. -/
  preamble : List String := []
  /--
  The command for a citation of some works, with a locator and a note.

  A style that the renderer can't express is an error with a message that gives the style.
  -/
  cite : Style → Array CitedWork → Locator → Option Output.TeX → Except String Output.TeX
  /-- The command that prints the bibliography. -/
  bibliography : Output.TeX
  /-- The name of the BibTeX file of the cited references. -/
  bibFileName : String := TeX.bibFileName
  /-- How the cited references are written to the BibTeX file. -/
  bibOptions : BibTeX.ExportOptions := {}

/-- How citations and bibliographies become HTML. -/
structure HtmlRenderer where
  /-- Whether each in-text citation shows the full entries of its references in margin notes. -/
  marginNotes : Bool := false

/--
How citations and bibliographies are rendered in a genre or an edition.

A renderer has a part for each output format. A document can be rendered to a format only when the
renderer has its part.
-/
structure Renderer where
  /-- How citations become TeX. -/
  tex? : Option TeXRenderer := none
  /-- How citations become HTML. -/
  html? : Option HtmlRenderer := none

/-- The name of a citation style in messages. -/
def Style.describe : Style → String
  | .textual => "textual citations (`citet`)"
  | .parenthetical => "parenthetical citations (`citep`)"
  | .here => "full citations (`citehere`)"

/--
The message for a citation style that a renderer can't express.

The message gives the renderer, the style and the styles that the renderer supports, followed by
the hint, which says how to choose a renderer that supports the style.
-/
def unsupportedStyle
    (renderer : String) (style : Style) (supported : Array Style) (hint : String := "")
    : String :=
  let supported := intercalate ", " (supported.map Style.describe)
  s!"{renderer} can't express {style.describe}. It supports {supported}."
    ++ (if hint.isEmpty then "" else " " ++ hint)

/--
Author-year citations with biblatex in a biblatex style.

The bibliography has its own heading when {lit}`heading` is true.
-/
def TeXRenderer.biblatexStyle (style : String) (heading : Bool) : TeXRenderer where
  name := s!"biblatex with the style `{style}`"
  usePackages :=
    [s!"\\usepackage[backend=biber,style={style},backref=true,useprefix=true]\{biblatex}"]
  preamble := [TeX.addBibResource]
  cite style works locator note? := .ok (TeX.citeCommand style (works.map (·.key)) locator note?)
  bibliography := if heading then .raw "\\printbibliography\n" else TeX.printBibliography

/--
The name of the generated BibTeX file without its extension, as {lit}`\bibliography` takes it.
-/
private def bibBaseName (file : String) : String :=
  if file.endsWith ".bib" then (file.dropEnd 4).toString else file

/--
Author-year citations with natbib and a BibTeX style.

The document class or {lit}`usePackages` loads natbib. The bibliography has its own heading.
Natbib has no full citations, so they are an error that ends with the hint.
-/
def TeXRenderer.natbib
    (name bibStyle : String) (usePackages : List String := []) (hint : String := "")
    : TeXRenderer where
  name
  usePackages
  cite style works locator note? :=
    let keys := works.map (·.key)
    match style with
    | .textual => .ok (TeX.citeWith "citet" keys locator note?)
    | .parenthetical => .ok (TeX.citeWith "citep" keys locator note?)
    | .here => .error (unsupportedStyle name .here #[.textual, .parenthetical] hint)
  bibliography :=
    .raw s!"\\bibliographystyle\{{bibStyle}}\
      \n\\bibliography\{{bibBaseName TeX.bibFileName}}\n"
  bibOptions := { dialect := .bibtex, ascii := true }

/--
Numbered citations with BibTeX's {lit}`\cite` and a BibTeX style.

The bibliography has its own heading. A textual citation is each work's authors followed by its
number, as in {lit}`Knuth [3]`, which is how natbib writes textual citations in numeric styles. The
locator and the note go with the last number. Full citations are an error that ends with the hint.
-/
def TeXRenderer.numbered (name bibStyle : String) (hint : String := "") : TeXRenderer where
  name
  cite style works locator note? :=
    match style with
    | .parenthetical => .ok (TeX.citeWith "cite" (works.map (·.key)) locator note?)
    | .textual =>
      let last := works.size - 1
      let parts :=
        works.mapIdx fun i w =>
          let (locator, note?) := if i == last then (locator, note?) else ({}, none)
          let sep : Output.TeX := if i == 0 then .empty else .text ", "
          sep ++ .text w.authorText ++ .raw "~" ++ TeX.citeWith "cite" #[w.key] locator note?
      .ok (.seq parts)
    | .here => .error (unsupportedStyle name .here #[.textual, .parenthetical] hint)
  bibliography :=
    .raw s!"\\bibliographystyle\{{bibStyle}}\
      \n\\bibliography\{{bibBaseName TeX.bibFileName}}\n"
  bibOptions := { dialect := .bibtex, ascii := true }

/-- Author-year citations with biblatex and biber. -/
def TeXRenderer.biblatex : TeXRenderer := {
  TeXRenderer.biblatexStyle "authoryear" (heading := false) with
  name := "biblatex"
}

/-- Author-year citations with biblatex in TeX and plain author-year citations in HTML. -/
def Renderer.default : Renderer where
  tex? := some .biblatex
  html? := some {}

open Verso.Doc.TeX in
/-- Adds the BibTeX file of the cited references to the files of the TeX output. -/
def addBibFile (t : TeXRenderer) : TeXT AnyStem (BuildLogT IO) Unit := do
  if (← get).extraFiles.contains t.bibFileName then return
  let st ← Verso.Doc.TeX.state
  let entries :=
    (citedNames st).filterMap fun name =>
      (citedReference? st name).map (·.toBibTeX (citedTeXKey st name) t.bibOptions)
  modify fun s => {
    s with
    extraFiles := s.extraFiles.insert t.bibFileName (intercalate "\n" entries)
  }

/-- A human-readable list, as in {lit}`A, B and C`. -/
private def andList (items : Array Output.Html) : Output.Html :=
  match items.back? with
  | none => .empty
  | some last =>
    if items.size == 1 then last else joinHtml (.text ", ") items.pop ++ .text " and " ++ last

open Verso.Doc.TeX (inFragile) in
/-- The descriptor of citations for a renderer. Traversal is the same for every renderer. -/
def citeDescr (r : Renderer) : InlineDescr where
  traverse id data _ := do
    let .ok (refs, _, locator, _) := CiteData.fromJson? data
      | reportError s!"Failed to deserialize citation: {data.compress}"; return none
    let ctxt ← read
    -- Each citation of a work asks for a tag of its own, numbered by its position among the work's
    -- citations, so that assigning it doesn't search past the tags of earlier citations.
    let hint ←
      match refs[0]? with
      | some (name, reference) =>
        let st ← get
        let name := canonicalName st name reference
        let i := usePosition st name id
        pure (if i == 0 then s!"--citation-{name}" else s!"--citation-{name}-{i + 1}")
      | none => pure "--citation"
    discard <| generatedTag id ctxt.path hint
    -- The details of each reference are shown in a popover, and in a margin note when the renderer
    -- has them.
    for i in 0...refs.size do
      discard <| generatedTag (← partId id s!"details-{i}") ctxt.path s!"{hint}-details-{i}"
      if r.html?.any (·.marginNotes) then
        discard <| generatedTag (← partId id s!"note-{i}") ctxt.path s!"{hint}-note-{i}"
    let link := (← get).externalTags[id]?
    let (chapter, «section») := citeHeadings ctxt
    for (name, reference) in refs do
      modify (recordCitation · name reference {
        id
        link
        chapter
        «section»
        locator := locator.getD {}
      })
    pure none
  usePackages := (r.tex?.map (·.usePackages)).getD []
  preamble := (r.tex?.map (·.preamble)).getD []
  toTeX :=
    r.tex?.map fun t => fun go _ data content => do
      let .ok (refs, style, locator, allow) := CiteData.fromJson? data
        | reportError s!"Failed to deserialize citation: {data.compress}"; return .empty
      reportImportErrors refs allow
      addBibFile t
      -- The note is an optional argument of a command, where verbatim text doesn't work.
      let note? ←
        if content.isEmpty then pure none else some <$> (.seq <$> inFragile (content.mapM go))
      let st ← Verso.Doc.TeX.state
      reportConflicts st refs
      let works :=
        refs.map fun (name, reference) => {
          key := citedTeXKey st (canonicalName st name reference)
          authorText := reference.authorText
        }
      match t.cite style works (locator.getD {}) note? with
      | .ok tex => pure tex
      | .error e => reportError e; pure .empty
  extraCss := if r.html?.any (·.marginNotes) then [css, Marginalia.css] else [css]
  extraJs := if r.html?.any (·.marginNotes) then [Marginalia.js] else {}
  toHtml :=
    r.html?.map fun h =>
      open Verso.Output.Html Doc.Html.HtmlT in
      fun go id data content => do
        let .ok (refs, style, locator, allow) := CiteData.fromJson? data
          | reportError s!"Failed to deserialize citation: {data.compress}"; return .empty
        reportImportErrors refs allow
        let st ← state
        reportConflicts st refs
        let some anchor := st.externalTags[id]?.map (·.htmlId.toString)
          | reportError "A citation lacks its link target"; return .empty
        let locator := locator.getD {}
        let note? : Option Output.Html ←
          if content.isEmpty then pure none else some <$> (.seq <$> content.mapM go)
        -- The year suffix and the address of the bibliography entry of each reference.
        let bibliography := bibliographyLink? st
        let info :=
          refs.map fun (name, reference) =>
            let entry? := bibliographyEntry? st (canonicalName st name reference)
            (
              entry?.map (·.yearSuffix) |>.getD "",
              do referenceHref (← bibliography) (← entry?).htmlId
            )
        let entries ←
          (refs.zip info).mapIdxM fun i ((_, reference), (suffix, _)) =>
            reference.toHtml go suffix
              (popoverId? := (st.partHtmlId? id s!"details-{i}").map (·.toString))
        -- Navigation copies, such as a table of contents, show the citation's text without its
        -- identifier, links and details.
        match style with
        | .here =>
          let extra : Array Output.Html :=
            (locator.text?.map fun t => (.text t : Output.Html)).toArray ++ note?.toArray
          let extra : Output.Html :=
            extra.foldl (init := .empty) fun out part => out ++ .text ", " ++ part
          let plain ←
            refs.mapIdxM fun i (_, reference) =>
              Reference.entryHtml go reference (info[i]?.map (·.1) |>.getD "") (links := false)
          pure <|
            Hoist.suppressible "navigation" html%{<span id={anchor}>{andList entries}{extra}</span>}
              (fallback := andList plain ++ extra)
        | _ =>
          let item (href? : Option String) (reference : Reference) (suffix : String) :=
            inTextItem style {
              authorText := reference.authorText
              year := reference.yearText ++ suffix
              href?
            }
          let items :=
            (refs.zip info).map fun ((_, reference), (suffix, href?)) => item href? reference suffix
          let plainItems :=
            (refs.zip info).map fun ((_, reference), (suffix, _)) => item none reference suffix
          let cite := inTextCitation style items locator note?
          let notes :=
            if h.marginNotes then
              entries.mapIdx fun i entry =>
                match st.partHtmlId? id s!"note-{i}" with
                | some noteId => Marginalia.html entry noteId.toString
                | none => entry
            else
              #[]
          pure <|
            Hoist.suppressible "navigation" (html%{<span id={anchor}>{cite}</span>} ++ .seq notes)
              (fallback := inTextCitation style plainItems locator note?)

/-- The descriptor of bibliographies for a renderer. -/
def bibliographyDescr (r : Renderer) : BlockDescr where
  init st :=
    st
      |>.setDomainTitle citedWorkDomain "Cited works"
      |>.setDomainDescription citedWorkDomain "The works that the document cites"
  traverse id _ _ := do
    let path := (← read).path
    discard <| generatedTag id path "--works-cited"
    modify (setBibliography · id)
    -- Citations read their entries' year suffixes and identifiers from the state.
    tagBibliographyEntries id path (citationState (← get)).references
    pure none
  usePackages := (r.tex?.map (·.usePackages)).getD []
  preamble := (r.tex?.map (·.preamble)).getD []
  toTeX :=
    r.tex?.map fun t => fun _ _ _ _ _ => do
      addBibFile t
      pure t.bibliography
  extraCss := [css]
  toHtml :=
    r.html?.map fun _ =>
      open Verso.Output.Html Doc.Html.HtmlT in
      fun goI _ id _ _ => do
        let st ← state
        -- Each entry has the identifier that traversal reserved for it.
        let references :=
          (citationState st).references.map fun r =>
            match bibliographyEntry? st r.label with
            | some entry => { r with htmlId := entry.htmlId }
            | none => r
        let list ←
          worksCited references
            (fun reference =>
              reference.reference.toHtml goI reference.yearSuffix
                (popoverId? :=
                  (st.partHtmlId? id (entryDetailsPart reference.label)).map (·.toString)))
            (fun use => st.resolveId use.id |>.map (·.relativeLink))
        match st.externalTags[id]? with
        | some link => pure html%{<div id={link.htmlId.toString}>{list}</div>}
        | none => pure list

end Citation

/--
A citation of references, each with the name that it is cited under.

With {lit}`allowImportErrors`, references that couldn't be imported completely render with only the
parts of their fields that were understood, and with a warning instead of an error.
-/
def Inline.cite
    (refs : Array (Lean.Name × Reference)) (style : Citation.Style)
    (locator : Option Citation.Locator := none) (allowImportErrors : Bool := false)
    : Inline where
  name := `Verso.Stem.Inline.cite
  data := Citation.CiteData.toJson (refs, style, locator, allowImportErrors)

/-- The bibliography: the list of the works that the document cites. -/
def Block.bibliography : Block where
  name := `Verso.Stem.Block.bibliography

/-- Citations in every STEM genre use the default renderer. -/
@[inline_extension Inline.cite]
def Inline.cite.descr : InlineDescr := Citation.citeDescr .default

/-- Bibliographies in every STEM genre use the default renderer. -/
@[block_extension Block.bibliography]
def Block.bibliography.descr : BlockDescr := Citation.bibliographyDescr .default

end
