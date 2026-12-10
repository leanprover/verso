/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Lsp.Basic
public import Lean.Data.Lsp.Utf16
public import VersoGen.Doc.Concretize

set_option doc.verso true

/-!
What the language server should report for a generated document when it is opened, derived from
the surface document and its concretized text. The language server checks compare the server's
answers with these expectations.
-/

namespace VersoGen.Server

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre

open Lean

attribute [local grind →] Array.sizeOf_lt_of_mem Block.sizeOf_lt_of_mem_innerBlocks

/--
The name and the detail of the document symbol of a {lit}`lean` code block or a {lit}`docstring`
command.
-/
public structure CodeSymbol where
  name : String
  detail : String
deriving BEq, Repr, Inhabited

/--
A part's title, the document symbols of the {lit}`lean` code blocks and {lit}`docstring` commands
in its blocks, and the part trees of its sub-parts.
-/
public structure PartTree where
  title : String
  code : Array CodeSymbol
  subParts : Array PartTree
deriving BEq, Repr, Inhabited

/--
The names and details of the document symbols of some blocks, at any depth. The names of the
symbols of {lit}`lean` code blocks come from the blocks' first lines, shortened to 20 characters and
`…`. Their detail is {lit}`Lean code`, with {lit}`(hidden)` for blocks hidden with `-show`,
{lit}`(error)` for blocks that expect an error with `+error`, and {lit}`(hidden, error)` for both. The
names of the symbols of {lit}`docstring` commands come from the commands' arguments, and their
detail is {lit}`Documentation`.
-/
def codeSymbols (bs : Array (Block ι)) : Array CodeSymbol :=
  bs.flatMap ofBlock
where
  /-- The names and details of the document symbols of a block and the blocks in it. -/
  ofBlock (b : Block ι) : Array CodeSymbol :=
    match b with
    | .code _ "lean" args lines =>
      let first := (lines[0]?.map (·.text)).getD ""
      let name := if first.length > 20 then (first.take 20).copy ++ "…" else first
      let flags := args.splitOn " "
      let detail := match flags.contains "-show", flags.contains "+error" with
        | true, true => "Lean code (hidden, error)"
        | false, true => "Lean code (error)"
        | true, false => "Lean code (hidden)"
        | false, false => "Lean code"
      #[{ name, detail }]
    | .command _ "docstring" args => #[{ name := args, detail := "Documentation" }]
    | b => b.innerBlocks.attach.flatMap fun ⟨c, _⟩ => ofBlock c
  decreasing_by grind

public def partTree (part : Part ι) : PartTree :=
  .mk part.title (codeSymbols part.blocks) (part.subParts.map partTree)
decreasing_by cases part; grind

/-- A folding range that the language server is expected to report, by lines counted from 0. -/
public structure Fold where
  /-- The range's kind, if it has one. -/
  kind? : Option String := none
  startLine : Nat
  endLine : Nat
  /-- What produces the range, for reports. -/
  source : String
deriving BEq, Repr, Inhabited

/--
The folding ranges of a document, as Verso and Lean report them:
* one for each part that spans more than one line, from its header to the line before its end
* one for each code block, directive, blockquote, list, description list and metadata block, at any
  depth
* one for each list and description list for each of its items, over its lines
* one for the imports and {lit}`open` commands
* one region for each top-level paragraph, code block, directive, blockquote, list and description
  list that spans more than one line, and for each metadata block
* one of kind {lit}`proof` for each proof in a code block that spans more than one line, from the
  line where its declaration's header ends to its last line
-/
public def expectedFolds (p : GenreProfile) (doc : Part ι) : Array Fold := Id.run do
  -- The number of lines, counting the empty line after the final line break
  let lineCount := ((concretizeDocument p doc).split '\n').fold (init := 0) fun i _ => i + 1
  let eof := lineCount - 1
  let lineRanges := layout p doc
  let parts := lineRanges.filter fun s => s.node matches .part .. && !s.isMetadata
  let mut out : Array Fold := #[]
  -- Parts, from the header to the line before the start of the next part that isn't in it
  for (s, i) in parts.zipIdx do
    let stop := (parts.extract (i + 1) |>.find? (·.depth ≤ s.depth) |>.map (·.first)).getD eof
    if stop - 1 > s.first then
      out := out.push { startLine := s.first, endLine := stop - 1, source := "part" }
  for s in lineRanges do
    let topLevel := s.topLevel
    if s.isMetadata then
      let region : Fold :=
        { kind? := some "region", startLine := s.first, endLine := s.last, source := "command" }
      out := out.push { startLine := s.first, endLine := s.last, source := "metadata" }
      out := out.push region
      continue
    match s.node with
    | .block (.code ..) | .block (.directive ..) | .block (.blockquote ..) =>
      out := out.push { startLine := s.first, endLine := s.last, source := "syntax" }
      if topLevel && s.first < s.last then
        let region : Fold :=
          { kind? := some "region", startLine := s.first, endLine := s.last, source := "command" }
        out := out.push region
    | .block (.dl ..) | .block (.ul ..) | .block (.ol ..) =>
      out := out.push { startLine := s.first, endLine := s.last, source := "syntax" }
      let list : Fold := { startLine := s.first, endLine := s.last, source := "list" }
      out := out ++ Array.replicate s.node.children.size list
      if topLevel && s.first < s.last then
        let region : Fold :=
          { kind? := some "region", startLine := s.first, endLine := s.last, source := "command" }
        out := out.push region
    | .block (.para ..) =>
      if topLevel && s.first < s.last then
        let region : Fold :=
          { kind? := some "region", startLine := s.first, endLine := s.last, source := "command" }
        out := out.push region
    | _ => pure ()
    -- A code block's contents start on the line after its fence.
    if let .block (.code _ name args contents) := s.node then
      let text := contents.map (·.text)
      for (first, last) in ((p.codeBlock? name args).map (·.content.proofs text)).getD #[] do
        if first < last then
          let proof : Fold := { kind? := some "proof", startLine := s.first + 1 + first,
                                endLine := s.first + 1 + last, source := "proof" }
          out := out.push proof
  -- The imports and `open` commands
  let headerEnd := (p.header.zipIdx.filter (!·.1.isEmpty)).back?.map (·.2) |>.getD 0
  let imports : Fold :=
    { kind? := some "imports", startLine := 0, endLine := headerEnd, source := "imports" }
  return #[imports] ++ out

/--
A position in a document's text with the proof state expected from the language server there.
-/
public structure ExpectedProofState where
  position : Lsp.Position
  /--
  The proof state's goals in the form of the {lit}`goals` of a response to {lit}`$/lean/plainGoal`.
  -/
  goals : Array String
deriving BEq, Repr, Inhabited

/--
The positions in a document's code blocks where Lean's language server shows a proof state, with
that proof state, as the code blocks' contents in the genre profile {name}`p` give them. The
positions are in the document's concretized text, in document order.
-/
public def expectedProofStates (p : GenreProfile) (doc : Part ι) : Array ExpectedProofState :=
  let fileMap := FileMap.ofString (concretizeDocument p doc)
  (layout p doc).flatMap fun s =>
    match s.node with
    | .block (.code _ name args contents) =>
      let sites := ((p.codeBlock? name args).map
        (·.content.proofStates (contents.map (·.text)))).getD #[]
      contents.zipIdx.flatMap fun (line, i) =>
        -- Line `i` of the contents is line `s.first + 1 + i` of the text, which ends with the
        -- contents' line and a line break.
        let nextLine := fileMap.lspPosToUtf8Pos ⟨s.first + 2 + i, 0⟩
        let textStart := nextLine.byteIdx - 1 - line.text.utf8ByteSize
        (sites.filter (·.line == i)).map fun site =>
          let pos : String.Pos.Raw := ⟨textStart + site.pos.byteIdx⟩
          { position := fileMap.utf8PosToLspPos pos, goals := site.goals }
    | _ => #[]

/--
The lines of a document's text, counted from 0 and in order, on which its elaboration reports an
error, once for each error, as the code blocks' contents in the genre profile {name}`p` give them.
-/
public def expectedErrors (p : GenreProfile) (doc : Part ι) : Array Nat :=
  let lines := (layout p doc).flatMap fun s =>
    match s.node with
    | .block (.code _ name args contents) =>
      -- A code block's contents start on the line after its fence.
      ((p.codeBlock? name args).map (·.content.errors (contents.map (·.text)))).getD #[] |>.map
        (s.first + 1 + ·)
    | _ => #[]
  lines.qsort (· < ·)

/-- A link or footnote label, with the ranges of its definition and uses in a document's text. -/
public structure LabelRanges where
  label : String
  isFootnote : Bool
  definition : Lsp.Range
  uses : Array Lsp.Range
deriving Repr, Inhabited

/-- The positions at which a pattern starts in a text, in order. -/
def matchStarts (text pattern : String) : Array String.Pos.Raw :=
  (String.Slice.Pattern.ToForwardSearcher.toSearcher pattern text.toSlice).fold (init := #[])
    fun starts step =>
      match step with
      | .matched start _ => starts.push start.offset
      | .rejected .. => starts

/--
The definitions and uses of a document's link and footnote labels, found in its concretized text.
-/
public def labelRanges (p : GenreProfile) (doc : Part ι) : Array LabelRanges := Id.run do
  let text := concretizeDocument p doc
  let fileMap := FileMap.ofString text
  let labelRange (start : String.Pos.Raw) (label : String) : Lsp.Range :=
    ⟨fileMap.utf8PosToLspPos start, fileMap.utf8PosToLspPos (start + label)⟩
  let defs := doc.defs
  let mut out := #[]
  for (labels, isFootnote) in [(defs.links, false), (defs.footnotes, true)] do
    for label in labels.reverse do
      let defOpener := if isFootnote then "[^" else "["
      let useOpener := if isFootnote then "[^" else "]["
      let defStarts := matchStarts text (defOpener ++ label ++ "]:")
      let useStarts :=
        matchStarts text (useOpener ++ label ++ "]") |>.filter (!defStarts.contains ·)
      if let some d := defStarts.back? then
        let definition := labelRange (d + defOpener) label
        let uses := useStarts.map fun u => labelRange (u + useOpener) label
        out := out.push { label, isFootnote, definition, uses }
  return out
