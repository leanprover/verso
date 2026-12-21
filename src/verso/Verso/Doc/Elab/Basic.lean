/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen, Rob Simmons
-/
module
public import Verso.Doc
public import Verso.Doc.SourceRange

open Lean

open Std (HashMap HashSet)

set_option doc.verso true

namespace Verso.Doc.Elab

public inductive TOC where
  -- `rangeSyntax` anchors the whole document-symbol/folding range, while `selectionSyntax`
  -- is what document-symbol clients should select, usually the visible title.
  | mk (title : String) (rangeSyntax : Syntax) (selectionSyntax : Syntax) (endPos : String.Pos.Raw) (children : Array TOC)
  | included (name : Ident)
deriving Repr, TypeName, Inhabited

public inductive FinishedPart where
  -- `rangeSyntax` anchors the whole document-symbol/folding range, while `selectionSyntax`
  -- is what document-symbol clients should select, usually the visible title.
  | mk (rangeSyntax : Syntax) (selectionSyntax : Syntax) (expandedTitle : Array (TSyntax `term)) (titlePreview : String) (metadata : Option (TSyntax `term)) (blocks : Array (TSyntax `term)) (subParts : Array FinishedPart) (endPos : String.Pos.Raw)
    /-- A name representing a value of type {lean}`VersoDoc` -/
  | included (name : Ident)
deriving Repr, BEq

/--
From a finished part, constructs syntax that denotes its {lean}`Part` value. The term of each part's
array of blocks is that of {name}`blocksTerm`, which by default is the array literal of the blocks.
-/
public partial def FinishedPart.toSyntax [Monad m] [MonadQuotation m]
    (genre : TSyntax `term)
    (blocksTerm : Array (TSyntax `term) → m Term := fun blocks => do
      -- Adding type annotations works around a limitation in list and array elaboration, where
      -- intermediate let bindings introduced by "chunking" the elaboration may fail to infer types
      let typedBlocks ← blocks.mapM fun b => `(($b : Block $genre))
      `(#[$typedBlocks,*]))
    : FinishedPart → m Term
  | .mk _rangeStx _selectionStx titleInlines titleString metadata blocks subParts _endPos => do
    let subStx ← subParts.mapM (toSyntax genre blocksTerm)
    let metaStx ←
      match metadata with
      | none => ``(none)
      | some stx => ``(some $stx)
    let metaStx ← ``(($metaStx : Option (Verso.Doc.Genre.PartMetadata $genre)))
    ``(Part.mk #[$titleInlines,*] $(quote titleString) $metaStx $(← blocksTerm blocks)
      #[$subStx,*])
  | .included name => ``(VersoDoc.toPart $name)

/-- Replace a finished part's metadata, preserving its source-range anchors and contents. -/
public def FinishedPart.withMetadata (metadata : Option (TSyntax `term)) : FinishedPart → FinishedPart
  | .mk rangeSyntax selectionSyntax expandedTitle titlePreview _ blocks subParts endPos =>
    .mk rangeSyntax selectionSyntax expandedTitle titlePreview metadata blocks subParts endPos
  | .included name => .included name

/--
Validate the source ranges stored in a TOC entry before it reaches the LSP handlers.

This is only a validation gate; it does not rewrite the stored syntax. The document-symbol and
folding handlers later convert these syntax values with Lean's standard {lit}`FileMap.lspRangeOfStx?`
helper. Checking here keeps malformed source provenance from reaching clients that may reject a
whole response if any emitted range is invalid.
-/
private def requireValidTOCRanges (title : String) (rangeStx selectionStx : Syntax)
    (endPos : String.Pos.Raw) : Syntax × Syntax :=
  let range := requireSyntaxRange s!"TOC syntax for '{title}'" rangeStx
  -- The full part range starts at `rangeStx` and ends at `endPos`, because section contents extend
  -- beyond the heading syntax.
  let selectionStx := requireSyntaxWithContainedRange s!"TOC selection syntax for '{title}'"
    range.start endPos selectionStx
  (rangeStx, selectionStx)

public partial def FinishedPart.toTOC : FinishedPart → TOC
  | .mk rangeStx selectionStx _titleInlines titleString _metadata _blocks subParts endPos =>
    let (rangeStx, selectionStx) := requireValidTOCRanges titleString rangeStx selectionStx endPos
    .mk titleString rangeStx selectionStx endPos (subParts.map toTOC)
  | .included name => .included name


/-- Shows a persistent array as the array of its elements. -/
private local instance [Repr α] : Repr (PersistentArray α) where
  reprPrec a n := reprPrec a.toArray n

/--
Information describing a part still under construction.

During elaboration, the current position in the document is
represented by a stack of these frames, with each frame representing a
layer of document section nesting. As the Verso document elaborator
encounters new headers, stack frames are pushed and popped as
indicated by the header's level.
-/
public structure PartFrame where
  /-- Syntax whose start anchors the whole document-symbol/folding range. -/
  rangeSyntax : Syntax
  /-- Syntax selected by document-symbol clients, usually the visible title. -/
  selectionSyntax : Syntax
  expandedTitle : Option (String × Array (TSyntax `term)) := none
  metadata : Option (TSyntax `term)
  /--
  The blocks of the part represented by this frame, in document order. Frames that are saved at
  different points of the part share the blocks that they have in common.
  -/
  blocks : PersistentArray (TSyntax `term)
  /--
  The sibling parts at the same nesting level as the part represented by this frame. These siblings
  are earlier in the document and have the same parent.
  -/
  priorParts : PersistentArray FinishedPart
deriving Repr, Inhabited

/-- Turn an previously active {name}`PartFrame` into a {name}`FinishedPart`. -/
public def PartFrame.close (fr : PartFrame) (endPos : String.Pos.Raw) : FinishedPart :=
  let (titlePreview, titleInlines) := fr.expandedTitle.getD ("<anonymous>", #[])
  .mk fr.rangeSyntax fr.selectionSyntax titleInlines titlePreview fr.metadata fr.blocks.toArray
    fr.priorParts.toArray endPos


/-- A link or footnote definition in a document. -/
public structure DocDef (α : Type) where
  /-- The syntax of the defined label. -/
  labelStx : Lean.Doc.VersoRefName
  /-- The defined value. -/
  val : α
  /-- The name of the file that contains the definition. -/
  fileName : String
  /-- The position of the definition's label in its file. -/
  position : Position
deriving Repr

/-- The uses of a link or footnote label in a document. -/
public structure DocUses where
  /--
  The syntax of each use of the label, in order of elaboration. States that are saved at different
  points of the document share the uses that they have in common.
  -/
  useSites : PersistentArray Syntax := {}
deriving Repr

public def DocUses.add (uses : DocUses) (loc : Syntax) : DocUses := {uses with useSites := uses.useSites.push loc}


/--
Information available while constructing a part. It extends {name}`PartFrame`
because that data represents the current frame. The field
{name (full := PartContext.parents)}`parents` represents other parts above
us in the hierarchy that are still being built.
-/
public structure PartContext extends PartFrame where
  parents : Array PartFrame
deriving Repr, Inhabited

/--
The current nesting level is the number of frames in the stack of parent
parts being built.
-/
public def PartContext.level (ctxt : PartContext) : Nat := ctxt.parents.size

/--
Closes the current part. The resulting {name}`FinishedPart` is appended to
{name (full := PartFrame.priorParts)}`priorParts`, and
the top of the stack of our parents becomes the current frame. Returns
{name}`none` if there are no parents.
-/
public def PartContext.close (ctxt : PartContext) (endPos : String.Pos.Raw) : Option PartContext := do
  let fr ← ctxt.parents.back?
  pure {
    parents := ctxt.parents.pop,
    blocks := fr.blocks,
    rangeSyntax := fr.rangeSyntax,
    selectionSyntax := fr.selectionSyntax,
    expandedTitle := fr.expandedTitle,
    metadata := fr.metadata
    priorParts := fr.priorParts.push <| ctxt.toPartFrame.close endPos
  }

/--
Makes the frame {name}`fr` the current frame. The former current frame is saved to the stack.
-/
public def PartContext.push (ctxt : PartContext) (fr : PartFrame) : PartContext := ⟨fr, ctxt.parents.push ctxt.toPartFrame⟩


/-- Distinguishes links from footnotes. -/
public inductive DocRefKind where
  | link
  | footnote
deriving Repr, BEq, Inhabited

/--
Custom info tree data for one definition or use of a link or footnote. The info node's syntax is
the label in the definition or use.
-/
public structure DocRefInfo where
  kind : DocRefKind
  label : String
  /--
  The start of the document that contains the definition or use. It identifies the document within
  its file.
  -/
  documentPos? : Option String.Pos.Raw
  /-- {lean}`true` for a definition, and {lean}`false` for a use. -/
  isDef : Bool
deriving TypeName, Repr

/-- Whether two definitions or uses are of the same link or footnote of the same document. -/
public def DocRefInfo.sameRef (r1 r2 : DocRefInfo) : Bool :=
  r1.kind == r2.kind && r1.label == r2.label && r1.documentPos? == r2.documentPos?

/-- Custom info tree data to save the locations and identities of lists -/
public structure DocListInfo where
  bullets : Array Syntax
  items : Array Syntax
deriving Repr, TypeName
