/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json.FromToJson

set_option doc.verso true

/-!
Surface documents, which describe Verso documents as authors write them, with the shape of Verso's
concrete syntax. Verso's own document types describe elaborated documents, and surface
documents describe the source that elaboration starts from: the extensions that a document uses
appear by name, and genre-specific content doesn't appear. The generator makes, edits and
concretizes surface documents, and each one describes a document that parses.

The nodes of a surface document are its parts, blocks, list items and description list items. Every
node, inline and code block line has a node ID of the types' parameter: {lean}`Unit` in surface
documents without node IDs, and {lit}`NodeId` in those with them.
-/

namespace VersoGen.Doc.SurfaceDoc

open Lean

attribute [local grind →] Array.sizeOf_lt_of_mem

/-- Where a link points. -/
public inductive LinkTarget where
  /-- A URL, as in {lit}`[text](url)`. -/
  | url (url : String)
  /-- A link definition, as in {lit}`[text][label]`. -/
  | ref (label : String)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
The type of the numbers assigned as node IDs.
-/
public abbrev NodeId := Nat

/-- An inline. Every constructor's first argument is the inline's node ID. -/
public inductive Inline (ι : Type) where
  | text (id : ι) (str : String)
  | emph (id : ι) (content : Array (Inline ι))
  | bold (id : ι) (content : Array (Inline ι))
  | link (id : ι) (content : Array (Inline ι)) (target : LinkTarget)
  /--
  A role. Roles whose content is a single inline code element are concretized with the code
  directly after their names and arguments.
  -/
  | role (id : ι) (name args : String) (content : Array (Inline ι))
  | image (id : ι) (alt url : String)
  | code (id : ι) (str : String)
  /-- A footnote use: the label of a footnote definition. -/
  | footnote (id : ι) (label : String)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A line of a code block, with its node ID. -/
public structure Line (ι : Type) where
  id : ι
  text : String
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A list item: its node ID and its blocks. -/
public structure ItemOf (ι β : Type) where
  id : ι
  blocks : Array β
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A description list item: its node ID, its term and its blocks. -/
public structure DescItemOf (ι β : Type) where
  id : ι
  term : Array (Inline ι)
  blocks : Array β
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A block. Every constructor's first argument is the block's node ID. -/
public inductive Block (ι : Type) where
  | para (id : ι) (content : Array (Inline ι))
  | ul (id : ι) (items : Array (ItemOf ι (Block ι)))
  | ol (id : ι) (items : Array (ItemOf ι (Block ι)))
  | dl (id : ι) (items : Array (DescItemOf ι (Block ι)))
  | blockquote (id : ι) (blocks : Array (Block ι))
  | directive (id : ι) (name args : String) (blocks : Array (Block ι))
  | code (id : ι) (name args : String) (lines : Array (Line ι))
  | command (id : ι) (name args : String)
  | linkDef (id : ι) (label url : String)
  | footnoteDef (id : ι) (label : String) (content : Array (Inline ι))
deriving ToJson, FromJson, BEq, Repr, Inhabited

public abbrev Item (ι : Type) := ItemOf ι (Block ι)

public abbrev DescItem (ι : Type) := DescItemOf ι (Block ι)

/-- A part: its title, metadata fields, blocks and sub-parts. The document itself is a part. -/
public structure Part (ι : Type) where
  id : ι
  title : String
  /-- The metadata fields, as names and values in Lean source. -/
  metadata : Array (String × String) := #[]
  blocks : Array (Block ι) := #[]
  subParts : Array (Part ι) := #[]
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
A part, a block, a list item or a description list item. These are what the zipper focuses on and
what sibling edits insert.
-/
public inductive Node (ι : Type) where
  | part (part : Part ι)
  | block (block : Block ι)
  | item (item : Item ι)
  | descItem (item : DescItem ι)
deriving ToJson, FromJson, BEq, Repr, Inhabited

public def Inline.id : Inline ι → ι
  | .text i _ | .emph i _ | .bold i _ | .link i .. | .role i .. | .image i .. | .code i _
  | .footnote i _ => i

public def Block.id : Block ι → ι
  | .para i _ | .ul i _ | .ol i _ | .dl i _ | .blockquote i _ | .directive i .. | .code i ..
  | .command i .. | .linkDef i .. | .footnoteDef i .. => i

namespace Node

public def id : Node ι → ι
  | .part p => p.id
  | .block b => b.id
  | .item i => i.id
  | .descItem i => i.id

/-- The nodes directly in a node. Parts' blocks come before their sub-parts. -/
public def children : Node ι → Array (Node ι)
  | .part p => p.blocks.map .block ++ p.subParts.map .part
  | .block b =>
    match b with
    | .ul _ items | .ol _ items => items.map .item
    | .dl _ items => items.map .descItem
    | .blockquote _ bs | .directive (blocks := bs) .. => bs.map .block
    | _ => #[]
  | .item i => i.blocks.map .block
  | .descItem i => i.blocks.map .block

end Node

/-!
# Surface Documents Without Node IDs

The namespace {lit}`Unidentified` has the surface document types at {lean}`Unit` under the same
names. Each constructor has a counterpart of the same name without the node ID, which also works as
a pattern. With an expected type from this namespace, {lit}`.para c` is a paragraph without node
IDs.
-/

namespace Unidentified

public abbrev Inline := SurfaceDoc.Inline Unit

public abbrev Line := SurfaceDoc.Line Unit

public abbrev Block := SurfaceDoc.Block Unit

public abbrev Item := SurfaceDoc.Item Unit

public abbrev DescItem := SurfaceDoc.DescItem Unit

public abbrev Part := SurfaceDoc.Part Unit

public abbrev Node := SurfaceDoc.Node Unit

@[match_pattern] public abbrev Inline.text (str : String) : Inline := SurfaceDoc.Inline.text () str

@[match_pattern] public abbrev Inline.emph (content : Array Inline) : Inline :=
  SurfaceDoc.Inline.emph () content

@[match_pattern] public abbrev Inline.bold (content : Array Inline) : Inline :=
  SurfaceDoc.Inline.bold () content

@[match_pattern] public abbrev Inline.link (content : Array Inline) (target : LinkTarget) :
    Inline :=
  SurfaceDoc.Inline.link () content target

@[match_pattern] public abbrev Inline.role (name args : String) (content : Array Inline) : Inline :=
  SurfaceDoc.Inline.role () name args content

@[match_pattern] public abbrev Inline.image (alt url : String) : Inline :=
  SurfaceDoc.Inline.image () alt url

@[match_pattern] public abbrev Inline.code (str : String) : Inline := SurfaceDoc.Inline.code () str

@[match_pattern] public abbrev Inline.footnote (label : String) : Inline :=
  SurfaceDoc.Inline.footnote () label

@[match_pattern] public abbrev Line.mk (text : String) : Line := SurfaceDoc.Line.mk () text

@[match_pattern] public abbrev Item.mk (blocks : Array Block) : Item := ItemOf.mk () blocks

@[match_pattern] public abbrev DescItem.mk (term : Array Inline) (blocks : Array Block) :
    DescItem :=
  DescItemOf.mk () term blocks

@[match_pattern] public abbrev Block.para (content : Array Inline) : Block :=
  SurfaceDoc.Block.para () content

@[match_pattern] public abbrev Block.ul (items : Array Item) : Block := SurfaceDoc.Block.ul () items

@[match_pattern] public abbrev Block.ol (items : Array Item) : Block := SurfaceDoc.Block.ol () items

@[match_pattern] public abbrev Block.dl (items : Array DescItem) : Block :=
  SurfaceDoc.Block.dl () items

@[match_pattern] public abbrev Block.blockquote (blocks : Array Block) : Block :=
  SurfaceDoc.Block.blockquote () blocks

@[match_pattern] public abbrev Block.directive (name args : String) (blocks : Array Block) :
    Block :=
  SurfaceDoc.Block.directive () name args blocks

@[match_pattern] public abbrev Block.code (name args : String) (lines : Array Line) : Block :=
  SurfaceDoc.Block.code () name args lines

@[match_pattern] public abbrev Block.command (name args : String) : Block :=
  SurfaceDoc.Block.command () name args

@[match_pattern] public abbrev Block.linkDef (label url : String) : Block :=
  SurfaceDoc.Block.linkDef () label url

@[match_pattern] public abbrev Block.footnoteDef (label : String) (content : Array Inline) :
    Block :=
  SurfaceDoc.Block.footnoteDef () label content

/-- A part without node IDs, with the other fields of {name}`SurfaceDoc.Part` as arguments. -/
@[match_pattern] public abbrev Part.mk (title : String) (metadata : Array (String × String) := #[])
    (blocks : Array Block := #[]) (subParts : Array Part := #[]) : Part :=
  SurfaceDoc.Part.mk () title metadata blocks subParts

@[match_pattern] public abbrev Node.part (part : Part) : Node := SurfaceDoc.Node.part part

@[match_pattern] public abbrev Node.block (block : Block) : Node := SurfaceDoc.Node.block block

@[match_pattern] public abbrev Node.item (item : Item) : Node := SurfaceDoc.Node.item item

@[match_pattern] public abbrev Node.descItem (item : DescItem) : Node :=
  SurfaceDoc.Node.descItem item

end Unidentified

/-! # Node IDs -/

/-- Replaces the node IDs of an inline and of the inlines in it, in document order. -/
public def Inline.mapIdsM [Monad m] (f : α → m β) : Inline α → m (Inline β)
  | .text id s => return .text (← f id) s
  | .emph id c => return .emph (← f id) (← c.attach.mapM fun ⟨x, _⟩ => x.mapIdsM f)
  | .bold id c => return .bold (← f id) (← c.attach.mapM fun ⟨x, _⟩ => x.mapIdsM f)
  | .link id c t => return .link (← f id) (← c.attach.mapM fun ⟨x, _⟩ => x.mapIdsM f) t
  | .role id name args c =>
    return .role (← f id) name args (← c.attach.mapM fun ⟨x, _⟩ => x.mapIdsM f)
  | .image id alt url => return .image (← f id) alt url
  | .code id s => return .code (← f id) s
  | .footnote id label => return .footnote (← f id) label

public def Line.mapIdsM [Monad m] (f : α → m β) (l : Line α) : m (Line β) :=
  return { l with id := ← f l.id }

/-- Replaces the node IDs of a block and of everything in it, in document order. -/
public def Block.mapIdsM [Monad m] (f : α → m β) : Block α → m (Block β)
  | .para id c => return .para (← f id) (← c.mapM (·.mapIdsM f))
  | .ul id items =>
    return .ul (← f id) (← items.attach.mapM fun ⟨⟨i, bs⟩, _⟩ => do
      return ⟨← f i, ← bs.attach.mapM fun ⟨b, _⟩ => b.mapIdsM f⟩)
  | .ol id items =>
    return .ol (← f id) (← items.attach.mapM fun ⟨⟨i, bs⟩, _⟩ => do
      return ⟨← f i, ← bs.attach.mapM fun ⟨b, _⟩ => b.mapIdsM f⟩)
  | .dl id items =>
    return .dl (← f id) (← items.attach.mapM fun ⟨⟨i, term, bs⟩, _⟩ => do
      return ⟨← f i, ← term.mapM (·.mapIdsM f), ← bs.attach.mapM fun ⟨b, _⟩ => b.mapIdsM f⟩)
  | .blockquote id bs => return .blockquote (← f id) (← bs.attach.mapM fun ⟨b, _⟩ => b.mapIdsM f)
  | .directive id name args bs =>
    return .directive (← f id) name args (← bs.attach.mapM fun ⟨b, _⟩ => b.mapIdsM f)
  | .code id name args lines => return .code (← f id) name args (← lines.mapM (·.mapIdsM f))
  | .command id name args => return .command (← f id) name args
  | .linkDef id label url => return .linkDef (← f id) label url
  | .footnoteDef id label c => return .footnoteDef (← f id) label (← c.mapM (·.mapIdsM f))
decreasing_by all_goals grind

/-- Replaces the node IDs of a list item and of the blocks in it, in document order. -/
def Item.mapIdsM [Monad m] (f : α → m β) (i : Item α) : m (Item β) :=
  return ⟨← f i.id, ← i.blocks.mapM (·.mapIdsM f)⟩

/--
Replaces the node IDs of a description list item, of its term and of its blocks, in document order.
-/
def DescItem.mapIdsM [Monad m] (f : α → m β) (i : DescItem α) : m (DescItem β) :=
  return ⟨← f i.id, ← i.term.mapM (·.mapIdsM f), ← i.blocks.mapM (·.mapIdsM f)⟩

/-- Replaces the node IDs of a part and of everything in it, in document order. -/
public def Part.mapIdsM [Monad m] (f : α → m β) : Part α → m (Part β)
  | ⟨id, title, metadata, blocks, subParts⟩ =>
    return {
      id := ← f id, title, metadata, blocks := ← blocks.mapM (·.mapIdsM f)
      subParts := ← subParts.attach.mapM fun ⟨p, _⟩ => p.mapIdsM f
    }

/-- Replaces the node IDs of a node and of everything in it, in document order. -/
public def Node.mapIdsM [Monad m] (f : α → m β) : Node α → m (Node β)
  | .part p => .part <$> p.mapIdsM f
  | .block b => .block <$> b.mapIdsM f
  | .item i => .item <$> i.mapIdsM f
  | .descItem i => .descItem <$> i.mapIdsM f

/-- Gives the node ID in the state and advances the state by one. -/
public def nextId : StateM NodeId NodeId := modifyGet fun n => (n, n + 1)

/-- Assigns consecutive node IDs in document order, starting at the state's node ID. -/
public def Part.assignIds (doc : Part Unit) : StateM NodeId (Part NodeId) :=
  doc.mapIdsM fun _ => nextId

/-- Assigns consecutive node IDs in document order, starting at the state's node ID. -/
public def Node.assignIds (n : Node Unit) : StateM NodeId (Node NodeId) :=
  n.mapIdsM fun _ => nextId

/-- Removes the node IDs of a surface document. -/
public def Part.eraseIds (doc : Part ι) : Part Unit := Id.run (doc.mapIdsM fun _ => pure ())

/--
The kinds of surface document blocks that a genre profile and the generator's parameters refer to.
-/
public inductive BlockKind where
  | para | ul | ol | dl | blockquote | directive | code | command | linkDef | footnoteDef
deriving ToJson, FromJson, BEq, Repr, Inhabited, DecidableEq

/-- The kinds of surface document blocks other than link and footnote definitions. -/
public def BlockKind.exceptDefinitions : List BlockKind :=
  [.para, .ul, .ol, .dl, .blockquote, .directive, .code, .command]

public def Block.kind : Block ι → BlockKind
  | .para .. => .para
  | .ul .. => .ul
  | .ol .. => .ol
  | .dl .. => .dl
  | .blockquote .. => .blockquote
  | .directive .. => .directive
  | .code .. => .code
  | .command .. => .command
  | .linkDef .. => .linkDef
  | .footnoteDef .. => .footnoteDef

/-- The blocks directly in a block, through its items for a list. -/
public def Block.innerBlocks : Block ι → Array (Block ι)
  | .ul _ items | .ol _ items => items.flatMap (·.blocks)
  | .dl _ items => items.flatMap (·.blocks)
  | .blockquote _ bs | .directive (blocks := bs) .. => bs
  | _ => #[]

@[local grind! .]
public theorem ItemOf.sizeOf_blocks_lt [SizeOf ι] [SizeOf β] {i : ItemOf ι β} :
    sizeOf i.blocks < sizeOf i := by
  cases i
  grind

@[local grind! .]
public theorem DescItemOf.sizeOf_blocks_lt [SizeOf ι] [SizeOf β] {i : DescItemOf ι β} :
    sizeOf i.blocks < sizeOf i := by
  cases i
  grind

/-- The blocks directly in a block are smaller than it. -/
@[local grind →]
public theorem Block.sizeOf_lt_of_mem_innerBlocks {b c : Block ι} (h : c ∈ b.innerBlocks) :
    sizeOf c < sizeOf b := by
  cases b <;> grind [innerBlocks]

/-- The number of nodes in a block: itself, its items, and the blocks in them. -/
def Block.nodeCount (b : Block ι) : Nat :=
  let sum (ns : Array Nat) := ns.foldl (· + ·) 0
  1 + match b with
    | .ul _ items | .ol _ items =>
      items.foldl (fun n i => n + 1 + sum (i.blocks.map (·.nodeCount))) 0
    | .dl _ items => items.foldl (fun n i => n + 1 + sum (i.blocks.map (·.nodeCount))) 0
    | .blockquote _ bs | .directive (blocks := bs) .. => sum (bs.map (·.nodeCount))
    | _ => 0
decreasing_by all_goals grind

/-- The number of nodes in a part: itself, its blocks, its sub-parts, and the nodes in them. -/
public def Part.nodeCount (p : Part ι) : Nat :=
  1 + p.blocks.foldl (· + ·.nodeCount) 0 + p.subParts.foldl (· + ·.nodeCount) 0
decreasing_by cases p; grind

/-- The number of directives on the longest chain of nested directives in the block's blocks. -/
public def Block.directiveDepth (b : Block ι) : Nat := Id.run do
  let mut v := 0
  for c in b.innerBlocks do
    v := Nat.max v <| (if c matches .directive .. then 1 else 0) + c.directiveDepth
  return v
decreasing_by grind

/-- Link labels and footnote labels, latest first. -/
public structure Refs where
  links : Array String := #[]
  footnotes : Array String := #[]
deriving Inhabited

instance : Append Refs where
  append later earlier := {
    links := later.links ++ earlier.links
    footnotes := later.footnotes ++ earlier.footnotes
  }

/-- The labels of the elements of {name}`rs`, those of later elements first. -/
def Refs.ofArray (rs : Array Refs) : Refs :=
  rs.foldl (fun earlier r => r ++ earlier) {}

/-- The link and footnote labels that an inline uses. -/
def Inline.refs : Inline ι → Refs
  | .text .. | .image .. | .code .. => {}
  | .emph _ c | .bold _ c | .role _ _ _ c => .ofArray (c.map (·.refs))
  | .link _ c t =>
    let inner := Refs.ofArray (c.map (·.refs))
    match t with
    | .ref n => { inner with links := #[n] ++ inner.links }
    | .url _ => inner
  | .footnote _ n => { footnotes := #[n] }

/-- The link and footnote labels that a block uses. -/
def Block.refs (b : Block ι) : Refs :=
  match b with
  | .para _ c | .footnoteDef _ _ c => .ofArray (c.map (·.refs))
  | .dl _ items =>
    .ofArray <| items.attach.map fun ⟨⟨_, t, bs⟩, _⟩ =>
      Refs.ofArray (bs.attach.map fun ⟨c, _⟩ => c.refs) ++ .ofArray (t.map (·.refs))
  | b => .ofArray (b.innerBlocks.attach.map fun ⟨c, _⟩ => c.refs)
decreasing_by all_goals grind

/-- The link and footnote labels that a part uses. -/
public def Part.refs (p : Part ι) : Refs :=
  Refs.ofArray (p.subParts.map (·.refs)) ++ .ofArray (p.blocks.map (·.refs))
decreasing_by cases p; grind

/-- The labels of the link and footnote definitions in a block. -/
def Block.defs (b : Block ι) : Refs :=
  match b with
  | .linkDef _ label _ => { links := #[label] }
  | .footnoteDef _ label _ => { footnotes := #[label] }
  | b => .ofArray (b.innerBlocks.attach.map fun ⟨c, _⟩ => c.defs)
decreasing_by grind

/-- The labels of the link and footnote definitions in a part. -/
public def Part.defs (p : Part ι) : Refs :=
  Refs.ofArray (p.subParts.map (·.defs)) ++ .ofArray (p.blocks.map (·.defs))
decreasing_by cases p; grind
