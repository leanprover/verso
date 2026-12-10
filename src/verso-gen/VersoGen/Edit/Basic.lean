/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Generate
public import VersoGen.Doc.Zipper
public import VersoGen.Doc.Concretize
import VersoGen.Doc.Zipper.Lemmas
import VersoGen.Doc.Basic.Lemmas
import VersoGen.Array
import VersoGen.Option

set_option doc.verso true

/-!
Surface document edits, which are chosen by the edit generator. Edit scripts are records of these
edits. Edits are applied at the zipper's focus and determine where they leave the zipper, so that an
edit pass can continue from there. Each kind of node has its own family of edits, and sibling edits
change the nodes around the focus. The edit generator makes only edits that keep the surface
document valid for the genre profile.
-/

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre VersoGen.Random VersoGen.Text

open Lean

/-- An edit of a part's title or metadata. -/
public inductive PartEdit (ι : Type) where
  | setTitle (title : String)
  | addMetadata (field value : String)
  | removeMetadata (field : String)
  /-- Changes the value of a metadata field. -/
  | changeMetadata (field value : String)
  /-- Adds an empty sub-part without a title after the others for each node ID in {name}`ids`. -/
  | addSubParts (ids : Array ι)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
An edit of inlines: a paragraph's content, a description list item's term, or a footnote
definition's content.
-/
public inductive InlineEdit (ι : Type) where
  /--
  Replaces {name}`count` words, from word {name}`start`, of the text inline at {name}`index` with
  {name}`text`.
  -/
  | editText (index start count : Nat) (text : String)
  | insertInline (index : Nat) (inline : Inline ι)
  | removeInline (index : Nat)
  /--
  Puts the inlines from {name}`start` up to {name}`stop` inside {name}`wrapper`, whose own content
  is ignored.
  -/
  | wrapInlines (start stop : Nat) (wrapper : Inline ι)
  /-- Replaces an emphasis, bold, link or role with its content. -/
  | unwrapInline (index : Nat)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A new name and arguments for a directive. -/
public structure DirectiveEdit where
  name : String
  args : String
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- New arguments for a block command. -/
public structure CommandEdit where
  args : String
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- A new URL for a link definition. -/
public structure LinkDefEdit where
  url : String
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- New content for a footnote definition. -/
public structure FootnoteDefEdit (ι : Type) where
  content : Array (Inline ι)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- Where a reference edit puts the definition. -/
public inductive DefinitionPlace where
  /-- Just before the top-level block that contains the use. -/
  | beforeBlock
  /-- Just after the top-level block that contains the use. -/
  | afterBlock
  /-- After the blocks of the last part, at the end of the document. -/
  | documentEnd
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- An edit that inserts a link or footnote use into a paragraph, together with its definition. -/
public structure ReferenceEdit (ι : Type) where
  /-- Where the use goes among the paragraph's inlines. -/
  index : Nat
  /-- The use: a link or a footnote with the definition's label. -/
  use : Inline ι
  /-- The definition of the use's label. -/
  definition : Block ι
  place : DefinitionPlace
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
What a sequence of siblings is wrapped in: a new part for parts, or a new block for blocks.

Every constructor's first argument is the new node's ID.
-/
public inductive Container (ι : Type) where
  | part (id : ι) (title : String)
  | blockquote (id : ι)
  /-- A list whose only item, with node ID {name}`itemId`, contains the blocks. -/
  | ul (id itemId : ι)
  /-- A numbered list whose only item, with node ID {name}`itemId`, contains the blocks. -/
  | ol (id itemId : ι)
  | directive (id : ι) (name args : String)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
An edit of the focus as one of its parent's children. The indices count those children from the
focus, so index 0 is the focus itself.
-/
public inductive SiblingEdit (ι : Type) where
  /-- Inserts a node before the node at {name}`index`. At index 1, it follows the focus. -/
  | insert (index : Nat) (node : Node ι)
  /-- Deletes a node. At index 0, the focus is deleted. -/
  | delete (index : Nat)
  /-- Puts the nodes from {name}`start` up to {name}`stop` inside a new container. -/
  | wrap (start stop : Nat) (container : Container ι)
  /--
  Moves a node's contents out into its parent. If the node is a block, the blocks in it replace it.
  If it is a part, it keeps its blocks, and its sub-parts follow it.
  -/
  | deparent (index : Nat)
  /-- Moves the node after the node at {name}`index` to the end of the node at {name}`index`. -/
  | reparent (index : Nat)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- An edit at the zipper's focus, from one of the edit families. Edit scripts record these. -/
public inductive Edit (ι : Type) where
  | part (edit : PartEdit ι)
  | inlines (edit : InlineEdit ι)
  | directive (edit : DirectiveEdit)
  | command (edit : CommandEdit)
  | code (edit : LineEdit ι)
  | linkDef (edit : LinkDefEdit)
  | footnoteDef (edit : FootnoteDefEdit ι)
  | reference (edit : ReferenceEdit ι)
  | sibling (edit : SiblingEdit ι)
  /--
  An edit of the focus's children, as {name}`SiblingEdit` describes for the children of the focus's
  parent, with indices from the focus's first child.
  -/
  | contents (edit : SiblingEdit ι)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-!
# Edits Without Node IDs

The namespace {lit}`Unidentified` has the edit types at {lean}`Unit` under the same names. Each
constructor with node IDs has a counterpart of the same name without them, which also works as a
pattern. Each kind of edit also has a function of its own, such as {lit}`Edit.wrap`.
-/

namespace Unidentified

open VersoGen.Doc.SurfaceDoc.Unidentified

public abbrev PartEdit := Edit.PartEdit Unit

public abbrev InlineEdit := Edit.InlineEdit Unit

public abbrev FootnoteDefEdit := Edit.FootnoteDefEdit Unit

public abbrev ReferenceEdit := Edit.ReferenceEdit Unit

public abbrev Container := Edit.Container Unit

public abbrev SiblingEdit := Edit.SiblingEdit Unit

public abbrev Edit := Edit.Edit Unit

/-- Adds {name}`count` empty sub-parts, without a title, after the others. -/
@[match_pattern] public abbrev PartEdit.addSubParts (count : Nat) : PartEdit :=
  Edit.PartEdit.addSubParts (.replicate count ())

@[match_pattern] public abbrev InlineEdit.insertInline (index : Nat) (inline : Inline) :
    InlineEdit :=
  Edit.InlineEdit.insertInline index inline

@[match_pattern] public abbrev InlineEdit.wrapInlines (start stop : Nat) (wrapper : Inline) :
    InlineEdit :=
  Edit.InlineEdit.wrapInlines start stop wrapper

@[match_pattern] public abbrev FootnoteDefEdit.mk (content : Array Inline) : FootnoteDefEdit :=
  Edit.FootnoteDefEdit.mk content

/-- A reference edit without node IDs, taking the fields of {name}`Edit.ReferenceEdit`. -/
@[match_pattern] public abbrev ReferenceEdit.mk (index : Nat) (use : Inline) (definition : Block)
    (place : DefinitionPlace) : ReferenceEdit :=
  Edit.ReferenceEdit.mk index use definition place

@[match_pattern] public abbrev Container.part (title : String) : Container :=
  Edit.Container.part () title

@[match_pattern] public abbrev Container.blockquote : Container := Edit.Container.blockquote ()

@[match_pattern] public abbrev Container.ul : Container := Edit.Container.ul () ()

@[match_pattern] public abbrev Container.ol : Container := Edit.Container.ol () ()

@[match_pattern] public abbrev Container.directive (name args : String) : Container :=
  Edit.Container.directive () name args

@[match_pattern] public abbrev SiblingEdit.insert (index : Nat) (node : Node) : SiblingEdit :=
  Edit.SiblingEdit.insert index node

@[match_pattern] public abbrev SiblingEdit.wrap (start stop : Nat) (container : Container) :
    SiblingEdit :=
  Edit.SiblingEdit.wrap start stop container

@[match_pattern] public abbrev Edit.part (edit : PartEdit) : Edit := Edit.Edit.part edit

@[match_pattern] public abbrev Edit.inlines (edit : InlineEdit) : Edit := Edit.Edit.inlines edit

@[match_pattern] public abbrev Edit.footnoteDef (edit : FootnoteDefEdit) : Edit :=
  Edit.Edit.footnoteDef edit

@[match_pattern] public abbrev Edit.reference (edit : ReferenceEdit) : Edit :=
  Edit.Edit.reference edit

@[match_pattern] public abbrev Edit.sibling (edit : SiblingEdit) : Edit := Edit.Edit.sibling edit

@[match_pattern] public abbrev Edit.contents (edit : SiblingEdit) : Edit := Edit.Edit.contents edit

public abbrev Edit.setTitle (title : String) : Edit := .part (.setTitle title)

public abbrev Edit.addMetadata (field value : String) : Edit := .part (.addMetadata field value)

public abbrev Edit.removeMetadata (field : String) : Edit := .part (.removeMetadata field)

public abbrev Edit.changeMetadata (field value : String) : Edit :=
  .part (.changeMetadata field value)

public abbrev Edit.addSubParts (count : Nat) : Edit := .part (.addSubParts count)

public abbrev Edit.insertSibling (index : Nat) (node : Node) : Edit := .sibling (.insert index node)

public abbrev Edit.deleteSibling (index : Nat) : Edit := .sibling (.delete index)

public abbrev Edit.wrap (start stop : Nat) (container : Container) : Edit :=
  .sibling (.wrap start stop container)

public abbrev Edit.deparent (index : Nat) : Edit := .sibling (.deparent index)

public abbrev Edit.reparent (index : Nat) : Edit := .sibling (.reparent index)

public abbrev Edit.changeDirective (name args : String) : Edit := Edit.Edit.directive { name, args }

public abbrev Edit.changeCommandArgs (args : String) : Edit := Edit.Edit.command { args }

public abbrev Edit.editText (index start count : Nat) (text : String) : Edit :=
  .inlines (.editText index start count text)

public abbrev Edit.insertInline (index : Nat) (inline : Inline) : Edit :=
  .inlines (.insertInline index inline)

public abbrev Edit.removeInline (index : Nat) : Edit := .inlines (.removeInline index)

public abbrev Edit.wrapInlines (start stop : Nat) (wrapper : Inline) : Edit :=
  .inlines (.wrapInlines start stop wrapper)

public abbrev Edit.unwrapInline (index : Nat) : Edit := .inlines (.unwrapInline index)

public abbrev Edit.changeLines (edit : LineEdit Unit) : Edit := Edit.Edit.code edit

public abbrev Edit.changeLinkDef (url : String) : Edit := Edit.Edit.linkDef { url }

public abbrev Edit.changeFootnoteDef (content : Array Inline) : Edit := .footnoteDef (.mk content)

end Unidentified

/-! # Node IDs in Edits -/

/-- Replaces every node ID of an edit. -/
public def Edit.mapIdsM [Monad m] (f : α → m β) : Edit α → m (Edit β)
  | .part e =>
    .part <$> match e with
      | .setTitle t => pure (.setTitle t)
      | .addMetadata field value => pure (.addMetadata field value)
      | .removeMetadata field => pure (.removeMetadata field)
      | .changeMetadata field value => pure (.changeMetadata field value)
      | .addSubParts ids => .addSubParts <$> ids.mapM f
  | .inlines e =>
    .inlines <$> match e with
      | .editText index start count text => pure (.editText index start count text)
      | .insertInline index inl => .insertInline index <$> inl.mapIdsM f
      | .removeInline index => pure (.removeInline index)
      | .wrapInlines start stop w => .wrapInlines start stop <$> w.mapIdsM f
      | .unwrapInline index => pure (.unwrapInline index)
  | .directive e => pure (.directive e)
  | .command e => pure (.command e)
  | .code e => return .code { e with lines := ← e.lines.mapM (·.mapIdsM f) }
  | .linkDef e => pure (.linkDef e)
  | .footnoteDef e => return .footnoteDef { content := ← e.content.mapM (·.mapIdsM f) }
  | .reference e =>
    return .reference { e with use := ← e.use.mapIdsM f, definition := ← e.definition.mapIdsM f }
  | .sibling e => .sibling <$> sibling e
  | .contents e => .contents <$> sibling e
where
  sibling : SiblingEdit α → m (SiblingEdit β)
    | .insert index n => .insert index <$> n.mapIdsM f
    | .delete index => pure (.delete index)
    | .wrap start stop k =>
      .wrap start stop <$> match k with
        | .part id title => return .part (← f id) title
        | .blockquote id => return .blockquote (← f id)
        | .ul id itemId => return .ul (← f id) (← f itemId)
        | .ol id itemId => return .ol (← f id) (← f itemId)
        | .directive id name args => return .directive (← f id) name args
    | .deparent index => pure (.deparent index)
    | .reparent index => pure (.reparent index)

/-- Assigns consecutive node IDs to an edit, starting at the state's node ID. -/
public def Edit.assignIds (e : Unidentified.Edit) : StateM NodeId (Edit NodeId) :=
  e.mapIdsM fun _ => nextId

/-- Removes the node IDs of an edit. -/
public def Edit.eraseIds (e : Edit ι) : Unidentified.Edit := Id.run (e.mapIdsM fun _ => pure ())

public def replaceRange (a : Array α) (start stop : Nat) (xs : Array α) : Array α :=
  a.extract 0 start ++ xs ++ a.extract stop

def PartEdit.apply (part : Part ι) : PartEdit ι → Option (Part ι)
  | .setTitle t => some { part with title := t }
  | .addMetadata f v => do
    guard (!part.metadata.any (·.1 == f))
    some { part with metadata := part.metadata.push (f, v) }
  | .removeMetadata f => do
    guard (part.metadata.any (·.1 == f))
    some { part with metadata := part.metadata.filter (·.1 != f) }
  | .changeMetadata f v => do
    guard (part.metadata.any (·.1 == f))
    some { part with metadata := part.metadata.map fun (f', v') => (f', if f' == f then v else v') }
  | .addSubParts ids =>
    some { part with subParts := part.subParts ++ ids.map fun id => { id, title := "" } }

def InlineEdit.apply (c : Array (Inline ι)) : InlineEdit ι → Option (Array (Inline ι))
  | .editText i start count text => do
    if h : i < c.size then
      let .text id s := c[i] | none
      let size := (s.split ' ').length
      guard (start + count ≤ size)
      let words := Id.run do
        let mut words : Array String.Slice := #[]
        let mut k := 0
        for w in s.split ' ' do
          if k == start && !text.isEmpty then words := words.push text.toSlice
          if k < start || start + count ≤ k then words := words.push w
          k := k + 1
        if start == size && !text.isEmpty then words := words.push text.toSlice
        return words
      if words.isEmpty then some (c.eraseIdx i)
      else
        let out := Id.run do
          let mut out := ""
          for w in words, j in 0...words.size do
            if j > 0 then out := out ++ " "
            out := out ++ w
          return out
        some (c.set i (.text id out))
    else none
  | .insertInline i inl => do
    guard (i ≤ c.size)
    some (replaceRange c i i #[inl])
  | .removeInline i =>
    if h : i < c.size then some (c.eraseIdx i) else none
  | .wrapInlines start stop w => do
    guard (start < stop && stop ≤ c.size)
    let wrapped := c.extract start stop
    let w ← match w with
      | .emph id _ => some (Inline.emph id wrapped)
      | .bold id _ => some (.bold id wrapped)
      | .link id _ t => some (.link id wrapped t)
      | .role id n a _ => some (.role id n a wrapped)
      | _ => none
    some (replaceRange c start stop #[w])
  | .unwrapInline i => do
    let inner ← match c[i]? with
      | some (.emph _ x) | some (.bold _ x) | some (.link _ x _) | some (.role _ _ _ x) => some x
      | _ => none
    some (replaceRange c i (i + 1) inner)

/-- Applies an edit of a node's own contents, giving the edited node. -/
def Edit.applyToNode (e : Edit ι) (n : Node ι) : Option (Node ι) :=
  match e, n with
  | .part e, .part pt => (.part ·) <$> e.apply pt
  | .inlines e, .block (.para id c) => (.block <| .para id ·) <$> e.apply c
  | .inlines e, .block (.footnoteDef id label c) =>
    (.block <| .footnoteDef id label ·) <$> e.apply c
  | .inlines e, .descItem i => (fun t => .descItem { i with term := t }) <$> e.apply i.term
  | .directive e, .block (.directive id _ _ bs) => some (.block (.directive id e.name e.args bs))
  | .command e, .block (.command id name _) => some (.block (.command id name e.args))
  | .code le, .block (.code id name args lines) => do
    guard (le.start + le.count ≤ lines.size)
    some (.block (.code id name args (replaceRange lines le.start (le.start + le.count) le.lines)))
  | .linkDef e, .block (.linkDef id label _) => some (.block (.linkDef id label e.url))
  | .footnoteDef e, .block (.footnoteDef id label _) =>
    some (.block (.footnoteDef id label e.content))
  | _, _ => none

/-- The blocks among some nodes, or {name}`none` if one isn't a block. -/
def blocksOf? (ns : Array (Node ι)) : Option (Array (Block ι)) :=
  ns.mapM fun | .block b => some b | _ => none

/-- The parts among some nodes, or {name}`none` if one isn't a part. -/
def partsOf? (ns : Array (Node ι)) : Option (Array (Part ι)) :=
  ns.mapM fun | .part p => some p | _ => none

/--
The node with {name}`cs` as its children, or {name}`none` if they don't fit. If the node is a part,
the children must be its blocks followed by its sub-parts.
-/
def _root_.VersoGen.Doc.SurfaceDoc.Node.withChildren? (n : Node ι) (cs : Array (Node ι)) :
    Option (Node ι) :=
  match n with
  | .part p => do
    let blocks := cs.takeWhile (· matches .block ..)
    let subParts ← partsOf? (cs.extract blocks.size)
    some (.part { p with blocks := ← blocksOf? blocks, subParts })
  | .block b =>
    match b with
    | .ul id _ => (.block <| .ul id ·) <$> cs.mapM fun | .item i => some i | _ => none
    | .ol id _ => (.block <| .ol id ·) <$> cs.mapM fun | .item i => some i | _ => none
    | .dl id _ => (.block <| .dl id ·) <$> cs.mapM fun | .descItem i => some i | _ => none
    | .blockquote id _ => (.block <| .blockquote id ·) <$> blocksOf? cs
    | .directive id name args _ => (.block <| .directive id name args ·) <$> blocksOf? cs
    | _ => none
  | .item i => (fun bs => .item { i with blocks := bs }) <$> blocksOf? cs
  | .descItem i => (fun bs => .descItem { i with blocks := bs }) <$> blocksOf? cs

/-- The node that a container makes of some nodes. -/
def Container.wrap (k : Container ι) (ns : Array (Node ι)) : Option (Node ι) :=
  match k with
  | .part id title => do
    let subParts ← partsOf? ns
    some (.part { id, title, subParts })
  | .blockquote id => (.block <| .blockquote id ·) <$> blocksOf? ns
  | .ul id itemId => (fun bs => .block (.ul id #[⟨itemId, bs⟩])) <$> blocksOf? ns
  | .ol id itemId => (fun bs => .block (.ol id #[⟨itemId, bs⟩])) <$> blocksOf? ns
  | .directive id name args => (.block <| .directive id name args ·) <$> blocksOf? ns

/--
The blocks of a block that is a container, which replace the container when a deparent edit removes
it.
-/
def blockContent : Block ι → Option (Array (Block ι))
  | .directive (blocks := bs) .. | .blockquote _ bs => some bs
  | .ul _ items | .ol _ items => some (items.flatMap (·.blocks))
  | .dl _ items => some (items.flatMap (·.blocks))
  | _ => none

/--
Adds {name}`c` at the end of the blocks of {name}`b`, which for a list are the blocks of its last
item.
-/
def appendBlock (b c : Block ι) : Option (Block ι) :=
  match b with
  | .directive id name args bs => some (.directive id name args (bs.push c))
  | .blockquote id bs => some (.blockquote id (bs.push c))
  | .ul id items =>
    items.back?.map fun last => .ul id (items.pop.push { last with blocks := last.blocks.push c })
  | .ol id items =>
    items.back?.map fun last => .ol id (items.pop.push { last with blocks := last.blocks.push c })
  | .dl id items =>
    items.back?.map fun last => .dl id (items.pop.push { last with blocks := last.blocks.push c })
  | _ => none

/--
Applies a sibling edit to the children of a node. The indices count the children from the first
one.
-/
def SiblingEdit.apply (parent : Node ι) (e : SiblingEdit ι) : Option (Node ι) := do
  let cs := parent.children
  let cs ← match e with
    | .insert i c => do
      guard (i ≤ cs.size)
      some (replaceRange cs i i #[c])
    | .delete i =>
      if h : i < cs.size then some (cs.eraseIdx i) else none
    | .wrap start stop k => do
      guard (start < stop && stop ≤ cs.size)
      some (replaceRange cs start stop #[← k.wrap (cs.extract start stop)])
    | .deparent i => do
      let replacement ← match ← cs[i]? with
        | .part c => do
          guard (!c.subParts.isEmpty)
          some (#[Node.part { c with subParts := #[] }] ++ c.subParts.map .part)
        | .block b => (·.map .block) <$> blockContent b
        | _ => none
      some (replaceRange cs i (i + 1) replacement)
    | .reparent i => do
      let c' ← match ← cs[i]?, ← cs[i + 1]? with
        | .part c, .part d => some (.part { c with subParts := c.subParts.push d })
        | .part c, .block d => do
          guard c.subParts.isEmpty
          some (.part { c with blocks := c.blocks.push d })
        | .block b, .block d => (.block ·) <$> appendBlock b d
        | _, _ => none
      some (replaceRange cs i (i + 2) #[c'])
  parent.withChildren? cs

/-- Adds {name}`i` to the indices of a sibling edit. -/
def SiblingEdit.shift (i : Nat) : SiblingEdit ι → SiblingEdit ι
  | .insert j c => .insert (i + j) c
  | .delete j => .delete (i + j)
  | .wrap start stop k => .wrap (i + start) (i + stop) k
  | .deparent j => .deparent (i + j)
  | .reparent j => .reparent (i + j)

/-! # Children After Sibling Edits -/

section
set_option experimental.vcgen true

open Std.WP

attribute [local grind =] Array.toList_inj

@[spec]
theorem blocksOf?_spec {ns : Array (Node ι)} {Q : Array (Block ι) → Prop} {E : Unit → Prop} :
    ⦃(∀ bs, ns = bs.map .block → Q bs) ∧ E ()⦄ blocksOf? ns ⦃Q; E⦄ := by
  vcgen [blocksOf?] invariants
  · fun pref _ bs => pref = (bs.map .block).toList
  with finish

@[spec]
theorem partsOf?_spec {ns : Array (Node ι)} {Q : Array (Part ι) → Prop} {E : Unit → Prop} :
    ⦃(∀ ps, ns = ps.map .part → Q ps) ∧ E ()⦄ partsOf? ns ⦃Q; E⦄ := by
  vcgen [partsOf?] invariants
  · fun pref _ ps => pref = (ps.map .part).toList
  with finish

theorem blocksOf?_eq_some {ns : Array (Node ι)} {bs : Array (Block ι)}
    (h : blocksOf? ns = some bs) : ns = bs.map .block :=
  Option.of_eq_some_of_triple h (by vcgen with finish)

theorem partsOf?_eq_some {ns : Array (Node ι)} {ps : Array (Part ι)}
    (h : partsOf? ns = some ps) : ns = ps.map .part :=
  Option.of_eq_some_of_triple h (by vcgen with finish)

@[local grind =]
theorem takeWhile_append_extract {xs : Array α} {p : α → Bool} :
    xs.takeWhile p ++ xs.extract (xs.takeWhile p).size = xs := by
  apply Array.toList_inj.1
  have hpre := List.prefix_iff_eq_take.1 (List.takeWhile_prefix p (l := xs.toList))
  simp only [Array.toList_append, Array.toList_takeWhile, Array.toList_extract,
    List.extract_eq_take_drop, ← Array.length_toList]
  rw [List.take_of_length_le (by simp)]
  conv => rhs; rw [← List.take_append_drop (xs.toList.takeWhile p).length xs.toList]
  rw [← hpre]

@[local grind →]
theorem Node.children_withChildren? {n n' : Node ι} {cs : Array (Node ι)}
    (h : n.withChildren? cs = some n') : n'.children = cs := by
  refine Option.of_eq_some_of_triple h ?_
  vcgen [Node.withChildren?] invariants
  · fun pref _ is => pref = (is.map .item).toList
  · fun pref _ is => pref = (is.map .item).toList
  · fun pref _ is => pref = (is.map .descItem).toList
  with finish

@[spec]
theorem Node.withChildren?_spec {n : Node ι} {cs : Array (Node ι)} {Q : Node ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ n', n.withChildren? cs = some n' → Q n') ∧ (n.withChildren? cs = none → E ())⦄
      n.withChildren? cs ⦃Q; E⦄ :=
  Option.triple_self

@[spec]
theorem Container.wrap_spec {k : Container ι} {ns : Array (Node ι)} {Q : Node ι → Prop}
    {E : Unit → Prop} :
    ⦃(∀ w, k.wrap ns = some w → Q w) ∧ (k.wrap ns = none → E ())⦄ k.wrap ns ⦃Q; E⦄ :=
  Option.triple_self

attribute [local grind =] replaceRange

theorem SiblingEdit.lt_size_children_of_apply_insert {parent n c : Node ι} {j : Nat}
    (h : (SiblingEdit.insert j c).apply parent = some n) : j < n.children.size :=
  Option.of_eq_some_of_triple h (by vcgen [SiblingEdit.apply] with finish)

theorem SiblingEdit.lt_size_children_of_apply_wrap {parent n : Node ι} {j stop : Nat}
    {k : Container ι} (h : (SiblingEdit.wrap j stop k).apply parent = some n) :
    j < n.children.size :=
  Option.of_eq_some_of_triple h (by vcgen [SiblingEdit.apply] with finish)

theorem SiblingEdit.size_children_pos_of_apply_reparent {l : Node ι}
    (hi : (l matches .item .. | .descItem ..) = true) {parent n c : Node ι} {j : Nat}
    (h : (SiblingEdit.reparent j).apply parent = some n) (hc : n.children[j]? = some c)
    (hl : c.children.back? = some l) : 0 < l.children.size := by
  revert c
  exact Option.of_eq_some_of_triple h (by vcgen [SiblingEdit.apply, appendBlock] with finish)

end

theorem SiblingEdit.isSome_lastChild?_of_apply_reparent {parent : Node ι} {z m : Zipper ι}
    {j : Nat} (h : (SiblingEdit.reparent j).apply parent = some z.focus)
    (hm : (z.child? j).bind Zipper.lastChild? = some m)
    (hi : (m.focus matches .item .. | .descItem ..) = true) : m.lastChild?.isSome := by
  grind [Option.bind_eq_some_iff, Zipper.isSome_lastChild?, size_children_pos_of_apply_reparent,
    Zipper.getElem?_children_of_child?_eq_some, Zipper.back?_children_of_lastChild?_eq_some]

/--
Moves the zipper from a node after a sibling edit changed the node's children, so that
{name}`Zipper.next?` goes where the traversal continues. The edit's indices count the children from
the first one.
* After an insertion, the zipper is at the new node. After an insertion before the focus, the
  traversal visits the new node's contents and then the former focus again.
* After a wrap, it is at the new container, so the traversal continues with the wrapped nodes.
* After a deletion or the deparent of a block, it is before the node at the edited index, so the
  traversal visits that node.
* After the deparent of a part, it is at the part, whose blocks come next.
* After a reparent, it is before the moved node.
-/
def SiblingEdit.reposition (e : SiblingEdit ι) (z : Zipper ι)
    (h : ∃ parent, e.apply parent = some z.focus) : Zipper ι :=
  let before (j : Nat) : Zipper ι :=
    match j with
    | 0 => z
    | j + 1 => ((z.child? j).map Zipper.lastDescendant).getD z
  match e with
  | .insert j _ =>
    (z.child? j).get (Zipper.isSome_child? (h.elim fun _ h => lt_size_children_of_apply_insert h))
  | .wrap j _ _ =>
    (z.child? j).get (Zipper.isSome_child? (h.elim fun _ h => lt_size_children_of_apply_wrap h))
  | .delete j => before j
  | .deparent j =>
    match z.child? j with
    | some c => if c.focus matches .part .. then c else before j
    | none => before j
  | .reparent j =>
    match hm : (z.child? j).bind Zipper.lastChild? with
    | some m =>
      let m := if hi : m.focus matches .item .. | .descItem .. then
          m.lastChild?.get (h.elim fun _ h => isSome_lastChild?_of_apply_reparent h hm hi)
        else m
      m.prev?.get (Zipper.isSome_prev?_of_bind_lastChild?_eq_some hm _)
    | none => before j

/-- The path of the top-level block that contains the node at {name}`path`, in a document. -/
def partBlockPath? (doc : Part ι) (path : List Nat) : Option (List Nat) :=
  (List.range path.length).reverse.findSome? fun k => do
    let z ← Zipper.goto doc (path.take k)
    guard (z.focus matches .part ..)
    some (path.take (k + 1))

attribute [local grind →] Array.sizeOf_lt_of_mem Array.mem_of_back?

/-- The path of the last part of a document in document order, which ends the document. -/
def lastPartPath (part : Part ι) : List Nat :=
  match _h : part.subParts.back? with
  | some last => (part.blocks.size + part.subParts.size - 1) :: lastPartPath last
  | none => []
termination_by part
decreasing_by cases part; grind

/-- Inserts a node into the node at {name}`path`, before its child at {name}`index`. -/
def insertAt? (doc : Part ι) (path : List Nat) (index : Nat) (n : Node ι) : Option (Part ι) := do
  let z ← Zipper.goto doc path
  let z ← z.replaceFocus? (← (SiblingEdit.insert index n).apply z.focus)
  some z.root

/--
Applies a reference edit to a focused paragraph. The use goes among the paragraph's inlines, and the
definition goes where the edit says. The zipper stays at the paragraph.
-/
def ReferenceEdit.apply (e : ReferenceEdit ι) (z : Zipper ι) : Option (Zipper ι) := do
  let .block (.para id c) := z.focus | none
  guard (e.index ≤ c.size)
  let z ← z.replaceFocus? (.block (.para id (replaceRange c e.index e.index #[e.use])))
  let path := z.indexPath
  let blockPath ← partBlockPath? z.root path
  let partPath := blockPath.dropLast
  let blockIndex ← blockPath.getLast?
  let definition := Node.block e.definition
  let (doc, path) ← match e.place with
    | .beforeBlock =>
      (·, path.modify (partPath.length) (· + 1)) <$> insertAt? z.root partPath blockIndex definition
    | .afterBlock => (·, path) <$> insertAt? z.root partPath (blockIndex + 1) definition
    | .documentEnd =>
      let lastPath := lastPartPath z.root
      let last ← Zipper.goto z.root lastPath
      let .part lastPart := last.focus | none
      (·, path) <$> insertAt? z.root lastPath lastPart.blocks.size definition
  Zipper.goto doc path

/--
Applies an edit at the zipper's focus. Edits of the focus's contents and reference edits leave the
zipper at the focus. Sibling edits apply to the focus's parent, and the zipper then moves as
{name}`SiblingEdit.reposition` describes.
-/
public def Edit.apply (e : Edit ι) (z : Zipper ι) : Option (Zipper ι) := do
  match e with
  | .sibling e =>
    let parent ← z.up?
    let e := e.shift z.indexInParent
    let ⟨n, h⟩ ← (e.apply parent.focus).attach
    let ⟨parent', hp⟩ ← (parent.replaceFocus? n).attach
    some (e.reposition parent'
      ⟨parent.focus, by rw [Zipper.focus_eq_of_replaceFocus?_eq_some hp]; exact h⟩)
  | .contents e => z.replaceFocus? (← e.apply z.focus)
  | .reference e => e.apply z
  | e => z.replaceFocus? (← e.applyToNode z.focus)

/-- Applies an edit as {name}`Edit.apply` does, if the edited surface document is valid. -/
public def applyEdit (p : GenreProfile) (e : Edit ι) (z : Zipper ι) : Option (Zipper ι) := do
  let z' ← e.apply z
  guard (p.valid z'.root)
  some z'

/--
The position of the first character at which the concretized texts of two surface documents differ.
-/
public def firstChange (p : GenreProfile) (before after : Part ι) : String.Pos.Raw :=
  (concretizeDocument p before).firstDiffPos (concretizeDocument p after)

/-! # Candidate Edits -/

open Plausible VersoGen.Doc.SurfaceDoc.Unidentified

/-- A random index below {name}`len`, or {name}`none` if {name}`len` is zero. -/
private def index? (len : Nat) : Gen (Option Nat) :=
  if h : 0 < len then (some ·.val) <$> Gen.chooseNatLt 0 len h else pure none

/--
A new block to insert, of a kind from the parameters' mix for top-level blocks or for blocks in
containers. Its inlines have no link or footnote uses, and its containers have the numbers of
children of {name}`Sizes.small`.
-/
public def newBlock (p : GenreProfile) (params : Params) (inDirective topLevel : Bool) :
    LoremGen Block := do
  let g ← genBlock p
    { params with directiveDepth := if inDirective then 2 else 1, sizes := .small }
    (if inDirective then 1 else 0) (if topLevel then 0 else 1) BlockKind.exceptDefinitions
    (refs := false)
  return g.block

/-- A new paragraph. Its inlines have no link or footnote uses. -/
def newParagraph (p : GenreProfile) (params : Params) : LoremGen Block := do
  return .para (← genInlines p params false).1

/-- A new container for wrapping blocks. -/
def newContainer (p : GenreProfile) (inDirective : Bool) : LoremGen Unidentified.Container := do
  let dirs := usableDirectives p inDirective
  match (← Gen.choose Nat 0 (if dirs.isEmpty then 2 else 4) (Nat.zero_le _)).val with
  | 0 => return .blockquote
  | 1 => return .ul
  | 2 => return .ol
  | _ =>
    if h : dirs = [] then return .blockquote else
    let d ← Gen.elements dirs (List.length_pos_iff.mpr h)
    return .directive d.name (← d.args)

/-- The sibling edits of the focus. -/
def siblingEdits (p : GenreProfile) (params : Params) (z : Zipper ι) :
    List (LoremGen (Option Unidentified.Edit)) :=
  match z.up? with
  | none => []
  | some parent =>
    let n := z.focus
    let inDir := z.inDirective
    let inPart := parent.focus matches .part ..
    let right := parent.focus.children.extract (z.indexInParent + 1)
    -- Where an insertion goes: before the focus (0) or after it (1).
    let beforeOrAfter : LoremGen Nat := do return (← Gen.choose Nat 0 1 (by decide)).val
    -- The number of nodes in a sequence that starts at the focus.
    let sequenceLength (same : Node ι → Bool) : LoremGen Nat := do
      let longest := Nat.min 3 (1 + (right.takeWhile same).size)
      return (← Gen.choose Nat 1 (Nat.max 1 longest) (Nat.le_max_left ..)).val
    let isPart (n : Node ι) : Bool := n matches .part ..
    let isBlock (n : Node ι) : Bool := n matches .block ..
    match parent.focus with
    | .block (.ul ..) | .block (.ol ..) | .block (.dl ..) =>
      [ -- Insert an item before or after the focus.
        do
          let para ← newParagraph p params
          let term := (bareWord (← Lorem.word)).capitalize
          let item : Node := match parent.focus with
            | .block (.dl ..) =>
              .descItem (.mk #[.text (if term.isEmpty then "Lorem" else term)] #[para])
            | _ => .item (.mk #[para])
          return some (.insertSibling (← beforeOrAfter) item),
        -- Delete the focus.
        do return some (.deleteSibling 0)
      ]
    | _ =>
      [ -- Delete the focus.
        do return some (.deleteSibling 0),
        -- Deparent the focus.
        do return some (.deparent 0),
        -- Reparent the next sibling into the focus.
        do return some (.reparent 0)
      ] ++
      if isPart n then
        [ -- Insert a part before or after the focus.
          do
            let part : Part := .mk (← Lorem.title) (blocks := #[← newParagraph p params])
            return some (.insertSibling (← beforeOrAfter) (.part part)),
          -- Wrap a sequence of parts in a new part.
          do return some (.wrap 0 (← sequenceLength isPart) (.part (← Lorem.title)))
        ]
      else
        [ -- Insert a block before or after the focus.
          do
            let block ← newBlock p params inDir inPart
            return some (.insertSibling (← beforeOrAfter) (.block block)),
          -- Wrap a sequence of blocks in a new container.
          do return some (.wrap 0 (← sequenceLength isBlock) (← newContainer p inDir)),
          -- Insert a link definition before or after the focus.
          do
            if !p.linkDefs || !inPart then return none
            let url := s!"https://example.com/{bareWord (← Lorem.word)}"
            return some (.insertSibling (← beforeOrAfter) (.block (.linkDef (← Lorem.label) url))),
          -- Insert a footnote definition before or after the focus.
          do
            if !p.footnoteDefs || !inPart then return none
            let definition : Block := .footnoteDef (← Lorem.label) #[.text (← sentence)]
            return some (.insertSibling (← beforeOrAfter) (.block definition)),
          -- Insert a sub-part after the last block of a part.
          do
            if !inPart || right.any isBlock then return none
            let part : Part := .mk (← Lorem.title) (blocks := #[← newParagraph p params])
            return some (.insertSibling 1 (.part part))
        ]

/--
An emphasis, bold, link or role with empty content, which can wrap a sequence of inlines, or
{name}`none` when the chosen kind isn't available.
-/
def newWrapper (p : GenreProfile) (defs : Refs) : LoremGen (Option Inline) := do
  match (← Gen.choose Nat 0 4 (by decide)).val with
  | 0 => return some (.emph #[])
  | 1 => return some (.bold #[])
  | 2 => return some (.link #[] (.url s!"https://example.com/{bareWord (← Lorem.word)}"))
  | 3 =>
    if h : defs.links.size = 0 then return none else
    let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 defs.links.size (by grind)
    return some (.link #[] (.ref defs.links[k]))
  | _ =>
    let roles := p.roles.filter (·.inlineContent)
    if h : roles = [] then return none else
    let spec ← Gen.elements roles (List.length_pos_iff.mpr h)
    return some (.role spec.name (← spec.args) #[])

/-- The edits of a paragraph. -/
def paragraphEdits (p : GenreProfile) (z : Zipper ι) (content : Array (Inline ι)) :
    List (LoremGen (Option Unidentified.Edit)) :=
  -- The words of each text inline, with the inline's index.
  let textWords := content.zipIdx.filterMap fun (inl, i) =>
    match inl with
    | .text _ s => some (i, (s.split ' ').toArray)
    | _ => none
  let texts := textWords.map fun (i, ws) => (i, ws.size)
  let defs := z.root.defs
  -- These edits keep the text's length, and so the positions of the blocks after the paragraph.
  -- Each is twice as likely as each of the other edits.
  let sameLength : List (LoremGen (Option Unidentified.Edit)) := [
    -- Replace a word by another word of the same length.
    do
      if h : textWords.size = 0 then return none else
      let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 textWords.size (by grind)
      let (i, ws) := textWords[k]
      if h : ws.size = 0 then return none else
      let ⟨j, _, hj⟩ ← Gen.chooseNatLt 0 ws.size (by grind)
      let size := ws[j].utf8ByteSize
      let sameLength := latinWords.filter fun w => w.utf8ByteSize == size && w != ws[j].copy
      if h : sameLength.size = 0 then return none else
      let ⟨l, _, hl⟩ ← Gen.chooseNatLt 0 sameLength.size (by grind)
      return some (.editText i j 1 sameLength[l]),
    -- Replace the space between two words by a line break.
    do
      if h : textWords.size = 0 then return none else
      let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 textWords.size (by grind)
      let (i, ws) := textWords[k]
      if h : ws.size < 2 then return none else
      let ⟨j, _, hj⟩ ← Gen.chooseNatLt 0 (ws.size - 1) (by grind)
      return some (.editText i j 2 (ws[j].copy ++ "\n" ++ ws[j + 1].copy))
  ]
  sameLength ++ sameLength ++
  [ -- Insert text.
    do
      if h : texts.size = 0 then return none else
      let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 texts.size (by grind)
      let (i, len) := texts[k]
      let at_ := (← Gen.choose Nat 0 len (Nat.zero_le _)).val
      return some (.editText i at_ 0 (← words (← Gen.choose Nat 1 4 (by decide)).val)),
    -- Remove text.
    do
      if h : texts.size = 0 then return none else
      let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 texts.size (by grind)
      let (i, len) := texts[k]
      let start := (← Gen.choose Nat 0 (len - 1) (Nat.zero_le _)).val
      let longest := Nat.max 1 (Nat.min 3 (len - start))
      let count := (← Gen.choose Nat 1 longest (Nat.le_max_left ..)).val
      return some (.editText i start count ""),
    -- Wrap inlines.
    do
      let some start ← index? content.size | return none
      let latest := Nat.max (start + 1) (Nat.min content.size (start + 2))
      let stop := (← Gen.choose Nat (start + 1) latest (Nat.le_max_left ..)).val
      return (← newWrapper p defs).map (.wrapInlines start stop ·),
    -- Unwrap an inline.
    do return (← index? content.size).map .unwrapInline,
    -- Insert an image, inline code or a footnote use.
    do
      let i := (← Gen.choose Nat 0 content.size (Nat.zero_le _)).val
      let w := bareWord (← Lorem.word) |>.toLower
      let w := if w.isEmpty then "lorem" else w
      let inl ← match (← Gen.choose Nat 0 2 (by decide)).val with
        | 0 => pure (some (Unidentified.Inline.image w s!"https://example.com/{w}.png"))
        | 1 => pure (some (.code w))
        | _ =>
          if h : defs.footnotes.size = 0 then pure none
          else
            let ⟨k, _, hk⟩ ← Gen.chooseNatLt 0 defs.footnotes.size (by grind)
            pure (some (.footnote defs.footnotes[k]))
      return inl.map (.insertInline i ·),
    -- Remove an inline.
    do return (← index? content.size).map .removeInline
  ]

/-- The edits of the focused node's own contents. -/
def focusEdits (p : GenreProfile) (params : Params) (z : Zipper ι) :
    List (LoremGen (Option Unidentified.Edit)) :=
  match z.focus with
  | .part part =>
    let fields := part.metadata.toList.map (·.1)
    [ do return some (.setTitle (← Lorem.title)),
      do
        let unset := p.metadata.filter (!fields.contains ·.name)
        if h : unset = [] then return none else
        let f ← Gen.elements unset (List.length_pos_iff.mpr h)
        return some (.addMetadata f.name (← f.value)),
      do
        if h : fields = [] then return none else
        return some (.removeMetadata (← Gen.elements fields (List.length_pos_iff.mpr h))),
      do
        let set := p.metadata.filter (fields.contains ·.name)
        if h : set = [] then return none else
        let f ← Gen.elements set (List.length_pos_iff.mpr h)
        return some (.changeMetadata f.name (← f.value))
    ]
  | .item .. | .descItem .. => []
  | .block b =>
    match b with
    | .ul .. | .ol .. | .dl .. | .blockquote .. => []
    | .directive .. =>
      [ do
          let dirs := usableDirectives p z.inDirective
          if h : dirs = [] then return none else
          let d ← Gen.elements dirs (List.length_pos_iff.mpr h)
          return some (.changeDirective d.name (← d.args))
      ]
    | .para _ c => paragraphEdits p z c
    | .code _ name args lines =>
      match p.codeBlock? name args with
      | some spec =>
        (spec.content.edits params (lines.map (·.text))).map fun g => do
          return (← g).map .changeLines
      | none => []
    | .command _ name _ =>
      match p.command? name with
      | some spec => [do return some (.changeCommandArgs (← spec.args))]
      | none => []
    | .linkDef .. =>
      [do return some (.changeLinkDef s!"https://example.com/{bareWord (← Lorem.word)}")]
    | .footnoteDef .. => [do return some (.changeFootnoteDef #[.text (← sentence)])]

/-- The candidate edits at the focus: edits of its own contents and sibling edits. -/
def candidates (p : GenreProfile) (params : Params) (z : Zipper ι) :
    List (LoremGen (Option Unidentified.Edit)) :=
  focusEdits p params z ++ siblingEdits p params z

/--
Chooses an edit at the focus, if one of the candidates for the focused node fits, with node IDs and
with the zipper after the edit. The edit applies, and it changes the concretized text. The first
byte that it changes is at or after {name}`earliestAllowedChange`.
-/
public def pickEdit (p : GenreProfile) (params : Params) (z : Zipper NodeId)
    (earliestAllowedChange : String.Pos.Raw := 0) :
    LoremGen (Option (Edit NodeId × Zipper NodeId)) := do
  let before := concretizeDocument p z.root
  for c in (← Gen.permutationOf (candidates p params z)).val do
    if let some e ← c then
      let (e, nextId) := e.assignIds.run (← get).nextId
      if let some z' := applyEdit p e z then
        let after := concretizeDocument p z'.root
        if after != before && before.firstDiffPos after ≥ earliestAllowedChange then
          modify ({ · with nextId })
          return some (e, z')
  return none
