/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Random.Lorem
public import VersoGen.Doc.Basic
public import Verso.Doc.Concrete.BlockOutline

set_option doc.verso true

/-!
Genre profiles say what generated documents may use from their genre and which surface documents
are valid for the genre. The generator and the edits keep to a profile, so that every generated
document and every edited document elaborates without errors.
-/

namespace VersoGen.Genre

open VersoGen.Doc.SurfaceDoc VersoGen.Random

open Lean

attribute [local grind →] Array.sizeOf_lt_of_mem
attribute [local grind! .] ItemOf.sizeOf_blocks_lt DescItemOf.sizeOf_blocks_lt

/--
The ranges of the numbers of children of generated containers. Each range includes both ends.
-/
public structure ContainerSizes where
  /-- The number of items of a list. -/
  listItems : Std.Rcc Nat := 1...=3
  listItems_le : listItems.lower ≤ listItems.upper := by decide
  /-- The number of blocks of each item of a list or a description list. -/
  itemBlocks : Std.Rcc Nat := 1...=2
  itemBlocks_le : itemBlocks.lower ≤ itemBlocks.upper := by decide
  /-- The number of items of a description list. -/
  descriptionItems : Std.Rcc Nat := 1...=3
  descriptionItems_le : descriptionItems.lower ≤ descriptionItems.upper := by decide
  /-- The number of blocks of a blockquote. -/
  quoteBlocks : Std.Rcc Nat := 1...=2
  quoteBlocks_le : quoteBlocks.lower ≤ quoteBlocks.upper := by decide
  /-- The number of blocks of a directive. -/
  directiveBlocks : Std.Rcc Nat := 1...=4
  directiveBlocks_le : directiveBlocks.lower ≤ directiveBlocks.upper := by decide
deriving Inhabited

/-- A range as {lit}`a...=b`. -/
public def showRange (r : Std.Rcc Nat) : String := s!"{r.lower}...={r.upper}"

public instance : Repr ContainerSizes where
  reprPrec s _ :=
    s!"\{ listItems := {showRange s.listItems}, itemBlocks := {showRange s.itemBlocks}, \
      descriptionItems := {showRange s.descriptionItems}, \
      quoteBlocks := {showRange s.quoteBlocks}, directiveBlocks := {showRange s.directiveBlocks} }"

/-- A range as the JSON array of its lower and upper ends. -/
public def rangeToJson (r : Std.Rcc Nat) : Json := toJson #[r.lower, r.upper]

/--
The range in the JSON object's field {name}`field`, an array of its lower and upper ends. The lower
end must not be above the upper end.
-/
public def rangeOfJson? (j : Json) (field : String) :
    Except String { r : Std.Rcc Nat // r.lower ≤ r.upper } := do
  let #[lower, upper] ← j.getObjValAs? (Array Nat) field
    | throw s!"the field {field} isn't an array of two numbers"
  if h : lower ≤ upper then return ⟨lower...=upper, h⟩
  else throw s!"the range {field} has the lower end {lower} above the upper end {upper}"

public instance : ToJson ContainerSizes where
  toJson s := Json.mkObj [
    ("listItems", rangeToJson s.listItems), ("itemBlocks", rangeToJson s.itemBlocks),
    ("descriptionItems", rangeToJson s.descriptionItems),
    ("quoteBlocks", rangeToJson s.quoteBlocks), ("directiveBlocks", rangeToJson s.directiveBlocks)]

public instance : FromJson ContainerSizes where
  fromJson? j := do
    let ⟨listItems, listItems_le⟩ ← rangeOfJson? j "listItems"
    let ⟨itemBlocks, itemBlocks_le⟩ ← rangeOfJson? j "itemBlocks"
    let ⟨descriptionItems, descriptionItems_le⟩ ← rangeOfJson? j "descriptionItems"
    let ⟨quoteBlocks, quoteBlocks_le⟩ ← rangeOfJson? j "quoteBlocks"
    let ⟨directiveBlocks, directiveBlocks_le⟩ ← rangeOfJson? j "directiveBlocks"
    return { listItems, listItems_le, itemBlocks, itemBlocks_le, descriptionItems,
             descriptionItems_le, quoteBlocks, quoteBlocks_le, directiveBlocks, directiveBlocks_le }

/--
The size of a generated document: its numbers of top-level blocks and parts, and the numbers of
children of its containers.
-/
public structure Sizes where
  /-- The number of top-level blocks of the document. -/
  topLevelBlocks : Nat := 12
  /-- The number of parts below the document, at any depth. -/
  parts : Nat := 3
  /-- The numbers of children of the containers that are top-level blocks and aren't large. -/
  topLevel : ContainerSizes := {}
  /-- The numbers of children of the containers inside other blocks. -/
  nested : ContainerSizes := {}
  /--
  The chance, in percent, that a container that is a top-level block is large. With a chance of
  0, no container is large, and no random number is chosen for it.
  -/
  largeChance : Nat := 0
  /-- The numbers of children of the large containers. -/
  large : ContainerSizes := {}
deriving ToJson, FromJson, Repr, Inhabited

namespace Sizes

/--
Small documents: 12 top-level blocks and 3 parts. Lists and description lists have one to three
items with one or two blocks each, blockquotes one or two blocks, and directives one to four.
-/
public def small : Sizes := {}

/--
Medium documents: 36 top-level blocks and 9 parts. Containers that are top-level blocks have three to
eight children, and each item of such a list has one to three blocks. With a chance of 10 percent,
such a container has 60 to 140 children instead, which make up to two chunks of 64 children.
Other containers are as in small documents.
-/
public def medium : Sizes := {
  topLevelBlocks := 36, parts := 9
  topLevel := { listItems := 3...=8, itemBlocks := 1...=3, descriptionItems := 3...=8,
                quoteBlocks := 3...=8, directiveBlocks := 3...=8 }
  largeChance := 10
  large := { listItems := 60...=140, descriptionItems := 60...=140, quoteBlocks := 60...=140,
             directiveBlocks := 60...=140 } }

/--
Very large documents: 480 top-level blocks and 120 parts. A container that is a top-level block has
20 to 200 children with a chance of 10 percent, and other containers are as in small documents.
-/
public def veryLarge : Sizes := {
  topLevelBlocks := 480, parts := 120, largeChance := 10
  large := { listItems := 20...=200, descriptionItems := 20...=200, quoteBlocks := 20...=200,
             directiveBlocks := 20...=200 } }

/-- The sizes with names on command lines. -/
public def named : List (String × Sizes) :=
  [("small", small), ("medium", medium), ("very-large", veryLarge)]

/-- The sizes with the name {name}`name` on command lines, if there are some. -/
public def ofName? (name : String) : Option Sizes := named.lookup name

end Sizes

/-- The parameters of the generation of documents and edit scripts. -/
public structure Params where
  /-- The numbers of top-level blocks and parts of documents and of children of their containers. -/
  sizes : Sizes := .small
  /-- The deepest nesting of directives. -/
  directiveDepth : Nat := 2
  /-- The relative weights of the kinds of surface document blocks for top-level blocks. -/
  topLevelMix : List (BlockKind × Nat) :=
    [(.para, 10), (.ul, 2), (.ol, 1), (.dl, 1), (.blockquote, 1), (.directive, 3), (.command, 1)]
  /-- The relative weights of the kinds of surface document blocks for blocks inside others. -/
  nestedMix : List (BlockKind × Nat) := [(.para, 10), (.ul, 1), (.directive, 1)]
  /-- The chance, in percent, that each block is a code block, where the genre allows one there. -/
  codeBlockChance : Nat := 15
  /-- How long each proof in generated Lean code sleeps, in milliseconds. -/
  proofWeight : Nat := 0
  /-- The deepest nesting of parts below the document. -/
  partDepth : Nat := 2
  /-- The chance, in percent, that each part, the document included, has a metadata block. -/
  metadataChance : Nat := 30
  /-- The largest number of sentences in a paragraph. -/
  paragraphLength : Nat := 3
  /-- The chance, in percent, that a sentence has an inline element other than text. -/
  inlineChance : Nat := 30
  /--
  The chance, in percent, that each inline element is a link or footnote use with a new definition,
  where the genre has link or footnote definitions.
  -/
  referenceChance : Nat := 20
  /--
  The chance, in percent, that each edit of an edit script sends its replacements to the language
  server in a random order. Either order gives the same text after the edit.
  -/
  reorderChance : Nat := 30
deriving ToJson, FromJson, Repr, Inhabited

/-- A replacement of some lines of a code block's contents. -/
public structure LineEdit (ι : Type) where
  /-- What the edit does, for people reading edit scripts. -/
  label : String
  /-- The first replaced line. -/
  start : Nat
  /-- The number of replaced lines. -/
  count : Nat
  lines : Array (Line ι)
deriving ToJson, FromJson, BEq, Repr, Inhabited

/--
A position in a code block's contents with the proof state that Lean's language server shows there.
-/
public structure ProofStateSite where
  /-- The line, counted from 0 in the contents. -/
  line : Nat
  /-- The position in the line's text. -/
  pos : String.Pos.Raw
  /--
  The proof state's goals in the form of the {lit}`goals` of a response to {lit}`$/lean/plainGoal`.
  Each goal is its case name, if it has one, and its hypotheses on lines of their own, followed by
  its target after {lit}`⊢ `.
  -/
  goals : Array String
deriving BEq, Repr, Inhabited

/--
The generator of a kind of code block's contents, as lines of text, and the edits that keep the
contents valid. Valid contents may contain the errors that {name}`CodeBlockContent.errors` gives.
-/
public structure CodeBlockContent where
  generate : Params → LoremGen (Array String)
  /--
  The edits that are valid for some contents. Each edit is a generator that runs when the edit is
  chosen, and it gives {name}`none` when the edit doesn't fit the contents.
  -/
  -- Node IDs are assigned when an edit is chosen.
  edits : Params → Array String → List (LoremGen (Option (LineEdit Unit)))
  /--
  The proofs in some contents, as the line where each declaration's header ends and the proof's
  last line. Lean's language server reports a folding range for each proof that spans lines.
  -/
  proofs : Array String → Array (Nat × Nat) := fun _ => #[]
  /--
  Positions in some contents where Lean's language server shows a proof state, with that proof
  state.
  -/
  proofStates : Array String → Array ProofStateSite := fun _ => #[]
  /--
  The lines of some contents, counted from 0, on which the elaboration of a document reports an
  error, once for each error.
  -/
  errors : Array String → Array Nat := fun _ => #[]
deriving Inhabited

/-- The pieces of extracted syntax and the steps of a directive with extraction. -/
public structure ExtractionSpec where
  /--
  The priority that the directive's selector gives a block or inline of its contents, from the
  node's syntax without trailing whitespace, or {name}`none` when the node isn't a piece.
  -/
  select : Syntax → Option Nat
  /-- The priorities of the directive's steps, in their order. -/
  steps : Array Nat
deriving Inhabited

/-- A directive that generated documents may use. -/
public structure DirectiveSpec where
  name : String
  /-- A generator of valid arguments. -/
  args : LoremGen String := pure ""
  /-- Whether the directive's argument parser accepts the arguments. -/
  acceptsArgs : Array Verso.Doc.Concrete.ArgOutline → Bool := (·.isEmpty)
  /-- The kinds of surface document blocks that the directive may contain. -/
  contains : List BlockKind
  /-- Whether the directive may occur inside another directive. -/
  mayNest : Bool := true
  /-- The directive's relative weight among the directives that a generated block may be. -/
  weight : Nat := 1
  /--
  A generator of the directive's children, given their number and a generator of one child of a
  kind from {name}`DirectiveSpec.contains`. It generates exactly that many children.

  The number is chosen from the sizes of the generator's parameters. Without this generator, each
  child is a block of a kind from {name}`DirectiveSpec.contains`.
  -/
  children? : Option (Nat → LoremGen Unidentified.Block → LoremGen (Array Unidentified.Block)) :=
    none
  /--
  The priority that the directive's priority function gives a child, from the child's syntax, or
  {name}`none` when the function throws on it. The children are elaborated by descending priority.
  -/
  priority : Syntax → Option Nat := fun _ => some 0
  /-- The directive's pieces of extracted syntax and steps, when it is a directive with extraction. -/
  extraction? : Option ExtractionSpec := none
deriving Inhabited

/-- A code block that generated documents may use. -/
public structure CodeBlockSpec where
  name : String
  /-- A generator of valid arguments. -/
  args : LoremGen String := pure ""
  /--
  Whether a code block with the arguments that this function receives is of this kind. A code
  block's kind is the first in {lit}`codeBlocks` of its genre profile with its name that accepts its
  arguments.
  -/
  accepts : String → Bool := fun _ => true
  content : CodeBlockContent
  /-- The relative weight of this kind among the kinds of code block that a generated block may be. -/
  weight : Nat := 1
  /--
  The number of nodes that a code block of this kind counts as when the edit generator chooses the
  nodes that it edits.
  -/
  editWeight : Nat := 1
deriving Inhabited

/-- A block command that generated documents may use. -/
public structure CommandSpec where
  name : String
  /-- A generator of valid arguments. -/
  args : LoremGen String := pure ""
deriving Inhabited

/-- A role that generated documents may use. -/
public structure RoleSpec where
  name : String
  /-- A generator of valid arguments. -/
  args : LoremGen String := pure ""
  /-- Whether the role has inline content. A role without it has inline code. -/
  inlineContent : Bool := true
  /-- A generator of the role's inline code, for a role without inline content. -/
  code : LoremGen String := pure "x"
deriving Inhabited

/-- A metadata field that a part may set. -/
public structure MetadataField where
  name : String
  /-- A generator of valid values, as Lean source. -/
  value : LoremGen String
deriving Inhabited

/--
The generator's configuration for a genre: the imports, options and genre of generated documents.
It also lists the directives, code blocks, block commands, roles and metadata that they may use.
-/
public structure GenreProfile where
  /-- The profile's name, which edit scripts use to refer to it. -/
  name : String
  imports : List String
  opens : List String := []
  /-- The genre, as Lean source. -/
  genre : String
  /-- Options set before the document, as names and values in Lean source. -/
  options : List (String × String) := []
  directives : List DirectiveSpec := []
  codeBlocks : List CodeBlockSpec := []
  commands : List CommandSpec := []
  roles : List RoleSpec := []
  metadata : List MetadataField := []
  linkDefs : Bool := true
  footnoteDefs : Bool := true
deriving Inhabited

/--
The text before a document's `#doc` command.

Besides the profile's imports, every document imports {lit}`VersoGen.Fuzz.ValueDigest`, whose
linter reports the digests that the fuzzer compares.
-/
public def GenreProfile.header (p : GenreProfile) : Array String :=
  let imports := (p.imports ++ ["VersoGen.Fuzz.ValueDigest"]).toArray.map ("import " ++ ·)
  let opens := if p.opens.isEmpty then #[] else #["open " ++ " ".intercalate p.opens]
  let options := p.options.toArray.map fun (o, v) => s!"set_option {o} {v}"
  imports ++ #[""] ++ (if opens.isEmpty && options.isEmpty then #[] else opens ++ options ++ #[""])

/-- The line of a document's `#doc` command, for a document with the given title. -/
public def GenreProfile.docLine (p : GenreProfile) (title : String) : String :=
  s!"#doc ({p.genre}) {title.quote} =>"

/-- Quotes the strings that a generator gives, for string-valued arguments and metadata. -/
public def quoted (g : LoremGen String) : LoremGen String := do return (← g).quote

/-- Whether a string contains any of the characters of another. -/
def hasAnyOf (s chars : String) : Bool := s.any fun (c : Char) => chars.contains c

namespace GenreProfile

variable (p : GenreProfile)

def directive? (name : String) : Option DirectiveSpec := p.directives.find? (·.name == name)

/-- The kind of a code block with the name and the arguments that this function receives. -/
public def codeBlock? (name args : String) : Option CodeBlockSpec :=
  p.codeBlocks.find? fun s => s.name == name && s.accepts args

/--
The number of nodes that a node counts as when the edit generator chooses the nodes that it edits:
the edit weight of a code block's kind, and 1 for other nodes.
-/
public def editWeight (n : Node ι) : Nat :=
  match n with
  | .block (.code _ name args _) => ((p.codeBlock? name args).map (·.editWeight)).getD 1
  | _ => 1

public def command? (name : String) : Option CommandSpec := p.commands.find? (·.name == name)

def role? (name : String) : Option RoleSpec := p.roles.find? (·.name == name)

/--
Whether a text inline's line breaks are valid: each line that they separate isn't empty and doesn't
start or end with a space.
-/
def validLineBreaks (s : String) : Bool :=
  !s.startsWith "\n" && !s.endsWith "\n" && !s.contains "\n\n" && !s.contains " \n" &&
    !s.contains "\n "

/--
Whether an inline is valid. Links and roles contain only text, emphasis, bold and inline code, and
emphasis and bold don't nest in themselves. With {lit}`lineBreaks`, the inline may be a text inline
with line breaks.
-/
def validInline (lineBreaks inEmph inBold inSpan : Bool) : Inline ι → Bool
  | .text _ s =>
    !s.isEmpty && !s.startsWith " " && !s.endsWith " " &&
      (!s.contains '\n' || lineBreaks && validLineBreaks s)
  | .emph _ c => !inEmph && !c.isEmpty && c.all (validInline false true inBold inSpan)
  | .bold _ c => !inBold && !c.isEmpty && c.all (validInline false inEmph true inSpan)
  | .link _ c t =>
    !inSpan && !c.isEmpty && c.all (validInline false inEmph inBold true) &&
    match t with
    | .url u => !u.isEmpty && !hasAnyOf u " )\n"
    | .ref n => !n.isEmpty
  | .role _ name _ c =>
    !inSpan &&
    match p.role? name with
    | none => false
    | some spec =>
      if spec.inlineContent then !c.isEmpty && c.all (validInline false inEmph inBold true)
      else
        (if h : c.size = 1 then c[0] matches .code .. else false) &&
        c.all (validInline false inEmph inBold true)
  | .image _ alt url => !inSpan && !hasAnyOf alt " []\n" && !url.isEmpty
  | .code _ s =>
    !s.isEmpty && !s.startsWith " " && !s.endsWith " " && !s.any (· == '`') && !s.any (· == '\n')
  | .footnote _ n => !inSpan && !n.isEmpty

/--
Whether some inlines are valid as the contents of a paragraph, a description list item's term or a
footnote definition. With {lit}`lineBreaks`, their text inlines may contain line breaks.
-/
def validInlines (xs : Array (Inline ι)) (lineBreaks := false) : Bool :=
  !xs.isEmpty && xs.all (p.validInline lineBreaks false false false)

/--
Whether no two neighboring blocks are description lists, which would be concretized as one
description list.
-/
def nonAdjacentDescriptionLists (bs : Array (Block ι)) : Bool :=
  (bs.zip (bs.extract 1)).all fun (a, b) => !(a matches .dl .. && b matches .dl ..)

/-- Whether a block is a valid link or footnote definition. -/
def validDef : Block ι → Bool
  | .linkDef _ name url =>
    p.linkDefs && !name.isEmpty && !name.startsWith "^" && !hasAnyOf name " []\n" &&
    !url.isEmpty && !url.any (· == '\n')
  | .footnoteDef _ name c =>
    p.footnoteDefs && !name.isEmpty && !hasAnyOf name " []\n" && p.validInlines c
  | _ => false

/-- Whether a block is valid. {lit}`inDirective` says whether it is inside a directive. -/
public def validBlock (inDirective : Bool) (b : Block ι) : Bool :=
  let siblings (cs : Array (Block ι)) := !cs.isEmpty && nonAdjacentDescriptionLists cs
  match b with
  | .para _ c => p.validInlines c (lineBreaks := true)
  | .ul _ items | .ol _ items =>
    !items.isEmpty && items.all fun i => siblings i.blocks && i.blocks.all (validBlock inDirective)
  | .dl _ items =>
    !items.isEmpty &&
      items.attach.all fun ⟨⟨_, term, bs⟩, _⟩ =>
        p.validInlines term && siblings bs && bs.attach.all fun ⟨c, _⟩ => validBlock inDirective c
  | .blockquote _ bs => siblings bs && bs.all (validBlock inDirective)
  | .directive _ name _ bs =>
    match p.directive? name with
    | none => false
    | some spec =>
      (!inDirective || spec.mayNest) && !bs.isEmpty && bs.all (spec.contains.contains ·.kind) &&
      bs.all (validBlock true) && nonAdjacentDescriptionLists bs
  | .code _ name args lines => (p.codeBlock? name args).isSome && !lines.isEmpty
  | .command _ name _ => (p.command? name).isSome
  | .linkDef .. | .footnoteDef .. => false
termination_by b
decreasing_by all_goals grind

/-- Whether a part is valid. Link and footnote definitions occur only among parts' blocks. -/
def validPart (part : Part ι) : Bool :=
  let fields := part.metadata.map (·.1)
  !part.title.isEmpty && !part.title.any (· == '\n') &&
  fields.all (fun f => p.metadata.any (·.name == f)) &&
  fields.all (fun f => (fields.filter (· == f)).size == 1) &&
  part.blocks.all (fun b => p.validDef b || p.validBlock false b) &&
  nonAdjacentDescriptionLists part.blocks &&
  part.subParts.all validPart
decreasing_by cases part; grind

/--
Whether a document is valid: its parts and blocks are valid, every label that is used has a
definition, and no two definitions have the same label.
-/
public def valid (doc : Part ι) : Bool :=
  let refs := doc.refs
  let defs := doc.defs
  p.validPart doc &&
  refs.links.all defs.links.contains && refs.footnotes.all defs.footnotes.contains &&
  defs.links.allDiff && defs.footnotes.allDiff
