/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import VersoUtil.Elan
import VersoGen.Edit.Script
import VersoGen.Edit.Script.Lemmas
import VersoGen.Edit.Basic.Lemmas
import VersoGen.Edit.Pass.Lemmas
import all VersoGen.Edit.Pass
import VersoGen.Edit.Shrink
import VersoGen.TextEdit.Basic.Lemmas
import VersoGen.TextEdit.Permute.Lemmas
import VersoGen.Edit.Arbitrary
import VersoGen.Edit.Generate
import all VersoGen.Server.Check
import VersoTests.VersoGen.Helpers

set_option doc.verso true

/-!
Tests of the generator of Verso documents and edit scripts, which the reuse tests and the language
server checks use as input. These tests matter when changing the generator, concretization, the
genre profiles or the corpus. They also matter when a change to Verso's elaboration or language
server support makes generated documents behave differently.

A failure of a test that runs the generator itself means that generated documents, edits or LSP
edit sequences don't have the form that the reuse tests and the benchmark rely on, so their results
wouldn't mean what they say. A failure of a test that elaborates generated documents
means either that the generator made text that isn't valid for its genre or that Verso fails on
valid text; the test's output shows which documents failed.
-/

open Lean Errata VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Doc.SurfaceDoc.Unidentified
  VersoGen.Genre VersoGen.Random VersoGen.Text VersoGen.TextEdit VersoGen.Edit
  VersoGen.Edit.Unidentified VersoGen.Server

namespace Verso.Tests.VersoGen.Generator

/-! # Helpers -/

def note (cs : List Block) : Block := .directive "note" "" cs.toArray

def item (cs : List Block) : Item := .mk cs.toArray

def ul (items : List (List Block)) : Block := .ul (items.map item).toArray

def ol (items : List Item) : Block := .ol items.toArray

def quote (cs : List Block) : Block := .blockquote cs.toArray

/-- A description list with one item, whose term is a text. -/
def dl (term : String) (cs : List Block) : Block := .dl #[.mk #[.text term] cs.toArray]

def part (title : String) (blocks : List Block) (subParts : List Part := [])
    (metadata : Array (String × String) := #[]) : Part :=
  .mk title metadata blocks.toArray subParts.toArray

/-- A code block without node IDs, with the given lines. -/
def code (name args : String) (lines : Array String) : Block := .code name args (lines.map .mk)

/-- The text of a document after its {lit}`#doc` line. -/
def body (text : String) : String :=
  -- The body is the second of exactly two pieces around the `=>` that ends the `#doc` line and the
  -- blank line after it.
  match (text.split "=>\n\n").fold (init := (0, none)) fun (n, second?) piece =>
      (n + 1, if n == 1 then some piece else second?) with
  | (2, some b) => b.copy
  | _ => text

/-- Applies an edit at a path in a surface document, with the minimal genre profile. -/
def edited (doc : Part) (path : List Nat) (e : Edit) : Option Part :=
  (Zipper.goto doc path >>= applyEdit minimalProfile e).map (·.root)

/-- The body of a surface document's concretized text, with the minimal genre profile. -/
def concretized (doc : Part) : String := body (concretizeDocument minimalProfile doc)

/-! # Lorem Ipsum -/

/-- The generated text starts with the canonical lorem ipsum passage, whatever the seed. -/
@[test]
def loremCanonical : Test := do
  for seed in [42, 7] do
    result s!"seed {seed}" do
      let ws := LoremGen.runWithSeed (words 8) seed
      assertBEq "Lorem ipsum dolor sit amet, consectetur adipiscing elit," ws

/-- The same seed gives the same text, and different seeds give different text. -/
@[test]
def loremDeterminism : Test := do
  let text (seed : Nat) := LoremGen.runWithSeed (words 300) seed
  assertBEq (text 1) (text 1)
  assertNe (text 1) (text 2)

/--
The generated text doesn't contain any character that Verso treats as markup, since concretization
writes it without escaping it.
-/
@[test]
def loremNoMarkup : Test := do
  let text := LoremGen.runWithSeed (do
    let mut out := ""
    for _ in 0...100 do
      out := out ++ (← sentence) ++ (← Lorem.title) ++ (← Lorem.label)
    return out) 3
  for c in "*_[]{}`\\#:>%$!^|~<".chars do
    assertTrue (!text.contains c) s!"the text contains '{c}'"

/-! # Concretization -/

/-- Directives' delimiters are longer than those of the directives nested in them. -/
@[test]
def concretizeDelimiters : Test := do
  let doc := part "T" [note [para "a", note [para "b", note [para "c"]]], note [para "d"]]
  assertBEq ":::::note
a

::::note
b

:::note
c
:::
::::
:::::

:::note
d
:::
"
    (concretized doc)

/--
Code blocks' fences are longer than any sequence of back-ticks that starts a line of their contents.
-/
@[test]
def concretizeFences : Test := do
  let doc := part "T" [code "plain" "" #["x", "```", "  ````y"], code "plain" "" #["z"]]
  assertBEq "`````plain
x
```
  ````y
`````

```plain
z
```
"
    (concretized doc)

/--
The contents of list items, description list items and blockquotes are indented to their content
column, also when they are nested.
-/
@[test]
def concretizeIndentation : Test := do
  let doc := part "T" [
    ol [item [para "a", ul [[para "b"], [code "plain" "" #["c"], note [para "d"]]]],
      item [para "e"]],
    .dl #[.mk #[.text "Term"] #[para "f", para "g"]],
    quote [para "h", para "i"]
  ]
  assertBEq "1. a

   * b

   * ```plain
     c
     ```

     :::note
     d
     :::

2. e

: Term

  f

  g

> h

  i
"
    (concretized doc)

/--
Lists that follow a list of the same kind use the other marker, so the two stay separate lists.
Description lists have no other marker, so documents with neighboring description lists aren't
valid. In prior versions of concretization, neighboring lists were concretized as one list.
-/
@[test]
def concretizeNeighboringLists : Test := do
  result "markers" do
    let doc := part "T" [ul [[para "a"]], ul [[para "b"]], ul [[para "c"]], ol [item [para "d"]],
      ol [item [para "e"]], note [ul [[para "f"]], ul [[para "g"]]]]
    assertBEq "* a

- b

* c

1. d

1) e

:::note
* f

- g
:::
"
      (concretized doc)
  result "description lists" do
    let dl (t : String) : Block := .dl #[.mk #[.text t] #[para "x"]]
    assertTrue (!minimalProfile.valid (part "T" [dl "a", dl "b"])) "neighboring description lists"
    assertTrue (minimalProfile.valid (part "T" [dl "a", para "p", dl "b"]))
      "separate description lists"

/-- Header levels come from the depth of parts, and parts' metadata blocks follow their headers. -/
@[test]
def concretizeHeaders : Test := do
  let doc := part "T" [para "x"]
    [part "A" [] [part "B" [para "y"]], part "C" [] (metadata := #[("tag", "\"c\"")])]
  assertBEq r#"x

# A

## B

y

# C

%%%
tag := "c"
%%%
"#
    (concretized doc)

/--
Whole documents are concretized with the genre profile's header, the {lit}`#doc` line, metadata and
every kind of inline.
-/
@[test]
def concretizeDocumentWithHeader : Test := do
  let header := minimalProfile.header.foldl (init := "") fun out line => out ++ line ++ "\n"
  let doc := part "A \"quoted\" title" (metadata := #[("draft", "true")]) [
    Block.para #[.text "Some", .emph #[.text "emphasized"], .bold #[.text "bold"],
      .link #[.text "linked"] (.url "https://example.com"), .link #[.text "defined"] (.ref "d"),
      .role "highlight" "" #[.text "role"], .role "term" "" #[.code "t"], .image "alt" "a.png",
      .code "code", .footnote "f"],
    Block.linkDef "d" "https://example.com/d",
    Block.footnoteDef "f" #[.text "A footnote."],
    Block.command "separator" ""
  ]
  assertTrue (minimalProfile.valid doc) "the document is valid"
  let text := concretizeDocument minimalProfile doc
  assertTrue (text.startsWith header) "the text starts with the profile's header"
  assertBEq "#doc (TestGenre) \"A \\\"quoted\\\" title\" =>

%%%
draft := true
%%%

Some _emphasized_ *bold* [linked](https://example.com) [defined][d] {highlight}[role] \
  {term}`t` ![alt](a.png) `code` [^f]

[d]: https://example.com/d

[^f]: A footnote.

{separator}
"
    (text.dropPrefix header).copy

/-! # Surface Document Edits -/

def partsDoc : Part :=
  part "T" [para "a"] [part "A" [para "b"] [part "B" [para "c"]], part "C" [para "d"]]

/--
Part edits and sibling edits of parts have the expected effect on the surface document, and the
edits that would give an invalid document don't apply.
-/
@[test]
def partEdits : Test := do
  let b := part "B" [para "c"]
  let c := part "C" [para "d"]
  result "title" do
    assertBEq (some (part "T" [para "a"] [part "A" [para "b"] [b], part "New" [para "d"]]))
      (edited partsDoc [2] (.setTitle "New"))
  result "metadata" do
    let tagged (v : String) := part "A" [para "b"] [b] (metadata := #[("tag", v)])
    assertBEq (some (part "T" [para "a"] [tagged "\"x\"", c]))
      (edited partsDoc [1] (.addMetadata "tag" "\"x\""))
    let withTag := (edited partsDoc [1] (.addMetadata "tag" "\"x\"")).get!
    assertBEq (some partsDoc) (edited withTag [1] (.removeMetadata "tag"))
    assertBEq (some (part "T" [para "a"] [tagged "\"y\"", c]))
      (edited withTag [1] (.changeMetadata "tag" "\"y\""))
    assertBEq none (edited partsDoc [1] (.addMetadata "unknown" "1"))
  result "insert and delete" do
    assertBEq (some (part "T" [para "a"] [part "A" [para "b"] [b], c, part "D" []]))
      (edited partsDoc [2] (.insertSibling 1 (.part (part "D" []))))
    assertBEq (some (part "T" [para "a"] [part "A" [para "b"] [b]]))
      (edited partsDoc [2] (.deleteSibling 0))
    -- Blocks can't follow a sub-part.
    assertBEq none (edited partsDoc [2] (.insertSibling 1 (.block (para "e"))))
  result "wrap, deparent and reparent" do
    assertBEq (some (part "T" [para "a"] [part "W" [] [part "A" [para "b"] [b], c]]))
      (edited partsDoc [1] (.wrap 0 2 (.part "W")))
    assertBEq (some (part "T" [para "a"] [part "A" [para "b"], b, c]))
      (edited partsDoc [1] (.deparent 0))
    assertBEq (some (part "T" [para "a"] [part "A" [para "b"] [b, c]]))
      (edited partsDoc [1] (.reparent 0))

-- The paragraphs of the document `blocksDoc`, and those that the tests of its edits insert.

def acorns : Block := para "Acorns fall."

def bark : Block := para "Bark peels."

def cones : Block := para "Cones open."

def ferns : Block := para "Ferns uncurl."

def grass : Block := para "Grass grows."

def moss : Block := para "Moss spreads."

def roots : Block := para "Roots drink."

def buds : Block := para "Buds swell."

def willows : Block := para "Willows bend."

def blocksDoc : Part :=
  part "T" [note [acorns, bark, cones], ul [[ferns], [grass]], quote [moss], roots]

/--
Sibling edits, directive edits and list item edits have the expected effect on the surface
document, and the edits that would give an invalid document don't apply.
-/
@[test]
def containerEdits : Test := do
  let abc := note [acorns, bark, cones]
  let xy := ul [[ferns], [grass]]
  let q : Block := quote [moss]
  result "insert and delete" do
    assertBEq (some (part "T" [note [acorns, buds, bark, cones], xy, q, roots]))
      (edited blocksDoc [0, 0] (.insertSibling 1 (.block buds)))
    assertBEq (some (part "T" [note [bark, cones], xy, q, roots]))
      (edited blocksDoc [0, 0] (.deleteSibling 0))
    -- Insertion before the focus gives a new first child.
    assertBEq (some (part "T" [note [buds, acorns, bark, cones], xy, q, roots]))
      (edited blocksDoc [0, 0] (.insertSibling 0 (.block buds)))
    assertBEq (some (part "T" [buds, abc, xy, q, roots]))
      (edited blocksDoc [0] (.insertSibling 0 (.block buds)))
    -- Containers keep at least one child.
    assertBEq none (edited blocksDoc [2, 0] (.deleteSibling 0))
  result "wrap, deparent and reparent" do
    assertBEq (some (part "T" [note [quote [acorns, bark], cones], xy, q, roots]))
      (edited blocksDoc [0, 0] (.wrap 0 2 .blockquote))
    assertBEq (some (part "T" [note [ul [[acorns]], bark, cones], xy, q, roots]))
      (edited blocksDoc [0, 0] (.wrap 0 1 .ul))
    assertBEq (some (part "T" [acorns, bark, cones, xy, q, roots]))
      (edited blocksDoc [0] (.deparent 0))
    assertBEq (some (part "T" [abc, ferns, grass, q, roots]))
      (edited blocksDoc [1] (.deparent 0))
    assertBEq (some (part "T" [abc, xy, quote [moss, roots]]))
      (edited blocksDoc [2] (.reparent 0))
    assertBEq (some (part "T" [abc, ul [[ferns], [grass, q]], roots]))
      (edited blocksDoc [1] (.reparent 0))
    -- Paragraphs can't have children.
    assertBEq none (edited blocksDoc [3] (.reparent 0))
  result "directives" do
    -- Directives change name and arguments, as the profile allows.
    assertBEq
      (some (part "T" [Block.directive "aside" "\"Title\"" #[acorns, bark, cones], xy, q, roots]))
      (edited blocksDoc [0] (.changeDirective "aside" "\"Title\""))
    assertBEq none (edited blocksDoc [0] (.changeDirective "unknown" ""))
    -- `aside` may not occur inside a directive.
    assertBEq none
      (edited (part "T" [note [note [acorns]]]) [0, 0] (.changeDirective "aside" "\"Title\""))
  result "list items" do
    assertBEq (some (part "T" [abc, ul [[ferns], [grass], [willows]], q, roots]))
      (edited blocksDoc [1, 1] (.insertSibling 1 (.item (item [willows]))))
    assertBEq (some (part "T" [abc, ul [[grass]], q, roots]))
      (edited blocksDoc [1, 0] (.deleteSibling 0))
    assertBEq none (edited blocksDoc [1, 0] (.insertSibling 0 (.block willows)))
    assertBEq (some (part "T" [abc, ul [[willows], [ferns], [grass]], q, roots]))
      (edited blocksDoc [1, 0] (.insertSibling 0 (.item (item [willows]))))

def paraDoc : Part :=
  part "T" [Block.para #[.text "one two three", .emph #[.text "four"], .text "five"]]

/--
Inline edits have the expected effect on a paragraph's inlines, and the edits that would give an
invalid document don't apply.
-/
@[test]
def paragraphEdits : Test := do
  let withInlines (c : Array Inline) : Option Part := some (part "T" [Block.para c])
  let four : Inline := .emph #[.text "four"]
  result "text" do
    assertBEq (withInlines #[.text "one new words two three", four, .text "five"])
      (edited paraDoc [0] (.editText 0 1 0 "new words"))
    assertBEq (withInlines #[.text "three", four, .text "five"])
      (edited paraDoc [0] (.editText 0 0 2 ""))
    assertBEq (withInlines #[four, .text "five"]) (edited paraDoc [0] (.editText 0 0 3 ""))
  result "wrap and unwrap" do
    assertBEq (withInlines #[.bold #[.text "one two three", four], .text "five"])
      (edited paraDoc [0] (.wrapInlines 0 2 (.bold #[])))
    assertBEq
      (withInlines #[.link #[.text "one two three"] (.url "https://example.com"), four,
        .text "five"])
      (edited paraDoc [0] (.wrapInlines 0 1 (.link #[] (.url "https://example.com"))))
    assertBEq (withInlines #[.role "highlight" "" #[.text "one two three"], four, .text "five"])
      (edited paraDoc [0] (.wrapInlines 0 1 (.role "highlight" "" #[])))
    -- Emphasis doesn't nest in emphasis.
    assertBEq none (edited paraDoc [0] (.wrapInlines 1 2 (.emph #[])))
    assertBEq (withInlines #[.text "one two three", .text "four", .text "five"])
      (edited paraDoc [0] (.unwrapInline 1))
    assertBEq none (edited paraDoc [0] (.unwrapInline 0))
  result "insert and remove" do
    assertBEq (withInlines #[.text "one two three", .code "x", four, .text "five"])
      (edited paraDoc [0] (.insertInline 1 (.code "x")))
    assertBEq (withInlines #[.image "i" "i.png", .text "one two three", four, .text "five"])
      (edited paraDoc [0] (.insertInline 0 (.image "i" "i.png")))
    assertBEq (withInlines #[.text "one two three", four]) (edited paraDoc [0] (.removeInline 2))
    -- Footnote uses need a definition.
    assertBEq none (edited paraDoc [0] (.insertInline 0 (.footnote "f")))

/--
A paragraph's text may have line breaks, but text in emphasis may not. A line after a line break in
a list item is indented like the item's other lines.
-/
@[test]
def paragraphLineBreaks : Test := do
  let broken := edited paraDoc [0] (.editText 0 1 2 "two\nthree")
  assertBEq (some (part "T" [Block.para #[.text "one two\nthree", .emph #[.text "four"],
    .text "five"]])) broken
  assertTrue (!minimalProfile.valid (part "T" [Block.para #[.emph #[.text "one\ntwo"]]]))
    "a line break in emphasis"
  let inItem := part "T" [ul [[.para #[.text "one\ntwo"]]]]
  assertBEq "* one\n  two\n" (concretized inItem)

/--
Edits of code blocks, block commands, and link and footnote definitions have the expected effect,
and the edits that would give an invalid document don't apply.
-/
@[test]
def leafEdits : Test := do
  let codeBlock := code "plain" "" #["a", "b"]
  let command : Block := .command "separator" ""
  let use : Block := .para #[.link #[.text "l"] (.ref "d")]
  let definition : Block := .linkDef "d" "https://example.com"
  let doc := part "T" [codeBlock, command, use, definition]
  result "code blocks" do
    assertBEq (some (part "T" [code "plain" "" #["a", "x", "y"], command, use, definition]))
      (edited doc [0]
        (.changeLines
          { label := "change line", start := 1, count := 1, lines := #[Line.mk "x", Line.mk "y"] }))
    assertBEq none
      (edited doc [0]
        (.changeLines { label := "remove line", start := 0, count := 2, lines := #[] }))
  result "block commands" do
    assertBEq (some (part "T" [codeBlock, .command "separator" "x", use, definition]))
      (edited doc [1] (.changeCommandArgs "x"))
  result "definitions" do
    assertBEq (some (part "T" [codeBlock, command, use, .linkDef "d" "https://example.org"]))
      (edited doc [3] (.changeLinkDef "https://example.org"))
    -- Definitions whose labels are used can't be deleted, and labels are unique.
    assertBEq none (edited doc [3] (.deleteSibling 0))
    assertBEq none
      (edited doc [0] (.insertSibling 0 (.block (.linkDef "d" "https://example.com"))))
    let footnote : Block := .footnoteDef "n" #[.text "New."]
    assertBEq (some (part "T" [codeBlock, command, use, definition, footnote]))
      (edited doc [3] (.insertSibling 1 (.block footnote)))
    -- Definitions occur only among parts' blocks.
    assertBEq none
      (edited (part "T" [note [para "a"]]) [0, 0]
        (.insertSibling 0 (.block (.footnoteDef "n" #[.text "New."]))))

/-! # The Edit Generator -/

/--
Edits at paths replay like generated edits, and paths before the previous edit's node are errors,
since edits are recorded in document order.
-/
@[test]
def pathEdits : Test := do
  let edits := [
    (PathEdit.mk [0, 1] (.editText 0 0 0 "new"), SplitStrategy.wholeHunks),
    (.mk [1, 1] (.insertSibling 1 (.item (item [willows]))), .typing),
    (.mk [3] (.editText 0 0 1 "Leaves"), .garbage)
  ]
  match pathScript minimalProfile blocksDoc edits with
  | .error e => failHere e
  | .ok script =>
    let expected := part "T" [note [acorns, para "new Bark peels.", cones],
      ul [[ferns], [grass], [willows]], quote [moss], para "Leaves drink."]
    assertBEq (some expected) ((replayDoc script.base script.recorded).map (·.eraseIds))
  -- Paths before the previous edit's node are errors.
  assertTrue (pathScript minimalProfile blocksDoc [(.mk [3] (.editText 0 0 1 "Leaves"), .typing),
    (.mk [0, 1] (.editText 0 0 0 "new"), .typing)] matches .error _)
    "a path before the previous edit"

/--
An edit pass without edits runs out of fuel when its fuel is one less than the document's number of
nodes, and reaches the end of the document when its fuel is that number. Neither construction nor
the edit generator's pass runs out of fuel with the default parameters.
-/
@[test]
def passReportsFuel : Test := do
  for p in profiles do
    result p.name do
      for seed in 0...10 do
        let (base, construction?, edits?) := LoremGen.runWithSeed (seed := seed) do
          let (doc, construction?) ← genDocument p {}
          let base ← LoremGen.withIds doc.assignIds
          let (_, _, edits?) ← generateEdits p {} 6 base
          return (base, construction?, edits?)
        assertBEq none construction?
        assertBEq none edits?
        let pass (fuel : Nat) :=
          editPassWith (firstChange p) (fun _ _ s => (none, s)) fuel (.start base) 0 0 ()
        assertTrue (pass (base.nodeCount - 1)).outOfFuel
          s!"seed {seed}: the pass runs out with one visit less than the nodes"
        assertTrue (!(pass base.nodeCount).outOfFuel)
          s!"seed {seed}: the pass reaches the end with one visit for each node"

/-! # Sizes -/

/--
The default parameters have the sizes {name}`Sizes.small`: 12 top-level blocks, 3 parts and the
default numbers of children. Sizes round-trip through JSON, and a range whose lower end is above its
upper end doesn't decode.
-/
@[test]
def smallIsDefault : Test := do
  assertBEq (toJson Sizes.small).compress (toJson ({} : Params).sizes).compress
  assertBEq 12 Sizes.small.topLevelBlocks
  assertBEq 3 Sizes.small.parts
  for (name, sizes) in Sizes.named do
    result name do
      let decoded : Except String Sizes := fromJson? (toJson sizes)
      assertBEq (some (toJson sizes).compress) (decoded.toOption.map (toJson · |>.compress))
  let reversed := Json.mkObj [("listItems", toJson #[3, 1]), ("itemBlocks", toJson #[1, 2]),
    ("descriptionItems", toJson #[1, 3]), ("quoteBlocks", toJson #[1, 2]),
    ("directiveBlocks", toJson #[1, 4])]
  assertTrue ((fromJson? reversed : Except String ContainerSizes) matches .error _)
    "a reversed range doesn't decode"

/-- A container's place in a document and its number of children. -/
structure ContainerSize where
  /-- Whether the container is a top-level block or an item of one. -/
  outermost : Bool
  /-- Whether the container is an item of a list or a description list. -/
  item : Bool
  children : Nat

/--
The containers in a block, the block included. {name}`outermost` says whether the block is a
top-level block.
-/
partial def containers (outermost : Bool) (b : Block) : Array ContainerSize :=
  let withBlocks (item : Bool) (bs : Array Block) :=
    #[{ outermost, item, children := bs.size }] ++ bs.flatMap (containers false)
  let list (n : Nat) := #[{ outermost, item := false, children := n : ContainerSize }]
  match b with
  | .ul items | .ol items => list items.size ++ items.flatMap (withBlocks true ·.blocks)
  | .dl items => list items.size ++ items.flatMap (withBlocks true ·.blocks)
  | .blockquote bs | .directive _ _ bs => withBlocks false bs
  | _ => #[]

/-- The top-level blocks of a part and of its sub-parts, without link and footnote definitions. -/
partial def topLevelBlocks (part : Part) : Array Block :=
  part.blocks.filter (fun b => !(b matches .linkDef .. | .footnoteDef ..)) ++
    part.subParts.flatMap topLevelBlocks

/--
The numbers of top-level blocks and of children of containers in generated documents are those of
their sizes. In small documents, containers have one to four children and items one or two. Medium
documents have 36 top-level blocks, and those that are containers have three to eight or 60 to 140
children, with one to three in each item. In very large documents, some top-level containers have
20 to 200 children; the test uses 120 top-level blocks in place of 480. Every other container is as
in small documents. Sizes that are none of the three, with five top-level blocks and every top-level
container large with six children, give such documents.
-/
@[test]
def containerSizesPerClass : Test := do
  let small (c : ContainerSize) := 1 ≤ c.children && c.children ≤ (if c.item then 2 else 4)
  for p in profiles do
    let sample (sizes : Sizes) (seeds : List Nat) : TestM (Array ContainerSize) := do
      let mut out := #[]
      for seed in seeds do
        let blocks := topLevelBlocks (LoremGen.runWithSeed (genDocument p { sizes }) seed).1
        assertBEq sizes.topLevelBlocks blocks.size
        out := out ++ blocks.flatMap (containers true)
      return out
    result s!"{p.name} small" do
      let cs ← sample .small (List.range 10)
      assertTrue (cs.all small) "every container is small"
    result s!"{p.name} medium" do
      let cs ← sample .medium (List.range 4)
      let (outer, inner) := cs.partition (·.outermost)
      assertTrue (inner.all small) "every container inside a top-level block's is small"
      assertTrue (outer.all fun c => if c.item then 1 ≤ c.children && c.children ≤ 3
          else 3 ≤ c.children && c.children ≤ 8 || 60 ≤ c.children && c.children ≤ 140)
        "every top-level container has three to eight or 60 to 140 children, and one to three in \
          each item"
    result s!"{p.name} very large" do
      let cs ← sample { Sizes.veryLarge with topLevelBlocks := 120, parts := 40 } (List.range 3)
      let large (c : ContainerSize) :=
        c.outermost && !c.item && 20 ≤ c.children && c.children ≤ 200
      assertTrue (cs.all fun c => small c || large c)
        "every container is small or a large top-level block"
      assertTrue (cs.any large && cs.any small) "some containers are large and some are small"
    result s!"{p.name} other sizes" do
      let six : ContainerSizes := {
        listItems := 6...=6
        descriptionItems := 6...=6
        quoteBlocks := 6...=6
        directiveBlocks := 6...=6 }
      let cs ← sample { topLevelBlocks := 5, parts := 0, largeChance := 100, large := six }
        (List.range 10)
      let (outer, inner) := cs.partition (·.outermost)
      assertTrue (inner.all small) "every container inside a top-level block's is small"
      assertTrue (outer.all fun c => if c.item then small c else c.children == 6)
        "every top-level container has six children"
      assertTrue (!outer.isEmpty) "some top-level blocks are containers"

/--
Edit scripts of medium and very large documents replay, their surface documents are valid, their
edits are in document order and change the text, and each edit sequence reaches its target.
-/
@[test]
def editScriptsPerClass : Test := do
  let classes : List (String × Params × List Nat) := [
    ("medium", { sizes := .medium }, List.range 4),
    ("very large", { sizes := { Sizes.veryLarge with topLevelBlocks := 120, parts := 40 } }, [0])]
  for p in profiles do
    for (name, params, seeds) in classes do
      result s!"{p.name} {name}" do
        let mut edits := 0
        for seed in seeds do
          let script := (generateScript p params seed 8).script
          edits := edits + script.edits.size
          assertTrue (p.valid script.base) s!"seed {seed}: the base surface document is valid"
          for k in 1...=script.edits.size do
            assertTrue ((replayDoc script.base (script.recorded.take k)).any p.valid)
              s!"seed {seed}: the surface document after edit {k} is valid"
          match script.replay with
          | .error e => failHere s!"seed {seed}: {e}"
          | .ok r =>
            let mut prev : String.Pos.Raw := 0
            for seq in r.sequences, before in r.texts, after in r.texts.extract 1,
                i in 0...r.sequences.size do
              assertTrue (before != after) s!"seed {seed}: edit {i} changes the text"
              let first := before.firstDiffPos after
              assertTrue (first ≥ prev) s!"seed {seed}: edit {i} is before the previous edit"
              prev := first
              assertTrue (seq.foldl applyTextEdit before == after)
                s!"seed {seed}: edit {i} reaches its target"
        assertTrue (edits > 0) "the scripts have edits"

/--
Generated documents are valid and are the result of their construction edits, replayed from the
empty document, and in some of them a definition follows its use.
-/
@[test]
def constructionReplays : Test := do
  let definitionsAfterUse ← IO.mkRef 0
  for p in profiles do
    result p.name do
      for seed in 0...30 do
        let params : Params := { sizes := { topLevelBlocks := 12, parts := 3 } }
        let (doc, history, _) := LoremGen.runWithSeed (constructDocument p params) seed
        assertTrue (p.valid doc) s!"seed {seed}: the document is valid"
        assertBEq (some doc) (replayDoc emptyDocument history)
        for ⟨_, e⟩ in history do
          if let .reference r := e then
            if r.place != .beforeBlock then definitionsAfterUse.modify (· + 1)
  assertTrue ((← definitionsAfterUse.get) > 0) "some definition follows its use"

/--
The edits of generated edit scripts are in document order, and every edit changes the text. In
prior versions of the generator, the traversal continued from a node's first child after an edit of
its children, and some edits left the text unchanged.
-/
@[test]
def editsInDocumentOrder : Test := do
  for p in profiles do
    result p.name do
      for seed in 0...30 do
        let script := (generateScript p {} seed 8).script
        match script.replay with
        | .error e => failHere s!"seed {seed}: {e}"
        | .ok r =>
          let mut prev : String.Pos.Raw := 0
          for i in 0...(r.texts.size - 1) do
            let before := r.texts[i]!
            let after := r.texts[i + 1]!
            assertTrue (before != after) s!"seed {seed}: edit {i} changes the text"
            let first := before.firstDiffPos after
            assertTrue (first ≥ prev)
              s!"seed {seed}: edit {i} changes the text at {repr first}, before the previous \
                edit's change at {repr prev}"
            prev := first

/-- The path of the focus after an edit at a path, or {name}`none` if the edit doesn't apply. -/
def focusAfter (doc : Part) (path : List Nat) (e : Edit) : Option (List Nat) :=
  (Zipper.goto doc path >>= applyEdit minimalProfile e).map (·.indexPath)

/--
After an edit, the zipper's focus is where the traversal continues with {lit}`next?`. Each comment
says which node the traversal visits next.
-/
@[test]
def focusAfterEdits : Test := do
  -- An inserted node, whose children come next.
  assertBEq (some [0, 1]) (focusAfter blocksDoc [0, 0] (.insertSibling 1 (.block (para "n"))))
  -- A node inserted before the focus, whose children and then the former focus come next.
  assertBEq (some [0, 0]) (focusAfter blocksDoc [0, 0] (.insertSibling 0 (.block (para "n"))))
  -- A new container, whose first child, the former focus, comes next.
  assertBEq (some [0, 0]) (focusAfter blocksDoc [0, 0] (.wrap 0 2 .blockquote))
  -- Before the node at the index of a deleted one, so that this node comes next.
  assertBEq (some [0]) (focusAfter blocksDoc [0, 0] (.deleteSibling 0))
  assertBEq (some [0, 1]) (focusAfter blocksDoc [0, 2] (.deleteSibling 0))
  assertBEq (some [2, 0]) (focusAfter blocksDoc [3] (.deleteSibling 0))
  -- Before the first former child of a deparented block.
  assertBEq (some [0, 2]) (focusAfter blocksDoc [1] (.deparent 0))
  -- Before the moved node of a reparent, which is in the last item of a list here.
  assertBEq (some [1, 1, 0]) (focusAfter blocksDoc [1] (.reparent 0))
  assertBEq (some [2, 0]) (focusAfter blocksDoc [2] (.reparent 0))
  -- A deparented part, whose blocks come next.
  assertBEq (some [1]) (focusAfter partsDoc [1] (.deparent 0))
  -- A part without sub-parts can't be deparented, and the document's part has no siblings.
  assertBEq none (focusAfter partsDoc [2] (.deparent 0))
  assertBEq none (focusAfter partsDoc [] (.deleteSibling 0))

/--
Reference edits insert a use into a paragraph and its definition at the place that the edit gives,
and the zipper stays at the paragraph. With {name}`DefinitionPlace.documentEnd`, the definition goes
after the last block of the last part.
-/
@[test]
def referenceEdits : Test := do
  let use : Block := .para #[.text "b", .footnote "f"]
  let definition : Block := .footnoteDef "f" #[.text "Note."]
  let edit (place : DefinitionPlace) : Edit :=
    .reference (.mk (index := 1) (use := .footnote "f") definition place)
  let b := part "B" [para "c"]
  result "before the block" do
    assertBEq (some (part "T" [para "a"] [part "A" [definition, use] [b], part "C" [para "d"]]))
      (edited partsDoc [1, 0] (edit .beforeBlock))
    assertBEq (some [1, 1]) (focusAfter partsDoc [1, 0] (edit .beforeBlock))
  result "after the block" do
    assertBEq (some (part "T" [para "a"] [part "A" [use, definition] [b], part "C" [para "d"]]))
      (edited partsDoc [1, 0] (edit .afterBlock))
  result "at the end of the document" do
    assertBEq (some (part "T" [para "a"] [part "A" [use] [b], part "C" [para "d", definition]]))
      (edited partsDoc [1, 0] (edit .documentEnd))
    assertBEq (some [1, 0]) (focusAfter partsDoc [1, 0] (edit .documentEnd))
  result "at a part" do
    assertBEq none (edited partsDoc [1] (edit .afterBlock))

/--
Generated edit scripts have at most the number of edits wanted. With up to eight edits wanted, at
least 40 of 50 small scripts have exactly that many. With 30 wanted, a small document runs out of
nodes that take an edit, and most scripts have fewer.
-/
@[test]
def editCounts : Test := do
  for p in profiles do
    for wanted in [1, 4, 8, 30] do
      result s!"{p.name} {wanted}" do
        let mut exact := 0
        for seed in 0...50 do
          let script := (generateScript p {} seed wanted).script
          assertTrue (script.edits.size ≤ wanted)
            s!"seed {seed}: {script.edits.size} edits of {wanted} wanted"
          if script.edits.size == wanted then exact := exact + 1
        if wanted ≤ 8 then
          assertTrue (exact ≥ 40) s!"{exact} of 50 scripts have {wanted} edits"

/--
The tenth of a document where each of the recorded edits is made. The document's nodes are laid out
in document order, each as long as its edit weight in the genre profile {name}`p`, and an edit's
tenth is the one that contains the middle of its node. Each edit's tenth is of the document that it
edits. An edit without a node or that doesn't apply is an error.
-/
def editTenths (p : GenreProfile) (doc : Part NodeId) (es : List (RecordedEdit NodeId)) :
    Except String (Array Nat) := do
  let mut z := Zipper.start doc
  let mut out := #[]
  for e in es, i in 0...es.length do
    let some atEdit := z.nextN e.steps | throw s!"edit {i} has no node"
    let total := nodesAhead p (.start atEdit.root)
    let before := total - nodesAhead p atEdit
    out := out.push ((20 * before + 10 * p.editWeight atEdit.focus) / (2 * total))
    let some z' := e.edit.apply atEdit | throw s!"edit {i} doesn't apply"
    z := z'
  return out

/--
Each node of a document is chosen for an edit in proportion to its edit weight, so the tenths of
{name}`editTenths` have about equal shares of the edits. Each tenth has between 6 and 15 percent of
the edits of 300 small scripts with 4 edits each, and between 5 and 18 percent of the edits of 50
medium scripts with 8 edits each.
-/
@[test]
def editPlacesUniform : Test := do
  let samples : List (String × Params × Nat × List Nat × Nat × Nat) := [
    ("small", {}, 4, List.range 150, 6, 15),
    ("medium", { sizes := .medium }, 8, List.range 25, 5, 18)]
  for (name, params, wanted, seeds, least, most) in samples do
    result name do
      let mut counts : Array Nat := .replicate 10 0
      for p in profiles do
        for seed in seeds do
          let script := (generateScript p params seed wanted).script
          for t in ← IO.ofExcept (editTenths p script.base script.recorded) do
            counts := counts.modify t (· + 1)
      let total := counts.foldl (· + ·) 0
      assertTrue (counts.all fun c => least * total ≤ 100 * c && 100 * c ≤ most * total)
        s!"edits in each tenth: {counts}"

/--
The same genre profile, parameters and seed give the same edit script and the same replayed texts,
and another seed gives another script.
-/
@[test]
def scriptDeterminism : Test := do
  for p in profiles do
    result p.name do
      let s1 := (generateScript p {} 11 5).script
      let s2 := (generateScript p {} 11 5).script
      assertBEq (toJson s1).compress (toJson s2).compress
      assertNe (toJson s1).compress (toJson (generateScript p {} 12 5).script).compress
      match s1.replay, s2.replay with
      | .ok r1, .ok r2 => assertBEq r1.texts r2.texts
      | _, _ => failHere "replay failed"

/--
No edit has a reordering seed with a reorder chance of 0, and every edit has one with a chance of
100. Over many seeds, the share of edits with a reordering seed is near the default chance. The
chance doesn't change the base document or the edits, and a script generated twice is the same.
-/
@[test]
def reorderChanceKept : Test := do
  -- The base document and the edits without their reordering seeds
  let withoutSeeds (s : EditScript NodeId) : String :=
    (toJson (s.base, s.edits.map ({ · with permuteSeed? := none }))).compress
  let mut reordered := 0
  let mut total := 0
  for p in profiles do
    for seed in 0...40 do
      let never := (generateScript p { reorderChance := 0 } seed 8).script
      let always := (generateScript p { reorderChance := 100 } seed 8).script
      let default := (generateScript p {} seed 8).script
      result s!"{p.name} {seed}" do
        assertTrue (never.edits.all (·.permuteSeed?.isNone)) "no edit has a seed with chance 0"
        assertTrue (always.edits.all (·.permuteSeed?.isSome))
          "every edit has a seed with chance 100"
        assertBEq (withoutSeeds always) (withoutSeeds never)
        assertBEq (withoutSeeds default) (withoutSeeds never)
        assertBEq (toJson default).compress
          (toJson (generateScript p {} seed 8).script).compress
      reordered := reordered + (default.edits.filter (·.permuteSeed?.isSome)).size
      total := total + default.edits.size
  let percent := ({} : Params).reorderChance
  assertTrue ((percent - 8) * total ≤ 100 * reordered && 100 * reordered ≤ (percent + 8) * total)
    s!"{reordered} of {total} edits have a reordering seed"

/--
Applying each edit sequence as LSP edits to the text before it gives exactly the text after it. The
theorem {name}`EditScript.toLspEdits?_eq_some_of_replay_eq_ok` proves it for the replacements, and
this test checks the conversion of their positions to LSP positions.
-/
@[test]
def sequencesReachTargets : Test := do
  for p in profiles do
    for seed in 0...20 do
      result s!"{p.name} {seed}" do
        let script := (generateScript p {} seed 5).script
        match script.replay with
        | .error e => failHere e
        | .ok r =>
          for seq in r.sequences, i in 0...r.sequences.size do
            let text := seq.foldl applyTextEdit r.texts[i]!
            assertTrue (text == r.texts[i + 1]!) s!"edit {i} reaches its target"

/-! # Node IDs -/

/-- The node IDs of a surface document with node IDs, in document order. -/
def idsOf (doc : SurfaceDoc.Part NodeId) : Array NodeId :=
  ((doc.mapIdsM (m := StateM (Array NodeId)) fun i => modify (·.push i)).run #[]).2

/--
Tests that the nodes, inlines and lines inserted or created by the edits of generated edit scripts
have node IDs that didn't occur in earlier surface documents.
-/
@[test]
def generatedNodeIds : Test := do
  for p in profiles do
    result p.name do
      for seed in 0...30 do
        let script := (generateScript p {} seed 30).script
        let docs ← IO.ofExcept script.surfaceDocs
        let mut seen : Std.HashSet NodeId := {}
        let mut previous : Std.HashSet NodeId := {}
        for doc in docs, k in 0...docs.size do
          let ids := idsOf doc
          let reused := ids.filter fun i => !previous.contains i && seen.contains i
          assertTrue reused.isEmpty s!"seed {seed}, document {k}: new node IDs are new"
          seen := seen.insertMany ids
          previous := Std.HashSet.ofArray ids

/-- The node IDs from {name}`start` up to {name}`stop`, with {name}`stop` excluded. -/
def idRange (start stop : NodeId) : Array NodeId := Array.range' start (stop - start)

/--
Tests that applying an edit leaves each remaining node and inline with its own node ID, in its place
in document order. The nodes and inlines inserted or created by the edit have the edit's node IDs.
-/
@[test]
def applyKeepsNodeIds : Test := do
  -- The node IDs in document order: the part 0, the paragraph 1 with its text 2, and the
  -- paragraph 3 with its text 4. The note 5 has its paragraph 6 with the text 7. The paragraph 8
  -- has its inlines 9 to 12. The description list 13 has its item 14, its term's text 15, and its
  -- paragraph 16 with the text 17. The edit's node IDs start at 18.
  let a := para "a"
  let b := para "b"
  let c := note [para "c"]
  let f : Inline := .emph #[.text "f"]
  let g : Inline := .code "g"
  let d : Block := .para #[.text "d e", f, g]
  let l := dl "k" [para "l"]
  let doc := part "T" [a, b, c, d, l]
  let withD (content : Array Inline) := part "T" [a, b, c, .para content, l]
  let reference : Edit :=
    .reference (.mk 0 (.footnote "n") (.footnoteDef "n" #[.text "A note."]) .afterBlock)
  let cases : List (String × List Nat × Edit × Part × Array NodeId) := [
    ("wrap", [0], .wrap 0 2 .ul, part "T" [ul [[a, b]], c, d, l], #[0, 18, 19] ++ idRange 1 18),
    ("deparent", [2], .deparent 0, part "T" [a, b, para "c", d, l], idRange 0 5 ++ idRange 6 18),
    ("deparent a description list", [4], .deparent 0, part "T" [a, b, c, d, para "l"],
      idRange 0 13 ++ idRange 16 18),
    ("reparent", [2], .reparent 0, part "T" [a, b, note [para "c", d], l], idRange 0 18),
    ("edit text", [3], .editText 0 1 1 "x", withD #[.text "d x", f, g], idRange 0 18),
    ("insert an inline", [3], .insertInline 1 (.code "h"), withD #[.text "d e", .code "h", f, g],
      idRange 0 10 ++ #[18] ++ idRange 10 18),
    ("remove an inline", [3], .removeInline 2, withD #[.text "d e", f],
      idRange 0 12 ++ idRange 13 18),
    ("wrap inlines", [3], .wrapInlines 0 2 (.bold #[]), withD #[.bold #[.text "d e", f], g],
      idRange 0 9 ++ #[18] ++ idRange 9 18),
    ("unwrap an inline", [3], .unwrapInline 1, withD #[.text "d e", .text "f", g],
      idRange 0 10 ++ idRange 11 18),
    ("reference", [0], reference,
      part "T" [.para #[.footnote "n", .text "a"], .footnoteDef "n" #[.text "A note."], b, c, d, l],
      #[0, 1, 18, 2, 19, 20] ++ idRange 3 18),
    ("add sub-parts", [], .addSubParts 2, part "T" [a, b, c, d, l] [part "" [], part "" []],
      idRange 0 20)
  ]
  for (name, path, e, expected, ids) in cases do
    result name do
      let (doc, e) := (do return (← doc.assignIds, ← e.assignIds)).run' 0
      let some z := Zipper.goto doc path | failHere s!"no node at {path}"
      let some z' := e.apply z | failHere "the edit doesn't apply"
      assertBEq expected z'.root.eraseIds
      assertBEq ids (idsOf z'.root)

/-! # Splitting -/

/-- Applies LSP edits, giving each intermediate text. -/
def states (text : String) (seq : Array Lsp.TextEdit) : Array String :=
  seq.foldl (fun acc e => acc.push (applyTextEdit acc.back! e)) #[text]

/--
Each splitting strategy reaches the new text through its own kind of intermediate texts: whole hunks
in one LSP edit per replacement, typing in edits of at most four characters, garbage with a piece of
nonsense inserted before each replacement and removed after it, and typo with a piece inserted and
removed before each replacement.
-/
@[test]
def splitStrategies : Test := do
  let old := concretizeDocument minimalProfile blocksDoc
  let new := concretizeDocument minimalProfile
    ((edited blocksDoc [1] (.wrap 0 2 (.directive "note" ""))).get!)
  let reps := textDiff old new
  assertBEq 2 reps.size
  let splitEdits (strategy : SplitStrategy) (seed : Nat) : TestM (Array Lsp.TextEdit) := do
    let some (_, edits) :=
        toLspEdits? old (runWithSeed (splitReplacements strategy old reps) seed)
      | failHere "the split replacements don't apply"
    return edits
  result "whole hunks" do
    let whole ← splitEdits .wholeHunks 0
    assertBEq reps.size whole.size
    assertBEq new (states old whole).back!
  result "typing" do
    -- Some intermediate text has the directive's opening delimiter but not yet its closing one.
    let typed ← splitEdits .typing 5
    let typedStates := states old typed
    assertBEq new typedStates.back!
    let longest := reps.foldl (fun m r => max m r.text.length) 0
    assertTrue (typed.all (·.newText.length < longest)) "typed edits are shorter than the hunks"
    let openers (s : String) := (s.split '\n').fold (init := 0) fun n line =>
      if line.startsWith ":::" then n + 1 else n
    assertTrue (typedStates.any (openers · % 2 == 1))
      "an opening delimiter without its closing one"
  result "garbage" do
    let garbage ← splitEdits .garbage 5
    let garbageStates := states old garbage
    assertBEq (3 * reps.size) garbage.size
    assertBEq new garbageStates.back!
    -- Each replacement starts with an LSP edit that inserts a garbage piece.
    for e in garbage, k in 0...garbage.size do
      if k % 3 == 0 then
        assertTrue (!e.newText.isEmpty && garbagePieces.contains e.newText)
          s!"edit {k} inserts a garbage piece"
    assertTrue
      (garbageStates.any fun s => s != old && s != new && garbagePieces.any (s.contains ·))
      "a state with garbage"
  result "typo" do
    let typo ← splitEdits .typo 5
    let typoStates := states old typo
    assertBEq (3 * reps.size) typo.size
    assertBEq new typoStates.back!
    -- Each replacement starts with an LSP edit that inserts a piece, and the next one removes it.
    for e in typo, k in 0...typo.size do
      if k % 3 == 0 then
        assertTrue ((typoRole :: typoPieces).contains e.newText) s!"edit {k} inserts a piece"
    for j in 0...reps.size do
      assertTrue (typoStates[3 * j + 1]? != typoStates[3 * j]?) s!"the piece of edit {3 * j} is new"
      assertBEq typoStates[3 * j]? typoStates[3 * j + 2]?

/--
When the typo strategy makes a typo with a role without contents, it inserts the role at the end of
the line where the replacement starts: just before the line's line break, or at the end of the text.
-/
@[test]
def typoRoleEndsLine : Test := do
  let check (old new : String) : TestM Unit := do
    let reps := textDiff old new
    let mut roles := 0
    -- The splitting seeds of generated edits are spread over a large range, and so are these.
    for seed in (List.range 20).map (· * 50000021) do
      let some (_, edits) := toLspEdits? old (runWithSeed (splitReplacements .typo old reps) seed)
        | failHere s!"seed {seed}: the split replacements don't apply"
      let texts := states old edits
      -- Each replacement's LSP edits are an insertion, its removal and the replacement.
      for j in 0...(edits.size / 3) do
        let (some piece, some replacement, some text) :=
            (edits[3 * j]?, edits[3 * j + 2]?, texts[3 * j]?)
          | failHere s!"seed {seed}: the LSP edits of replacement {j}"
        if piece.newText == typoRole then
          roles := roles + 1
          let fileMap := FileMap.ofString text
          let after := (text.pos? (fileMap.lspPosToUtf8Pos piece.range.start)).map (·.get?)
          assertTrue (after == some (some '\n') || after == some none)
            s!"seed {seed}: the role is inserted before a line break"
          assertBEq replacement.range.start.line piece.range.start.line
    assertTrue (roles > 0) "some typo is the role without contents"
  result "a document" do
    let new := concretizeDocument minimalProfile
      ((edited blocksDoc [3] (.editText 0 0 0 "Moss grows on the north side of old trees. ")).get!)
    check (concretizeDocument minimalProfile blocksDoc) new
  result "two replacements on the first of two lines" do
    check "Leaves turn red\nin the fall.\n" "Leaves burn red,\nin the fall.\n"
  result "a replacement that lengthens the line of the next one" do
    check "Moss grows here.\nSlowly.\n" "Mosses grow here.\nSlowly.\n"

/--
No LSP edit splits a multi-byte character: the ends of LSP edits' ranges are character positions of
the texts that they apply to.
-/
@[test]
def editsAreCharacterAligned : Test := do
  let old := "Grüße aus Köln 🎉 und 東京 am Abend.\nZweite Zeile mit Ärger.\n"
  let new := "Grüße aus München 🎈 und 京都 am Morgen.\nZweite Zeile mit Ölfarbe.\n"
  let reps := textDiff old new
  for (name, strategy) in [("whole hunks", SplitStrategy.wholeHunks), ("typing", .typing),
      ("garbage", .garbage)] do
    result name do
      let some (_, edits) :=
          toLspEdits? old (runWithSeed (splitReplacements strategy old reps) 3)
        | failHere "the split replacements don't apply"
      let mut text := old
      for e in edits do
        let fileMap := FileMap.ofString text
        let start := fileMap.lspPosToUtf8Pos e.range.start
        let stop := fileMap.lspPosToUtf8Pos e.range.«end»
        assertTrue (start.isValid text && stop.isValid text)
          s!"an edit of {repr e.newText} is aligned"
        text := applyTextEdit text e
      assertBEq new text

/--
Swapping two consecutive replacements keeps the text that they give when they are applied as LSP
edits, and replacements that touch or overlap aren't swapped. The theorem
{name}`apply?_bind_apply?_of_swap_eq_some` proves that a swap keeps the text for all inputs.
-/
@[test]
def swapKeepsText : Test := do
  let text := "αβγ δεζ ηθι κλμ\n"
  let wordStart (t w : String) : String.Pos.Raw :=
    ((t.toSlice.find? w).map (·.offset)).getD 0
  let rep (t w new : String) : Replacement :=
    let start := wordStart t w
    { start, stop := start + w, text := new }
  let applyAll (t : String) (reps : Array Replacement) : TestM String := do
    let some (_, edits) := toLspEdits? t reps | failHere "the replacements don't apply"
    return edits.foldl applyTextEdit t
  let check (first : Replacement) (secondWord new : String) := do
    let second := rep (← applyAll text #[first]) secondWord new
    match swap first second with
    | some (second', first') =>
      assertBEq (← applyAll text #[first, second]) (← applyAll text #[second', first'])
    | none => failHere s!"the replacement of {secondWord} isn't swapped"
  result "second after the first" do
    check (rep text "δεζ" "ΔΕ") "ηθι" "ηθιηθι"
  result "second before the first" do
    check (rep text "κλμ" "") "αβγ" "😀"
  result "touching and overlapping" do
    let first := rep text "δεζ" "ΔΕ"
    let afterFirst ← applyAll text #[first]
    assertTrue (swap first (rep afterFirst "ΔΕ" "x")).isNone "an overlapping replacement"
    let firstEnd := wordStart afterFirst " ηθι"
    assertTrue (swap first { start := firstEnd, stop := firstEnd, text := "!" }).isNone
      "a replacement that starts where the first one ends"

/--
Applied as LSP edits, permuted sequences of replacements give the same text as the sequences in
their own order, and some permutation changes the order. The theorem {name}`applyAll?_permute`
proves that a permutation keeps the text for all inputs.
-/
@[test]
def permuteKeepsText : Test := do
  let reordered ← IO.mkRef 0
  for p in profiles do
    result p.name do
      -- `applyAll?_permute` covers every input. These two seeds reorder replacements in both genre
      -- profiles.
      for seed in 0...2 do
        let script := (generateScript p {} seed 5).script
        match script.replay with
        | .error e => failHere s!"seed {seed}: {e}"
        | .ok r =>
          for e in script.edits, i in 0...script.edits.size do
            let diff := textDiff r.texts[i]! r.texts[i + 1]!
            let reps := runWithSeed (splitReplacements e.split r.texts[i]! diff) e.splitSeed
            let permutedReps :=
              permute (runWithSeed (swapsToRandomOrder reps.size) (seed + i)) reps
            if permutedReps != reps then reordered.modify (· + 1)
            let some (_, permuted) := toLspEdits? r.texts[i]! permutedReps
              | failHere s!"seed {seed}: the permuted replacements of edit {i} don't apply"
            assertBEq r.texts[i + 1]! (permuted.foldl applyTextEdit r.texts[i]!)
  assertTrue ((← reordered.get) > 0) "some permutation changes the order of the replacements"

/--
The {lit}`Arbitrary` instances for surface documents and blocks give valid documents and blocks of
the minimal genre profile.
-/
@[test]
def arbitrarySurfaceDocsValid : Test := do
  result "documents" do
    property (∀ doc : Part, minimalProfile.valid doc) { numInst := 20, maxSize := 20 }
  result "blocks" do
    property (∀ b : Block, minimalProfile.validBlock false b) { numInst := 50 }

/-- Every document that a generated document shrinks to has a shorter concretized text. -/
@[test]
def documentsShrink : Test := do
  for p in profiles do
    result p.name do
      let doc :=
        (LoremGen.runWithSeed (genDocument p { sizes := { topLevelBlocks := 8, parts := 2 } }) 5).1
      let smaller := Plausible.Shrinkable.shrink doc
      assertTrue (!smaller.isEmpty) "the document shrinks"
      let size (d : Part) := (concretizeDocument p d).length
      for d in smaller do
        assertTrue (size d < size doc) "a shrunk document is smaller"

/-! # JSON -/

/-- Surface documents, edit scripts and edit sequences round-trip through JSON. -/
@[test]
def jsonRoundTrip : Test := do
  for p in profiles do
    result p.name do
      let script := (generateScript p { proofWeight := 5 } 4 6).script
      assertBEq (some script.base)
        ((fromJson? (toJson script.base) : Except String (Part NodeId)).toOption)
      let script' : Except String (EditScript NodeId) := fromJson? (toJson script)
      assertBEq (some (toJson script).compress) (script'.toOption.map (toJson · |>.compress))
      match script.sequences with
      | .error e => failHere e
      | .ok seqs =>
        let seqs' : Except String EditSequences := fromJson? (toJson seqs)
        assertBEq (some (toJson seqs).compress) (seqs'.toOption.map (toJson · |>.compress))

/-! # Elaboration -/

/--
The lines, counted from 0, of the errors that the output {name}`out` of Lean's elaboration reports
for {name}`file`, once for each error.
-/
def errorLines (file : System.FilePath) (out : String) : Array Nat :=
  (out.splitOn "\n").toArray.filterMap fun l => do
    let rest ← (l.dropPrefix? s!"{file}:").map (·.copy)
    let line :: _ :: msg := rest.splitOn ":" | none
    guard ((":".intercalate msg).startsWith " error")
    return (← line.toNat?) - 1

/--
The texts of the base document of the edit script {name}`s` and of the document after each edit,
each with the lines of the errors of {name}`expectedErrors`.
-/
def scriptTexts (s : EditScript NodeId) : Except String (Array (String × Array Nat)) := do
  let some p := profile? s.profile | throw s!"unknown genre profile '{s.profile}'"
  let docs := #[s.base] ++ (← s.editedDocs)
  return docs.map fun d => (concretizeDocument p d, expectedErrors p d)

/--
Elaborates Lean files eight at a time and fails if any of them has errors other than the expected
ones. Each file comes with the lines of its expected errors, as {name}`expectedErrors` gives them.
It first builds the genre profiles' imports in one process. With Lake's artifact cache, parallel
{lit}`lake lean` processes that each restore the same imports from the cache can fail with
permission denied.
-/
def elaborateAll (files : Array (System.FilePath × Array Nat)) : Test := do
  let imports := (profiles.flatMap (·.imports)).eraseDups
  let build ← IO.Process.output <| Verso.Elan.getSpawnArgsForLake (#["build"] ++ imports.toArray)
  unless build.exitCode == 0 do
    fail "building the documents' imports failed" (detail? := some (build.stdout ++ build.stderr))
  let mut failures := #[]
  for i in 0...((files.size + 7) / 8) do
    let chunk := files.extract (8 * i) (8 * i + 8)
    let tasks ← chunk.mapM fun (file, _) => IO.asTask do
      IO.Process.output <| Verso.Elan.getSpawnArgsForLake #["lean", file.toString]
    for (file, expected) in chunk, t in tasks do
      match t.get with
      | .ok out =>
        -- Lean's output names the file by its absolute path.
        let errors := errorLines (← IO.FS.realPath file) (out.stdout ++ out.stderr)
        unless errors == expected && (out.exitCode == 0) == expected.isEmpty do
          failures := failures.push
            s!"{file}: expected errors on lines {expected}, got {errors}\n{out.stdout}{out.stderr}"
      | .error e => failures := failures.push s!"{file}: {e}"
  unless failures.isEmpty do
    fail s!"{failures.size} of {files.size} documents failed to elaborate"
      (detail? := some (failures.foldl (init := "") fun out f => out ++ f ++ "\n"))

/--
Generated small and medium documents and the documents that their edit sequences end at elaborate
with exactly the errors of {name}`expectedErrors`. Another error means that the generator made text
that isn't valid for its genre, or that Verso fails on valid text.
-/
@[test]
def documentsElaborate : Test := do
  let dir := scratchDir "." "documents-elaborate"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  for p in profiles do
    result p.name do
      let mut files := #[]
      let scripts := (List.range 4).map (("small", Sizes.small, ·)) ++
        (List.range 2).map (("medium", Sizes.medium, ·))
      for (name, sizes, seed) in scripts do
        let script := (generateScript p { proofWeight := 1, sizes } seed 5).script
        match scriptTexts script with
        | .error e => failHere s!"{name} seed {seed}: {e}"
        | .ok texts =>
          for (text, errors) in texts, i in 0...texts.size do
            let file := dir / s!"{p.name}_{name}_{seed}_{i}.lean"
            IO.FS.writeFile file text
            files := files.push (file, errors)
      elaborateAll files

/--
Every edit script of the benchmark's corpus replays, and every document that it gives elaborates
with exactly the errors of {name}`expectedErrors`. A failure after a change to concretization means
that the corpus must be generated again.
-/
@[test]
def corpusElaborates : Test := do
  let dir := scratchDir "." "corpus-elaborates"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let scripts ← corpusScripts benchCorpus
  assertTrue (!scripts.isEmpty) "the corpus has edit scripts"
  for file in scripts do
    let name := file.fileStem.getD "script"
    result name do
      let script ← EditScript.load file
      match scriptTexts script with
      | .error e => failHere e
      | .ok texts =>
        let mut files := #[]
        for (text, errors) in texts, i in 0...texts.size do
          let out := dir / s!"{name}_{i}.lean"
          IO.FS.writeFile out text
          files := files.push (out, errors)
        elaborateAll files

/--
Replaying each script of the benchmark's corpus gives the LSP edit sequences recorded in
{lit}`bench/reuse/expected/<script>-sequences.txt`. When reuse results of the corpus change and
these sequences are unchanged, Verso or Lean reuses differently; when the sequences changed too, the
generator or the derivation of edit sequences changed, and the difference in reuse may mean nothing.
-/
@[test]
def corpusSequences : Test := do
  for file in ← corpusScripts benchCorpus do
    result (file.fileStem.getD "script") do
      let seqs ← EditSequences.load file
      goldenFile (sequencesFile file) (seqs.listing (file.fileName.getD ""))

/--
Each script of the benchmark's corpus that records a generator's provenance is the script that the
generator gives for its genre profile, parameters, seed and number of edits, with the same base and
the same edits. A failure after a change to the generator means that the corpus must be generated
again.
-/
@[test]
def corpusReproduced : Test := do
  for file in ← corpusScripts benchCorpus do
    let name := file.fileStem.getD "script"
    result name do
      let script ← EditScript.load file
      match script.provenance with
      | .byPath | .shrunk _ => pure ()
      | .generated params seed wanted =>
        let some p := profile? script.profile
          | failHere s!"unknown genre profile '{script.profile}'"
        let again := (generateScript p params seed wanted).script
        assertTrue (toJson again.base == toJson script.base) "the base documents are equal"
        assertBEq script.edits.size again.edits.size
        for e in script.edits, e' in again.edits, i in 0...script.edits.size do
          assertTrue (toJson e == toJson e') s!"edit {i + 1} is equal"
        assertTrue (toJson again == toJson script) "the scripts are equal"

/-! # The Language Server's Answers -/

/--
The documents of {lit}`languageServerAgreesWithSurfaceDoc`: a genre profile, a seed and a number of
top-level blocks.
-/
def lspCheckDocuments : List (String × Nat × Nat) :=
  [("minimal", 3, 12), ("minimal", 5, 30), ("minimal", 7, 20), ("manual", 3, 12), ("manual", 5, 30),
   ("manual", 7, 20)]

/-- The golden file of {lit}`languageServerAgreesWithSurfaceDoc`. -/
def lspChecksGolden : System.FilePath :=
  "src" / "tests" / "integration" / "language-server-answers" / "lsp-checks.txt"

/--
The language server check reports folding ranges that cross, and not ranges that are nested or
disjoint.
-/
@[test]
def foldCrossingsReported : Test := do
  result "crossing" do
    assertBEq 1 (foldCrossings #[(none, 2, 5), (none, 4, 8)]).size
  result "nested or disjoint" do
    assertBEq 0 (foldCrossings #[(none, 2, 8), (none, 4, 5), (none, 9, 10)]).size

/--
The language server check accepts a {lit}`null` semantic token response as no tokens, and any other
response only when it decodes as semantic tokens with five numbers for each token.
-/
@[test]
def semanticTokenResponsesDecoded : Test := do
  let withData (data : Json) := Json.mkObj [("data", data)]
  let rejects (j : Json) : TestM String := do
    match semanticTokenData j with
    | .ok data => failHere s!"the response was accepted with the data {data}"
    | .error e => return e
  result "two tokens" do
    match semanticTokenData (withData (toJson #[0, 1, 2, 0, 0, 1, 0, 3, 0, 0])) with
    | .ok data => assertBEq 10 data.size
    | .error e => failHere e
  result "no data" do discard <| rejects (Json.mkObj [])
  result "data that aren't numbers" do
    discard <| rejects (withData (toJson #["a", "b", "c", "d", "e"]))
  result "null" do
    match semanticTokenData .null with
    | .ok data => assertBEq 0 data.size
    | .error e => failHere e
  result "data length not a multiple of five" do
    assertBEq "the data has 7 numbers, which isn't a multiple of five"
      (← rejects (withData (toJson #[0, 1, 2, 0, 0, 1, 0])))

/-- A document with a link that is used before and after its definition. -/
def linkedDoc : Part :=
  part "Forest" [.para #[.text "Trees grow ", .link #[.text "slowly"] (.ref "trees"), .text "."],
    .linkDef "trees" "https://example.com/trees",
    .para #[.text "Roots ", .link #[.text "drink"] (.ref "trees"), .text "."]]

/-- A response to go to definition with a target range in each of the documents. -/
def definitionJson (targets : Array (Lsp.DocumentUri × Lsp.Range)) : Json :=
  toJson <| targets.map fun (targetUri, r) =>
    ({ originSelectionRange? := none, targetUri, targetRange := r, targetSelectionRange := r } :
      Lsp.LocationLink)

/-- A response to highlighting with the ranges {name}`ranges`. -/
def highlightJson (ranges : Array Lsp.Range) : Json :=
  .arr (ranges.map fun r => Json.mkObj [("range", toJson r)])

/--
The language server check accepts an answer of go to definition at a use only when it gives exactly
the label's definition in the same document, as the target range and as the selection range.
-/
@[test]
def definitionAnswersJudged : Test := do
  let #[{ definition, uses := #[before, _], .. }] := labelRanges minimalProfile linkedDoc
    | failHere "the document has one label with two uses"
  let uri := "file:///forest.lean"
  let judge (targets : Array (Lsp.DocumentUri × Lsp.Range)) :=
    definitionProblem? uri definition (definitionJson targets)
  result "the definition" do assertBEq none (judge #[(uri, definition)])
  result "nothing" do assertTrue (judge #[]).isSome "an empty answer is rejected"
  result "a use" do assertTrue (judge #[(uri, before)]).isSome "a wrong range is rejected"
  result "the definition and a use" do
    assertTrue (judge #[(uri, definition), (uri, before)]).isSome "an extra range is rejected"
  result "the definition's range in another document" do
    assertTrue (judge #[("file:///roots.lean", definition)]).isSome "another document is rejected"
  result "the definition with a use as its selection" do
    let link : Lsp.LocationLink := {
      originSelectionRange? := none, targetUri := uri, targetRange := definition
      targetSelectionRange := before }
    assertTrue (definitionProblem? uri definition (toJson #[link])).isSome
      "a wrong selection is rejected"

/--
The language server check accepts an answer of highlighting at a link only when it marks exactly
the definition and every use, in any order.
-/
@[test]
def highlightAnswersJudged : Test := do
  let #[{ definition, uses := #[before, after], .. }] := labelRanges minimalProfile linkedDoc
    | failHere "the document has one label with two uses"
  let judge (ranges : Array Lsp.Range) :=
    highlightProblem? #[definition, before, after] (highlightJson ranges)
  -- A range from the definition to the end of the second use, which no answer should mark.
  let other : Lsp.Range := ⟨definition.start, after.«end»⟩
  result "the definition and every use" do
    assertBEq none (judge #[after, definition, before])
  result "nothing" do assertTrue (judge #[]).isSome "an empty answer is rejected"
  result "another range instead of the definition" do
    assertTrue (judge #[other, before, after]).isSome "a wrong range is rejected"
  result "one use missing" do
    assertTrue (judge #[definition, before]).isSome "the missing use is noticed"
  result "an extra range" do
    assertTrue (judge #[definition, before, after, other]).isSome "an extra range is rejected"

/--
A document of the manual genre profile with Lean code in a list item: a theorem whose proof sleeps,
a definition, an example and a theorem without a tactic. The first theorem's statement is
{name}`statement`.
-/
def proofDoc (statement : String := "1 + 2 = 3") : Part :=
  part "Proofs" [ul [[code "lean" "" #[
    s!"theorem oak_1 : {statement} := by", "  sleep 5", "  decide", "",
    "def elm_2 : Nat := 4", "",
    "example : 1 < 4 := by decide", "",
    "theorem ash_3 : 2 + 2 = 4 := by"]]]]

/--
The expected proof states of generated Lean code are at the end of a theorem's first line, after an
example's {lit}`by`, and at the start and end of each tactic. Before the closing tactic, the proof
state's one goal is the statement, and after it the proof state has no goals. A theorem without a
tactic has no expected proof states.
-/
@[test]
def proofStatesExpected : Test := do
  let text := concretizeDocument manualProfile proofDoc
  let lines := (text.split '\n').toArray
  let before (pos : Lsp.Position) : String :=
    ((lines[pos.line]?.map (·.copy)).getD "" |>.take pos.character).copy
  let statement := #["⊢ 1 + 2 = 3"]
  let example_ := #["⊢ 1 < 4"]
  assertBEq #[
      ("  theorem oak_1 : 1 + 2 = 3 := by", statement), ("    ", statement),
      ("    sleep 5", statement), ("    ", statement), ("    decide", #[]),
      ("  example : 1 < 4 := by", example_), ("  example : 1 < 4 := by ", example_),
      ("  example : 1 < 4 := by decide", #[])]
    ((expectedProofStates manualProfile proofDoc).map fun e => (before e.position, e.goals))

/--
A document of the manual genre profile with a theorem of each kind that the generator makes, with
added {lit}`have`s of {lit}`True` between their tactics: an introduced variable, a {lit}`have` with
a proof, bullets after {lit}`constructor` at the top level and in a list item, and a sum of
numerals.
-/
def proofShapesDoc : Part :=
  let split (name : String) := #[s!"theorem {name} (x : Nat) : x + 2 = 2 + x ∧ 2 ≤ x + 2 := by",
    "  sleep 1", "  constructor"]
  part "Proofs" [code "lean" "" (#[
    "theorem a_1 : ∀ (x : Nat), x + 3 = 3 + x := by", "  intro x", "  have b_2 : True := trivial",
    "  have b_3 : True := True.intro", "  sleep 1", "  omega", "",
    "theorem c_1 (x : Nat) (h : 3 < x) : 3 < x + 4 := by", "  have h2 : 3 < x + 4 := by",
    "    have d_4 : True := trivial", "    omega", "  exact h2", ""] ++ split "e_1" ++
    #["  have f_5 : True := trivial", "  · omega", "  have g_6 : True := trivial", "  · omega", "",
    "theorem k_1 : 1 + 2 = 3 := by", "  decide"]),
    ul [[code "lean" "-show" (split "m_1" ++ #["  · omega", "  · omega"])]]]

/--
The expected proof states of every kind of generated theorem, with hypotheses, cases and nested
proofs, are those of the language server.
-/
@[test]
def proofShapesExpected : Test := do
  if ← skipped then return
  let text := concretizeDocument manualProfile proofShapesDoc
  let path := scratchDir "." "lsp-checks" / "proof-shapes.lean"
  let expected := expectedProofStates manualProfile proofShapesDoc
  assertTrue (expected.any (·.goals.any (·.startsWith "case left\nx : Nat\nf_5 : True\n⊢")))
    "a case with an added hypothesis is expected"
  assertTrue (expected.any (·.goals.any (·.contains "b_2 b_3 : True"))) "hypotheses share a line"
  let (report, _) ← withServer "." #[] fun server => do
    let doc ← server.openDoc path text
    doc.wait
    checkOpenDoc doc manualProfile proofShapesDoc text "proof states"
  assertBEq 0 ((report.splitOn "FAIL").length - 1)

/--
A document of the manual genre profile with broken proofs, as the generator's edits break them: a
failing closing tactic in a bullet, at the top level and in a {lit}`have`'s proof, a misspelled
hypothesis, and theorems that leave goals. A valid theorem follows them, and a block with
{lit}`+error` has a failing closing tactic.
-/
def brokenProofsDoc : Part :=
  part "Broken" [code "lean" "" #[
    "theorem a_1 (x : Nat) : x + 2 = 2 + x ∧ 2 ≤ x + 2 := by", "  sleep 1", "  constructor",
    "  · decide", "  · omega", "",
    "theorem b_1 : ∀ (x : Nat), x + 0 = 0 + x := by", "  intro x", "  have b_2 : True := trivial",
    "  rfl", "",
    "theorem c_1 (x : Nat) (h : 3 < x) : 3 < x + 4 := by", "  have h2 : 3 < x + 4 := by",
    "    decide", "  exact hh2", "",
    "theorem d_1 (x : Nat) : x + 2 = 2 + x ∧ 2 ≤ x + 2 := by", "  sleep 1", "  constructor",
    "  · omega", "",
    "theorem e_1 : 1 + 2 = 3 := by", "  sleep 1", "",
    "theorem f_1 : ∀ (x : Nat), x + 3 = 3 + x := by", "  intro x", "  omega"],
    code "lean" "-show +error" #[
      "theorem g_1 : ∀ (x : Nat), x + 3 = 3 + x := by", "  intro x", "  decide"]]

/--
The expected errors and proof states of broken proofs are those of the language server. Each broken
step has an expected error, except in the block with {lit}`+error`, which reports it as a warning. A
theorem's expected proof states end at its first broken step.
-/
@[test]
def brokenProofsExpected : Test := do
  if ← skipped then return
  let text := concretizeDocument manualProfile brokenProofsDoc
  let path := scratchDir "." "lsp-checks" / "broken-proofs.lean"
  let expected := expectedProofStates manualProfile brokenProofsDoc
  let lines := (text.split '\n').toArray.map (·.copy)
  let lineOf (s : String) := (lines.findIdx? (·.contains s)).getD lines.size
  assertBEq #[lineOf "· decide", lineOf "  rfl", lineOf "    decide",
      lineOf "exact hh2", lineOf "theorem d_1", lineOf "theorem e_1"]
    (expectedErrors manualProfile brokenProofsDoc)
  assertTrue (expected.any (·.position.line == lineOf "theorem f_1" + 2))
    "the valid theorem after the broken ones has proof states"
  assertTrue (expected.any (·.position.line == lineOf "  constructor"))
    "the tactics before a failing bullet have proof states"
  assertTrue (!expected.any (·.position.line == lineOf "· decide" + 1))
    "the bullet after a failing bullet has no proof states"
  let (errors, (report, _)) ← withServer "." #[] fun server => do
    let doc ← server.openDoc path text
    doc.wait
    let errors := (← doc.diagnostics).filter (·.severity == "error") |>.map (·.pos.line)
    return (errors.qsort (· < ·), ← checkOpenDoc doc manualProfile brokenProofsDoc text "broken")
  assertBEq (expectedErrors manualProfile brokenProofsDoc) errors
  assertBEq 0 ((report.splitOn "FAIL").length - 1)

/--
The language server check accepts a proof state, an answer of {lit}`$/lean/plainGoal`, only when it
has exactly the expected goals, in order.
-/
@[test]
def proofStateAnswersJudged : Test := do
  let judge (goals : Array String) :=
    proofStateProblem? #["⊢ 1 + 2 = 3"] (Json.mkObj [("goals", toJson goals), ("rendered", "")])
  result "the goal" do assertBEq none (judge #["⊢ 1 + 2 = 3"])
  result "no goals" do assertTrue (judge #[]).isSome "a missing goal is noticed"
  result "another target" do
    assertTrue (judge #["⊢ 2 + 1 = 3"]).isSome "a wrong target is rejected"
  result "a hypothesis" do
    assertTrue (judge #["h : 1 = 1\n⊢ 1 + 2 = 3"]).isSome "an extra hypothesis is rejected"
  result "an extra goal" do
    assertTrue (judge #["⊢ 1 + 2 = 3", "⊢ 1 + 2 = 3"]).isSome "an extra goal is rejected"
  result "no proof state" do
    assertTrue (proofStateProblem? #["⊢ 1 + 2 = 3"] .null).isSome "a null answer is rejected"

/--
The language server check fails at the proof states of a proof when the server's proof states there
are wrong. The open text is {name}`proofDoc` with the statement {lit}`1 + 2 = 3`, and the surface
document has {lit}`2 + 1 = 3`, so the check fails at the four positions before the first theorem's
goal is closed.
-/
@[test]
def languageServerCheckFailsAtProofStates : Test := do
  if ← skipped then return
  let text := concretizeDocument manualProfile proofDoc
  let path := scratchDir "." "lsp-checks" / "proof-states.lean"
  let (report, _) ← withServer "." #[] fun server => do
    let doc ← server.openDoc path text
    doc.wait
    checkOpenDoc doc manualProfile (proofDoc "2 + 1 = 3") text "proof states"
  let expected := expectedProofStates manualProfile (proofDoc "2 + 1 = 3")
  let some first := expected[0]? | failHere "the first theorem has expected proof states"
  assertContains s!"FAIL proof state at {showPos first.position}: expected #[\"⊢ 2 + 1 = 3\"], \
    got #[\"⊢ 1 + 2 = 3\"]" report
  assertBEq 4 ((report.splitOn "FAIL proof state").length - 1)

/--
When a generated document is opened, the language server's document symbols, folding ranges, go to
definition, highlights, hovers, semantic tokens and proof states agree with its surface document,
and the answers that the checks allow match {name}`lspChecksGolden`. In prior versions of Verso,
highlighting at a use of a link or footnote gave only that use.
-/
@[test]
def languageServerAgreesWithSurfaceDoc : Test := do
  if ← skipped then return
  let report ← IO.mkRef ""
  for (profileName, seed, blocks) in lspCheckDocuments do
    let name := s!"{profileName}-{seed}-{blocks}"
    result name do
      let some p := profile? profileName | failHere s!"unknown genre profile {profileName}"
      let params : Params := { sizes := { topLevelBlocks := blocks, parts := blocks / 5 } }
      let script := (generateScript p params seed 0).script
      let doc := scratchDir "." "lsp-checks" / s!"{name}.lean"
      let (text, ok) ← checkAnswers "." doc p script.base name
      report.modify (· ++ text)
      unless ok do
        fail "a check of the language server's answers failed" (detail? := some text)
  goldenFile lspChecksGolden (← report.get)

/--
{name}`linkedDoc` with its second use relabeled to a link that is defined after the other blocks, so
that both texts have the same ranges for {lit}`trees`.
-/
def relabeledDoc : Part :=
  part "Forest" [.para #[.text "Trees grow ", .link #[.text "slowly"] (.ref "trees"), .text "."],
    .linkDef "trees" "https://example.com/trees",
    .para #[.text "Roots ", .link #[.text "drink"] (.ref "roots"), .text "."],
    .linkDef "roots" "https://example.com/roots"]

/--
The language server check fails at the uses of a link when the server's answers there are wrong. The
open text is {name}`relabeledDoc` and the surface document is {name}`linkedDoc`, so go to definition
at the second use finds another definition, and highlighting at the first use misses the second.
-/
@[test]
def languageServerCheckFailsAtUses : Test := do
  if ← skipped then return
  let #[{ definition, uses := #[before, after], .. }] := labelRanges minimalProfile linkedDoc
    | failHere "the document has one label with two uses"
  let some trees := (labelRanges minimalProfile relabeledDoc).find? (·.label == "trees")
    | failHere "the relabeled document defines trees"
  assertBEq (definition, #[before]) (trees.definition, trees.uses)
  let text := concretizeDocument minimalProfile relabeledDoc
  let path := scratchDir "." "lsp-checks" / "relabeled.lean"
  let (report, _) ← withServer "." #[] fun server => do
    let doc ← server.openDoc path text
    doc.wait
    checkOpenDoc doc minimalProfile linkedDoc text "relabeled"
  assertContains s!"FAIL go to definition at the use of trees at {showRange after}:" report
  assertContains s!"FAIL highlight at the use of trees at {showRange before}:" report

/--
info: 'VersoGen.Edit.replayDoc_eq_of_editPassWith' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#test_msgs in
#print axioms replayDoc_eq_of_editPassWith

/--
info: 'VersoGen.TextEdit.apply?_bind_apply?_of_swap_eq_some' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#test_msgs in
#print axioms apply?_bind_apply?_of_swap_eq_some

/--
info: 'VersoGen.TextEdit.applyAll?_permute' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#test_msgs in
#print axioms applyAll?_permute

/--
Tests that the children of a directive with a generator of its own are description lists when the
directive allows only description lists, and the generator's parameters allow nested description
lists.
-/
@[test]
def generatedChildrenOfDescriptionListDirective : Test := do
  let descriptionListsOnly : DirectiveSpec := {
    name := "descriptions", contains := [.dl]
    children? := some fun count child => (Array.range count).mapM fun _ => child }
  let p := { minimalProfile with directives := [descriptionListsOnly] }
  for seed in [0:20] do
    let params : Params := { nestedMix := [(.para, 10), (.dl, 1)] }
    match LoremGen.runWithSeed (genBlock p params 0 0 [.directive]) seed |>.block with
    | .directive _ _ children =>
      assertTrue (children.all (· matches .dl ..))
        s!"seed {seed}: a child that isn't a description list"
    | _ => failHere s!"seed {seed}: the block isn't a directive"
