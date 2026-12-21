/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Genre.Basic
import Lean.DocString.View

set_option doc.verso true

namespace VersoGen.Genre

open VersoGen.Doc.SurfaceDoc VersoGen.Random VersoGen.Text Plausible

/-- Whether the arguments are one positional string, as {lit}`aside` and {lit}`topic` require. -/
def oneString (args : Array Verso.Doc.Concrete.ArgOutline) : Bool :=
  args matches #[.anon .str]

/-- A line of lorem ipsum text. -/
private def textLine : LoremGen String := do words (← Gen.choose Nat 3 8 (by decide)).val

/--
Contents of one to four lines, each given by {name}`line`. Any line may be inserted, removed or
changed.
-/
def linesContent (line : LoremGen String) : CodeBlockContent where
  generate _ := do
    let mut out := #[]
    for _ in 0...(← Gen.choose Nat 1 4 (by decide)).val do
      out := out.push (← line)
    return out
  edits _ lines := [
    do
      let start := (← Gen.choose Nat 0 lines.size (Nat.zero_le _)).val
      return some {
        label := "insert line",
        start,
        count := 0,
        lines := #[Unidentified.Line.mk (← line)]
      },
    do
      if h : 1 < lines.size then
        let start := (← Gen.chooseNatLt 0 lines.size (by grind)).val
        return some { label := "remove line", start, count := 1, lines := #[] }
      else return none,
    do
      if h : 0 < lines.size then
        let start := (← Gen.chooseNatLt 0 lines.size h).val
        return some {
          label := "change line",
          start,
          count := 1,
          lines := #[Unidentified.Line.mk (← line)]
        }
      else return none
  ]

/-- A word that the code block {lit}`defines` defines and the role {lit}`mention` refers to. -/
private def definedWord : LoremGen String := Gen.elements ["oak", "elm", "ash", "yew"] (by decide)

/-- A paragraph of a sentence and the role {lit}`mention` for {name}`word`. -/
private def mentionParagraph (word : String) : LoremGen Unidentified.Block := do
  return .para #[.text (← sentence), .role "mention" "" #[.code word]]

/-- A code block {lit}`defines` that defines {name}`word` and, sometimes, another word. -/
private def definesBlock (word : String) : LoremGen Unidentified.Block := do
  let more ← if ← chance 30 then pure #[Unidentified.Line.mk (← definedWord)] else pure #[]
  return .code "defines" "" (#[Unidentified.Line.mk word] ++ more)

/--
The {name}`count` children of the directive {lit}`exhibit`, given a generator of one child.

From two children on, usually a paragraph refers to a word that a later code block {lit}`defines`
defines. The other children come before, between or after these two. The other arrangements are a
reference after the definition, and children given only by {name}`child`. Fewer than two children
are given only by {name}`child`.
-/
private def exhibitChildren (count : Nat) (child : LoremGen Unidentified.Block) :
    LoremGen (Array Unidentified.Block) := do
  let children (n : Nat) : LoremGen (Array Unidentified.Block) := do
    let mut out := #[]
    for _ in 0...n do
      out := out.push (← child)
    return out
  match count with
  | others + 2 =>
    match (← Gen.choose Nat 0 9 (by decide)).val with
    | 2 => children count
    | k =>
      let word ← definedWord
      let (first, second) :=
        if k < 2 then (definesBlock word, mentionParagraph word)
        else (mentionParagraph word, definesBlock word)
      let before := (← Gen.choose Nat 0 others (Nat.zero_le _)).val
      let between := (← Gen.choose Nat 0 (others - before) (Nat.zero_le _)).val
      return (← children before) ++ #[← first] ++ (← children between) ++ #[← second] ++
        (← children (others - before - between))
  | _ => children count

/-- The priority of a child of {lit}`exhibit`: 1 for a code block {lit}`defines`, else 0. -/
private def definesFirst (child : Lean.Syntax) : Option Nat :=
  let defines := (Lean.Doc.CodeBlockView.of ⟨child⟩).any (·.name?.any (·.getId == `defines))
  some (if defines then 1 else 0)

/-- A paragraph of a sentence and the role {lit}`crop` with a word. -/
private def cropParagraph : LoremGen Unidentified.Block := do
  let word := bareWord (← Lorem.word) |>.toLower
  return .para #[.text (← sentence), .role "crop" "" #[.code word]]

/-- A code block {lit}`sowing` of one to four lines. -/
private def sowingBlock : LoremGen Unidentified.Block := do
  return .code "sowing" "" ((← (linesContent textLine).generate {}).map Unidentified.Line.mk)

/--
The {name}`count` children of the directive {lit}`harvest`, given a generator of one child.

From two children on, a code block {lit}`sowing` and a paragraph with the role {lit}`crop` are among
them, in either order, and the other children come before, between or after them. Fewer than two
children are given only by {name}`child`.
-/
private def harvestChildren (count : Nat) (child : LoremGen Unidentified.Block) :
    LoremGen (Array Unidentified.Block) := do
  let children (n : Nat) : LoremGen (Array Unidentified.Block) := do
    let mut out := #[]
    for _ in 0...n do
      out := out.push (← child)
    return out
  match count with
  | others + 2 =>
    let (first, second) ← if ← chance 50 then pure (sowingBlock, cropParagraph)
      else pure (cropParagraph, sowingBlock)
    let before := (← Gen.choose Nat 0 others (Nat.zero_le _)).val
    let between := (← Gen.choose Nat 0 (others - before) (Nat.zero_le _)).val
    return (← children before) ++ #[← first] ++ (← children between) ++ #[← second] ++
      (← children (others - before - between))
  | _ => children count

/--
The priority of a piece of a {lit}`harvest`: 2 for a code block {lit}`sowing` and 0 for a role
{lit}`crop`.
-/
private def harvestPiece (node : Lean.Syntax) : Option Nat :=
  if (Lean.Doc.CodeBlockView.of ⟨node⟩).any (·.name?.any (·.getId == `sowing)) then some 2
  else if (Lean.Doc.RoleView.of ⟨node⟩).any (·.name.getId == `crop) then some 0
  else none

/--
The directive {lit}`harvest` of the test genre, which extracts its code blocks {lit}`sowing` and
roles {lit}`crop`. Its steps have the priorities 1 and 0. It occurs only as a top-level block.
-/
public def harvestDirective (weight : Nat) : DirectiveSpec :=
  { name := "harvest", contains := BlockKind.exceptDefinitions, mayNest := false, weight,
    children? := harvestChildren, extraction? := some { select := harvestPiece, steps := #[1, 0] } }

/-- The code block {lit}`sowing` of the test genre, which {lit}`harvest` extracts. -/
public def sowingCodeBlock : CodeBlockSpec := { name := "sowing", content := linesContent textLine }

/-- The role {lit}`crop` of the test genre, which {lit}`harvest` extracts. -/
public def cropRole : RoleSpec :=
  { name := "crop", inlineContent := false, code := do return bareWord (← Lorem.word) |>.toLower }

/-- The minimal genre profile: Verso core with the small genre {lit}`TestGenre`. -/
public def minimalProfile : GenreProfile where
  name := "minimal"
  imports := ["VersoGen.Genre.Test"]
  opens := ["VersoGen.Genre", "VersoGen.Genre.Harvest"]
  genre := "TestGenre"
  directives := [
    { name := "note",
      contains := BlockKind.exceptDefinitions },
    { name := "aside", args := quoted Lorem.title, acceptsArgs := oneString,
      contains := [.para, .ul, .ol, .code], mayNest := false },
    { name := "topic", args := quoted Lorem.title, acceptsArgs := oneString,
      contains := BlockKind.exceptDefinitions },
    { name := "exhibit", contains := BlockKind.exceptDefinitions, weight := 6,
      children? := exhibitChildren, priority := definesFirst },
    harvestDirective (weight := 3)
  ]
  codeBlocks := [
    { name := "plain", content := linesContent textLine },
    { name := "defines", content := linesContent definedWord },
    sowingCodeBlock
  ]
  commands := [{ name := "separator" }]
  roles := [
    { name := "highlight" },
    { name := "inTopic" },
    { name := "term", inlineContent := false, code := do return bareWord (← Lorem.word) |>.toLower },
    { name := "mention", inlineContent := false, code := definedWord },
    cropRole
  ]
  metadata := [
    { name := "tag", value := quoted Lorem.label },
    { name := "draft", value := Gen.elements ["true", "false"] (by decide) },
    { name := "shortTitle", value := quoted Lorem.title }
  ]
