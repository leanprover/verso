/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoManual
import VersoTests.LargeBlocks.Document

set_option doc.verso true

/-!
These tests check that blocks and documents with many elements compile, and that chunking them
doesn't change the document. Chunks are auxiliary definitions that contain the elements of a block's
or a document's large arrays.

Lean's compiler turns a definition into one chain of {lit}`let`s and recurses once for each of them.
Without chunks, a block with several hundred elements exceeds the compiler's recursion limit. So
does a document with thousands of top-level blocks, sub-parts, links or footnotes. A failure here
means that such a block or document is rejected with a recursion depth error.

Each test elaborates a generated document from a string with Lean's command loop. The exception is
the document in the module {lit}`VersoTests.LargeBlocks.Document`, which is imported. Some tests
check chunking on small documents, whose arrays are below the size at which Verso chunks them.
These tests apply {name (full := Verso.Doc.Elab.Chunks.chunkLargeArrays)}`chunkLargeArrays` with a
low threshold to the definitions that elaboration produced.
-/

namespace Verso.Tests.LargeBlocks

open Lean Elab Command Language
open Verso.Doc
open Verso.Doc.Elab.Chunks (chunkLargeArrays isContentType)

/--
Elaborates {name}`input` as the rest of a module in the current environment. Returns the resulting
environment and the first line of each message, with its position.
-/
def elabInput (input : String) : CommandElabM (Environment × Array String) := do
  let st ← IO.processCommandsIncrementally (Parser.mkInputContext input "Input.lean") {}
    (Command.mkState (← getEnv) {} (← getOptions)) none
  let msgs ← (toSnapshotTree st.initialSnap).getAll.flatMap (·.diagnostics.msgLog.toArray)
    |>.mapM fun m => do
      let text ← m.data.toString
      return s!"{m.pos.line}:{m.pos.column} {(text.takeWhile (· != '\n')).copy}"
  return (st.commandState.env, msgs)

/--
The rest of a module: the commands {name}`options`, followed by a document in the genre
{name}`genre` whose text is {name}`body`.
-/
def docInput (genre : String) (body : String) (options : String := "") : String :=
  s!"{options}#doc ({genre}) \"Trees in the Forest\" =>\n\n{body}"

/-- The concatenation of the results of {name}`line` for the numbers below {name}`n`. -/
def repeatLines (n : Nat) (line : Nat → String) : String := Id.run do
  let mut out := ""
  for i in [0:n] do
    out := out ++ line i
  return out

/-- Elaborates {name}`input` and logs its messages, or that it has none. -/
def checkCompiles (input : String) : CommandElabM Unit := do
  let (_, msgs) ← elabInput input
  if msgs.isEmpty then logInfo "no messages"
  else logInfo ("\n".intercalate msgs.toList)

/-- The number of constants of {name}`env` whose names have {name}`docConst` as prefix. -/
def documentConstants (env : Environment) (docConst : Name) : Nat :=
  env.constants.map₂.foldl (init := 0) fun n c _ => if docConst.isPrefixOf c then n + 1 else n

unsafe def evalDocUnsafe (env : Environment) (opts : Options) (n : Name) :
    IO (VersoDoc Genre.none) :=
  IO.ofExcept <| env.evalConst (VersoDoc Genre.none) opts n

/-- Evaluates the document that the constant {name}`n` of {name}`env` defines. -/
@[implemented_by evalDocUnsafe]
opaque evalDoc (env : Environment) (opts : Options) (n : Name) : IO (VersoDoc Genre.none)

/--
Elaborates {name}`input`, a document in the genre {name}`Genre.none`. Returns the messages, the
number of constants under the name of the definition of the document, and the document's root part
as text. It is an error for the document to be undefined or to fail to evaluate.
-/
def elabDocument (input : String) : CommandElabM (Array String × Nat × String) := do
  let (env, msgs) ← elabInput input
  let docConst := docName (← getMainModule)
  unless env.contains docConst do throwError "The document is not defined. Messages: {msgs}"
  let doc ← evalDoc env (← getOptions) docConst
  return (msgs, documentConstants env docConst, toString (repr doc.toPart))

/-- The number of times that {name}`pattern` occurs in {name}`text`. -/
def occurrences (text pattern : String) : Nat :=
  (text.splitOn pattern).length - 1

/-! # Containers That Exceed the Compiler's Limit Without Chunks -/

/-- A sentence about the tree with number {name}`i`. -/
def tree (i : Nat) : String := s!"Tree number {i} grows in the forest."

/-- The text of a document in the Manual genre with the blocks {name}`body`. -/
def manual (body : String) : String := docInput "Verso.Genre.Manual" body

/- A list of 950 items compiles without a message. -/
/-- info: no messages -/
#test_msgs in
run_cmd checkCompiles <| manual <| repeatLines 950 fun i => s!"* {tree i}\n\n"

/- A description list of 650 items compiles without a message. -/
/-- info: no messages -/
#test_msgs in
run_cmd checkCompiles <| manual <| repeatLines 650 fun i => s!": Tree {i}\n\n  {tree i}\n\n"

/- A block quote of 1550 paragraphs compiles without a message. -/
/-- info: no messages -/
#test_msgs in
run_cmd checkCompiles <| manual <| "> Trees grow.\n\n" ++ repeatLines 1550 fun i => s!"  {tree i}\n\n"

/- A paragraph of 650 emphasized words and 650 links compiles without a message. -/
/-- info: no messages -/
#test_msgs in
run_cmd checkCompiles <| manual <|
  repeatLines 650 (fun i => s!"_tree{i}_ [tree{i}](https://example.com/{i}) ") ++ "\n\n"

/- A list of 31 items, each with a list of 31 items, compiles without a message. -/
/-- info: no messages -/
#test_msgs in
run_cmd checkCompiles <| manual <| repeatLines 31 fun i =>
  s!"* {tree i}\n\n" ++ repeatLines 31 fun j => s!"  * {tree (100 * i + j)}\n\n"

/-! # Values and Definitions -/

/--
A document with every container, links, footnotes and a sub-part, in the genre {name}`Genre.none`.
-/
def sample : String :=
  "Trees grow in the _forest_, and *mycelium* spreads below them.[^roots]

[^roots]: The roots of the trees meet the _mycelium_.

* Oaks grow slowly.

  * Their leaves change color in the fall.

1. Birches grow [quickly][birch].

2. Pines keep their needles.

: Beech

  Beeches keep their leaves in winter.

> Leaves change color in the fall.

  * The forest floor is covered with them.

[birch]: https://example.com/birch

# The Mycelium

The mycelium spreads `under` the forest floor, see [the oak](https://example.com/oak).
"

/--
Runs {name}`act` with {name}`env` as the environment, and restores the environment afterwards, so
that later documents can use the same constant names.
-/
def withEnvironment (env : Environment) (act : CommandElabM α) : CommandElabM α := do
  let saved ← getEnv
  setEnv env
  try act finally setEnv saved

/-- The definitions of {name}`env` under {name}`docConst`, other than {name}`docConst` itself. -/
def documentDefinitions (env : Environment) (docConst : Name) : Array DefinitionVal :=
  env.constants.map₂.foldl (init := #[]) fun acc c info =>
    match info with
    | .defnInfo d => if docConst.isPrefixOf c && c != docConst then acc.push d else acc
    | _ => acc

/--
Compiles a copy of each definition under {name}`docConst`, in which every array of
document content with at least two elements is chunked. Returns the name of a copy of the
document that refers to these copies.

The copy of the document isn't chunked. The environment must contain the document.
-/
def rechunkDocument (docConst : Name) : CommandElabM Name := liftTermElabM do
  let compile (name : Name) (d : DefinitionVal) (value : Expr) : MetaM Unit := do
    let hints := .regular (getMaxHeight (← getEnv) value + 1)
    withOptions (·.setBool `compiler.extract_closed false) <| addAndCompile <| .defnDecl
      { d with name, value, hints }
  let mut copies : Std.HashMap Name Name := {}
  for d in documentDefinitions (← getEnv) docConst do
    let copy := d.name.str "rechunked"
    compile copy d (← chunkLargeArrays isContentType 1 copy d.value)
    copies := copies.insert d.name copy
  let .defnInfo doc ← getConstInfo docConst | throwError "{docConst} isn't a definition"
  let docCopy := docConst.str "rechunked"
  compile docCopy doc <| doc.value.replace fun
    | .const c us => copies[c]?.map (.const · us)
    | _ => none
  return docCopy

/-
A document whose arrays of document content are chunked evaluates to the same part as the
document without chunks.
-/
/-- info: equal value, chunks: true, messages: [] -/
#test_msgs in
run_cmd do
  let (env, msgs) ← elabInput (docInput ".none" sample)
  let docConst := docName (← getMainModule)
  withEnvironment env do
    let before := documentConstants (← getEnv) docConst
    let copy ← rechunkDocument docConst
    let copies := documentDefinitions env docConst |>.size |>.succ
    let chunks := documentConstants (← getEnv) docConst - before - copies
    let plain := toString (repr (← evalDoc (← getEnv) (← getOptions) docConst).toPart)
    let part := toString (repr (← evalDoc (← getEnv) (← getOptions) copy).toPart)
    let same := if part == plain then "equal value" else s!"different value:\n{part}\n{plain}"
    logInfo m!"{same}, chunks: {decide (chunks > 0)}, messages: {msgs}"

/--
Elaborates {name}`input`, and logs its messages and whether the value of the document's
definition refers to every definition under its name.

This value refers to the definitions of blocks and not to their chunks, so the result is
{lean}`true` only if the blocks don't have chunks.
-/
def checkNoAuxiliaryDefinitions (input : String) : CommandElabM Unit := do
  let (env, msgs) ← elabInput input
  let docConst := docName (← getMainModule)
  let some doc := env.find? docConst | throwError "The document is not defined: {msgs}"
  let used := doc.getUsedConstantsAsSet
  let allUsed := documentDefinitions env docConst |>.all (used.contains ·.name)
  logInfo m!"every definition is used by the document: {allUsed}, messages: {msgs}"

/- A document of ordinary blocks doesn't have chunks. -/
/-- info: every definition is used by the document: true, messages: [] -/
#test_msgs in
run_cmd checkNoAuxiliaryDefinitions (docInput ".none" sample)

/-
A list of 700 items that use a link label and a footnote compiles, and every item refers to the
link's URL and the footnote's contents.
-/
/-- info: messages: [], links: 700, footnotes: 700 -/
#test_msgs in
run_cmd do
  let body := repeatLines 700 (fun i => s!"* {tree i} See [the forest][forest].[^leaves]\n\n") ++
    "[forest]: https://example.com/forest\n\n[^leaves]: Leaves change color in the fall.\n"
  let (msgs, _, part) ← elabDocument (docInput ".none" body)
  logInfo m!"messages: {msgs}, links: {occurrences part "https://example.com/forest"}, \
    footnotes: {occurrences part "Leaves change color in the fall."}"

/-- The numbers between pairs of {lit}`@` in {name}`text`, in order. -/
def markedNumbers (text : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut inside := false
  for piece in text.splitOn "@" do
    if inside then
      if let some n := piece.toNat? then out := out.push n
    inside := !inside
  return out

/- The items of a chunked list of 1000 items are in the document in their order in the source. -/
/-- info: messages: [], items in order: true -/
#test_msgs in
run_cmd do
  let (msgs, _, part) ← elabDocument <| docInput ".none" <|
    repeatLines 1000 fun i => s!"* Tree @{i}@ grows in the forest.\n\n"
  logInfo m!"messages: {msgs}, items in order: {markedNumbers part == Array.range 1000}"

/-! # Arrays in Values That Extensions Store -/

/-- A genre whose blocks store an array of numbers. -/
def StoredNumbers : Genre where
  PartMetadata := Empty
  Block := Array Nat
  Inline := Empty
  TraverseContext := Unit
  TraverseState := Unit

/-- A directive that stores the numbers below 300 in its block and contains its blocks. -/
@[directive]
def numbers : Verso.Doc.Elab.DirectiveExpanderOf Unit
  | (), contents => do
    let genre := (← readThe Verso.Doc.Elab.DocElabContext).genreSyntax
    let numbers : Array Term := (Array.range 300).map fun i => quote i
    let blocks ← contents.mapM Verso.Doc.Elab.elabBlock
    ``(Verso.Doc.Block.other (genre := $(⟨genre⟩)) (#[$numbers,*] : Array Nat) #[$blocks,*])

/-- The number of {name}`List.cons` applications with the element type {name}`Nat` in an expression. -/
def natConses : Expr → Nat
  | .app f a =>
    let here := match f with
      | .app (.app (.const ``List.cons _) (.const ``Nat _)) _ => 1
      | _ => 0
    here + natConses f + natConses a
  | .lam _ t b _ | .forallE _ t b _ => natConses t + natConses b
  | .letE _ t v b _ => natConses t + natConses v + natConses b
  | .mdata _ e | .proj _ _ e => natConses e
  | _ => 0

/-
A directive's stored array of numbers stays in the block's definition, while the array of the
blocks that it contains is chunked.
-/
/-- info: messages: [], numbers in the block's definition: 300, chunks: true -/
#test_msgs in
run_cmd do
  let body := ":::numbers\n" ++ repeatLines 30 (fun i => s!"{tree i}\n\n") ++ ":::\n"
  let input := docInput "Verso.Tests.LargeBlocks.StoredNumbers" body "open Verso.Tests.LargeBlocks\n"
  let (env, msgs) ← elabInput input
  let docConst := docName (← getMainModule)
  let some block := documentDefinitions env docConst |>.find? (natConses ·.value == 300)
    | throwError "No definition contains the numbers: {msgs}"
  withEnvironment env do
    let before := documentConstants (← getEnv) docConst
    let value ← liftTermElabM <|
      chunkLargeArrays isContentType 50 (block.name.str "rechunked") block.value
    let chunks := documentConstants (← getEnv) docConst - before
    logInfo m!"messages: {msgs}, numbers in the block's definition: {natConses value}, \
      chunks: {decide (chunks > 0)}"

/-
A function whose body is a large array is chunked when the array reaches the threshold for the body,
which is below the threshold for the other arrays.
-/
/-- info: chunked with a lower threshold for the body: true -/
#test_msgs in
run_cmd do
  let texts ← (Array.range 30).mapM fun i => `(Verso.Doc.Inline.text $(quote (tree i)))
  let value ← liftTermElabM do
    let e ← Term.elabTerm
      (← `(fun (_ : Nat) => (#[$texts,*] : Array (Verso.Doc.Inline Verso.Doc.Genre.none)))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let chunked ← liftTermElabM <|
    chunkLargeArrays isContentType 100000 `Verso.Tests.LargeBlocks.lowBodyThreshold value
      (bodyThreshold := 50)
  logInfo m!"chunked with a lower threshold for the body: {chunked != value}"

/-! # Binders and Sharing -/

/--
A directive that expands to a block of 2000 paragraphs, numbered between {lit}`@` signs.

The paragraphs are under a {lit}`let`, and under a function whose parameters are a genre and an
inline of that genre, so that the element type depends on a parameter.
-/
@[directive]
def binders : Verso.Doc.Elab.DirectiveExpanderOf Unit
  | (), _ => do
    let paras ← (Array.range 2000).mapM fun i =>
      `(Verso.Doc.Block.para (genre := g) #[y, Verso.Doc.Inline.text $(quote s!"@{i}@")])
    `(let x : Verso.Doc.Inline Verso.Doc.Genre.none := Verso.Doc.Inline.text "S"
      (fun (g : Verso.Doc.Genre) (y : Verso.Doc.Inline g) =>
        (Verso.Doc.Block.concat (genre := g) #[$paras,*] : Verso.Doc.Block g))
        Verso.Doc.Genre.none x)

/-
A block whose paragraphs are chunked under a `let` and a function, with an element type that
depends on the function's parameter, compiles and contains its paragraphs in order.
-/
/-- info: messages: [], paragraphs in order: true, uses of the let: 2000 -/
#test_msgs in
run_cmd do
  let (msgs, _, part) ← elabDocument <|
    docInput ".none" ":::binders\n:::\n" "open Verso.Tests.LargeBlocks\n"
  logInfo m!"messages: {msgs}, paragraphs in order: {markedNumbers part == Array.range 2000}, \
    uses of the let: {occurrences part "\"S\""}"

/--
A directive whose block is 20 copies of one paragraph of 300 distinct words.

The paragraph elaborates to a closed term, so its copies are the same subterm.
-/
@[directive]
def repeated : Verso.Doc.Elab.DirectiveExpanderOf Unit
  | (), _ => do
    let words ← (Array.range 300).mapM fun i => `(Verso.Doc.Inline.text $(quote s!"leaf {i} "))
    let para ← `(Verso.Doc.Block.para #[$words,*])
    `(Verso.Doc.Block.concat #[$((Array.replicate 20 para)),*])

/-
A repeated closed subterm counts once in a block's compiled size, so a block that is small apart
from the repetitions isn't chunked.
-/
/-- info: every definition is used by the document: true, messages: [] -/
#test_msgs in
run_cmd checkNoAuxiliaryDefinitions <|
  docInput ".none" ":::repeated\n:::\n" "open Verso.Tests.LargeBlocks\n"

/-! # Documents That Exceed the Compiler's Limit Without Chunks -/

/-- The constants in {name}`e`, in the order of their occurrences. -/
partial def constantsInOrder (e : Expr) : Array Name := go e #[]
where
  go : Expr → Array Name → Array Name
    | .const c _, acc => acc.push c
    | .app f a, acc => go a (go f acc)
    | .lam _ t b _, acc | .forallE _ t b _, acc => go b (go t acc)
    | .letE _ t v b _, acc => go b (go v (go t acc))
    | .mdata _ e, acc | .proj _ _ e, acc => go e acc
    | _, acc => acc

/--
The chunks of the document's definition {name}`docConst` in {name}`env`, in the order in which the
definition's value refers to them.

A chunk's name consists of {name}`docConst` and a component that starts with {lit}`chunk`. A private
chunk's name is compared with {name}`docConst` after its private prefix is removed.
-/
def documentChunks (env : Environment) (docConst : Name) : Array ConstantInfo := Id.run do
  let some value := env.find? docConst |>.bind (·.value?) | return #[]
  let mut out := #[]
  for c in constantsInOrder value do
    let isChunk := match privateToUserName c with
      | .str parent s => parent == docConst && s.startsWith "chunk"
      | _ => false
    if isChunk then
      if let some info := env.find? c then
        unless out.any (·.name == c) do out := out.push info
  return out

/-- The number of elements in a list expression that is made of {name}`List.cons` applications. -/
def listLength : Expr → Nat
  | .app (.app (.app (.const ``List.cons _) _) _) t => listLength t + 1
  | _ => 0

/-- The number of elements in the array that the chunk {name}`chunk` gives. -/
def chunkLength (chunk : ConstantInfo) : Nat :=
  match chunk.value? with
  | some value => go value
  | none => 0
where
  go : Expr → Nat
    | .lam _ _ b _ => go b
    | .app (.app (.const ``List.toArray _) _) l => listLength l
    | _ => 0

/--
Checks with {name}`ok` the first, the last and every element of an array of {name}`n` elements.
Also checks the two elements around {name}`boundary`, where the first chunk ends.
-/
def spotChecks (n boundary : Nat) (ok : Nat → Bool) : String :=
  s!"first: {ok 0}, last: {ok (n - 1)}, around the first boundary: \
    {ok (boundary - 1) && ok boundary}, all: {(List.range n).all ok}"

/--
Elaborates {name}`input`, a document in the genre {name}`Genre.none`, and evaluates it. Logs its
messages and the result of {name}`describe`, which is applied to the document's root part and to the
number of elements in the first chunk of the definition of the document.

It is an error for the document to be undefined, to fail to evaluate or to have no chunks.
-/
def checkLargeDocument (input : String) (describe : Part Genre.none → Nat → String) :
    CommandElabM Unit := do
  let (env, msgs) ← elabInput input
  let docConst := docName (← getMainModule)
  unless env.contains docConst do throwError "The document is not defined. Messages: {msgs}"
  let chunks := documentChunks env docConst
  let some first := chunks[0]?
    | throwError "The definition of the document has no chunks. Messages: {msgs}"
  let part := (← evalDoc env (← getOptions) docConst).toPart
  logInfo m!"messages: {msgs}, {describe part (chunkLength first)}"

/-- The text of a block if it is a paragraph of one text. -/
def paragraphText? : Block Genre.none → Option String
  | Lean.Doc.Block.para #[Lean.Doc.Inline.text s] => some s
  | _ => none

/-- The inlines of the paragraphs among {name}`blocks`, in order. -/
def paragraphInlines (blocks : Array (Block Genre.none)) : Array (Inline Genre.none) :=
  blocks.flatMap fun
    | Lean.Doc.Block.para xs => xs
    | _ => #[]

/-
A document of 5000 top-level paragraphs compiles, and its paragraphs are in the document in their
order in the source. The document's definition refers to them through chunks of 64 consecutive
blocks, so it doesn't have chunks of a large array.
-/
/--
info: messages: [], chunks: 0, blocks: 5000, first: true, last: true, around the first boundary: true, all: true
-/
#test_msgs in
run_cmd do
  let (env, msgs) ← elabInput (docInput ".none" (repeatLines 5000 fun i => s!"{tree i}\n\n"))
  let docConst := docName (← getMainModule)
  let part := (← evalDoc env (← getOptions) docConst).toPart
  logInfo m!"messages: {msgs}, chunks: {(documentChunks env docConst).size}, \
    blocks: {part.content.size}, \
    {spotChecks 5000 64 fun i => (part.content[i]?.bind paragraphText?) == some (tree i)}"

/-
A document of 700 sub-parts compiles, and its sub-parts are in the document in their order in the
source, with their titles.
-/
/--
info: messages: [], sub-parts: 700, first: true, last: true, around the first boundary: true, all: true
-/
#test_msgs in
run_cmd do
  let body := repeatLines 700 fun i => s!"# Part {i}\n\n{tree i}\n\n"
  checkLargeDocument (docInput ".none" body) fun part k => s!"sub-parts: {part.subParts.size}, " ++
    spotChecks 700 k fun i =>
      (part.subParts[i]?.map (·.titleString)) == some s!"Part {i}" &&
      (part.subParts[i]?.bind (·.content[0]?) |>.bind paragraphText?) == some (tree i)

/-
A document of 3000 footnotes compiles, and each footnote reference has the contents of the footnote
that it names.
-/
/--
info: messages: [], footnotes: 3000, first: true, last: true, around the first boundary: true, all: true
-/
#test_msgs in
run_cmd do
  let refs := repeatLines 300 fun p =>
    " ".intercalate ((List.range 10).map fun j => s!"Tree{10 * p + j}[^f{10 * p + j}].") ++ "\n\n"
  let defs := repeatLines 3000 fun i => s!"[^f{i}]: Footnote {i}.\n\n"
  checkLargeDocument (docInput ".none" (refs ++ defs)) fun part k =>
    let footnotes := paragraphInlines part.content |>.filterMap fun
      | Lean.Doc.Inline.footnote name #[Lean.Doc.Inline.text s] => some (name, s)
      | _ => none
    s!"footnotes: {footnotes.size}, " ++
      spotChecks 3000 k fun i => footnotes[i]? == some (s!"f{i}", s!"Footnote {i}.")

/-
A document of 3000 links compiles, and each link reference has the URL of the link that it names.
-/
/--
info: messages: [], links: 3000, first: true, last: true, around the first boundary: true, all: true
-/
#test_msgs in
run_cmd do
  let refs := repeatLines 300 fun p =>
    " ".intercalate ((List.range 10).map fun j => s!"[tree {10 * p + j}][l{10 * p + j}]") ++ "\n\n"
  let defs := repeatLines 3000 fun i => s!"[l{i}]: https://example.com/{i}\n\n"
  checkLargeDocument (docInput ".none" (refs ++ defs)) fun part k =>
    let links := paragraphInlines part.content |>.filterMap fun
      | Lean.Doc.Inline.link #[Lean.Doc.Inline.text s] url => some (s, url)
      | _ => none
    s!"links: {links.size}, " ++
      spotChecks 3000 k fun i => links[i]? == some (s!"tree {i}", s!"https://example.com/{i}")

/-
A document in a module whose definition has chunks is evaluated in a file that imports the module,
and its sub-parts are in their order in the source.
-/
/-- info: sub-parts: 300, titles in order: true, chunks: true -/
#test_msgs in
run_cmd do
  let docConst := docName `VersoTests.LargeBlocks.Document
  let chunks := documentChunks (← getEnv) docConst
  let part := %doc VersoTests.LargeBlocks.Document
  let titles := part.subParts.map (·.titleString)
  logInfo m!"sub-parts: {part.subParts.size}, \
    titles in order: {titles == (Array.range 300).map (s!"Part {·}")}, \
    chunks: {!chunks.isEmpty}"

/- The definition of a document of ordinary size doesn't have chunks. -/
/-- info: messages: [], chunks: 0 -/
#test_msgs in
run_cmd do
  let (env, msgs) ← elabInput (docInput ".none" sample)
  logInfo m!"messages: {msgs}, chunks: {(documentChunks env (docName (← getMainModule))).size}"

/-
A document of 700 sub-parts is chunked when its metadata has an elaboration error, and the error is
its only message.
-/
/-- info: messages: [4:7 Unknown identifier `nonexistentTag`], chunks: true -/
#test_msgs in
run_cmd do
  let (env, msgs) ← elabInput <| manual <| "%%%\ntag := nonexistentTag\n%%%\n\n" ++
    repeatLines 700 fun i => s!"# Part {i}\n\n{tree i}\n\n"
  logInfo m!"messages: {msgs}, \
    chunks: {!(documentChunks env (docName (← getMainModule))).isEmpty}"

/-
A document of 700 sub-parts is chunked when the metadata of its last sub-part has a type error, and
the error is its only message.
-/
/-- info: messages: [2806:7 failed to synthesize instance of type class], chunks: true -/
#test_msgs in
run_cmd do
  let body := repeatLines 700 fun i => s!"# Part {i}\n\n{tree i}\n\n"
  let (env, msgs) ← elabInput <| manual <| body ++ "# Last Part\n\n%%%\ntag := 5\n%%%\n\n"
  logInfo m!"messages: {msgs}, \
    chunks: {!(documentChunks env (docName (← getMainModule))).isEmpty}"
