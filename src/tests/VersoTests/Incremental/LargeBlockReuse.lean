/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso

set_option doc.verso true

/-!
Tests that a reused top-level block that is compiled in chunks keeps its chunks. Chunks are
auxiliary definitions that contain the elements of a block's large arrays, and the block's
definition refers to them. A reused block restores the environment that was saved after it, so its
chunks must be part of that environment. After an edit in a late item of a large list, the items
before it are reused, and the list's chunks are made again when the list is compiled. The children
of a large incremental directive behave in the same way, also when they are elaborated by priority.

A failure means that after an edit that reuses the large block, the document differs from a fresh
elaboration of the same text, or can't be evaluated. The tests elaborate documents with Lean's
incremental processing of commands under the options of the language server.
-/

namespace Verso.Tests.Incremental.LargeBlockReuse

open Lean Elab Command Language
open Verso.Doc

/-- Logs the time at which it is elaborated, in nanoseconds, and elaborates to an empty inline. -/
@[role]
public meta def stamp : Verso.Doc.Elab.RoleExpanderOf Unit
  | (), _ => do
    logInfo m!"stamped at {← IO.monoNanosNow}"
    ``(Verso.Doc.Inline.concat #[])

/-- A directive whose value is its children's blocks, which are reused after an edit. -/
@[directive]
public meta def forest : Verso.Doc.Elab.IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Verso.Doc.Elab.Incremental.elabChildrenThen contents
      fun xs => ``(Verso.Doc.Block.concat $xs)

/-- Priority 1 for a block that uses the role {name}`stamp`, and 0 for every other block. -/
meta def stampedFirst (b : Lean.Doc.VersoBlock) : Verso.Doc.Elab.CallbackM Nat :=
  return if (b.raw.find? fun s => s.isIdent && s.getId == `stamp).isSome then 1 else 0

/--
A directive whose value is its children's blocks, which elaborates the blocks that use the role
{name}`stamp` first.
-/
@[directive]
public meta def grove : Verso.Doc.Elab.IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Verso.Doc.Elab.Incremental.elabChildrenThen contents
      (fun xs => ``(Verso.Doc.Block.concat $xs)) (priority := stampedFirst)

/--
Elaborates {name}`input` as commands in the current environment, reusing the results of the
commands of {name}`old?` that are unchanged.

Commands are reused under these options, which are those of the language server. Elaboration is
synchronous, so that the resulting environment has the compiled documents.
-/
meta def elabInput (input : String) (old? : Option IncrementalState) :
    CommandElabM IncrementalState := do
  let opts := (← getOptions).setBool `internal.cmdlineSnapshots false
  IO.processCommandsIncrementally (Parser.mkInputContext input "Input.lean") {}
    (Command.mkState (← getEnv) {} opts) old?

meta unsafe def evalDocUnsafe (env : Environment) (opts : Options) (n : Name) :
    IO (VersoDoc Genre.none) :=
  IO.ofExcept <| env.evalConst (VersoDoc Genre.none) opts n (checkMeta := false)

/--
Evaluates the document that the constant {name}`n` of {name}`env` defines. The constant needn't be
{lit}`meta`, since the test module imports Verso's code as {lit}`meta`.
-/
@[implemented_by evalDocUnsafe]
meta opaque evalDoc (env : Environment) (opts : Options) (n : Name) : IO (VersoDoc Genre.none)

/-- The texts of the messages of the elaboration {name}`st`, once its snapshots are finished. -/
meta def messagesOf (st : IncrementalState) : IO (Array String) :=
  (toSnapshotTree st.initialSnap).getAll.flatMap (·.diagnostics.msgLog.toArray)
    |>.mapM (·.data.toString)

/--
The result of an elaboration that a test compares: the messages, whether the definitions under the
document's constant include chunks, and the document's root part as text.
-/
meta structure Elaborated where
  messages : Array String
  chunked : Bool
  part : String
deriving BEq

/--
Reads the result of the elaboration {name}`st` of a document whose constant is {name}`docConst`. A
private constant counts with its name in the source.

The definitions under {name}`docConst` include chunks when the value of {name}`docConst` doesn't
refer to all of them, since only the blocks' definitions refer to their chunks.
-/
meta def Elaborated.of (st : IncrementalState) (docConst : Name) : CommandElabM Elaborated := do
  let env := st.commandState.env
  let messages := (← messagesOf st).filter (!·.startsWith "stamped at")
  let constants := env.constants.map₂.toList
  let some (name, doc) := constants.find? (privateToUserName ·.1 == docConst)
    | throwError "The document is not defined: {messages}"
  let used := doc.getUsedConstantsAsSet
  let chunked := constants.any fun (c, _) =>
    docConst.isPrefixOf (privateToUserName c) && c != name && !used.contains c
  let part := toString (repr (← evalDoc env (← getOptions) name).toPart)
  return { messages, chunked, part }

/-- A list of 950 items, which is compiled in chunks. The first item has the role {lit}`stamp`. -/
meta def largeList : String := Id.run do
  let mut out := "* Tree number 0 {stamp}[] grows in the forest.\n\n"
  for i in 1...950 do
    out := out ++ s!"* Tree number {i} grows in the forest.\n\n"
  return out

/-- {name}`largeList` with an edit in its item number 940. -/
meta def editedLargeList : String :=
  largeList.replace "Tree number 940 grows" "Tree number 940 grew"

/--
The directive {name}`forest` with 950 paragraphs, whose array of blocks is compiled in chunks. The
first paragraph has the role {lit}`stamp`.
-/
meta def largeDirective : String := Id.run do
  let mut out := ":::forest\nTree number 0 {stamp}[] grows in the forest.\n\n"
  for i in 1...950 do
    out := out ++ s!"Tree number {i} grows in the forest.\n\n"
  return out ++ ":::\n"

/--
The directive {name}`grove` with 951 paragraphs, whose array of blocks is compiled in chunks. The
last paragraph has the role {lit}`stamp`, so it is elaborated first.
-/
meta def largePriorityDirective : String := Id.run do
  let mut out := ":::grove\n"
  for i in 0...950 do
    out := out ++ s!"Tree number {i} grows in the forest.\n\n"
  return out ++ "Tree number 950 {stamp}[] grows in the forest.\n:::\n"

/--
{name}`largePriorityDirective` with an edit in its paragraph number 940. The edit keeps the text's
length, so the children after it keep their positions.
-/
meta def editedLargePriorityDirective : String :=
  largePriorityDirective.replace "Tree number 940 grows" "Tree number 940 rises"

/-- {name}`largeDirective` with an edit in its paragraph number 940. -/
meta def editedLargeDirective : String :=
  largeDirective.replace "Tree number 940 grows" "Tree number 940 grew"

/--
Checks the elaboration of {name}`new` that reuses that of {name}`old`. Both texts contain a large
list. The stamp in the list's first item keeps its time, and the result equals a fresh elaboration's,
chunks included.
-/
meta def checkReused (old new : String) (docConst : Name) : CommandElabM Unit := do
  let oldSt ← elabInput old none
  let newSt ← elabInput new (some oldSt)
  let stamps (st : IncrementalState) := return (← messagesOf st).filter (·.startsWith "stamped at")
  let reused := (← stamps oldSt) == (← stamps newSt) && !(← stamps oldSt).isEmpty
  let elaborated ← Elaborated.of newSt docConst
  let fresh ← Elaborated.of (← elabInput new none) docConst
  logInfo m!"reused: {reused}, chunks: {elaborated.chunked}, \
    same as a fresh elaboration: {elaborated == fresh}"

/-
After a paragraph is added after the last top-level block of a `#doc` document, a large list that
was the last block is reused with its chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let doc := "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ largeList
  checkReused doc (doc ++ "Leaves change color in the fall.\n") (docName (← getMainModule))

/-
After an edit to a paragraph after a large list in a `#docs` document, the list is reused with its
chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let docs (tail : String) := "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n" ++ largeList ++ tail ++ "\n:::::::\n"
  checkReused (docs "Leaves change color in the fall.") (docs "Leaves change color in the autumn.")
    `trees

/-
After an edit in one of the last items of a large list that is the last top-level block of a `#doc`
document, the items before it are reused, and the list is compiled in chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let doc (list : String) :=
    "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
      #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ list
  checkReused (doc largeList) (doc editedLargeList) (docName (← getMainModule))

/-
After an edit in one of the last items of a large list in a `#docs` document, the items before it
are reused, and the list is compiled in chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let docs (list : String) := "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n" ++ list ++
    "Leaves change color in the fall.\n:::::::\n"
  checkReused (docs largeList) (docs editedLargeList) `trees

/-
After an edit in one of the last children of a large incremental directive that is the last
top-level block of a `#doc` document, the children before it are reused, and the directive is
compiled in chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let doc (directive : String) :=
    "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
      #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ directive
  checkReused (doc largeDirective) (doc editedLargeDirective) (docName (← getMainModule))

/-
After an edit in one of the last children of a large incremental directive in a `#docs` document,
the children before it are reused, and the directive is compiled in chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let docs (directive : String) := "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n" ++ directive ++
    "Leaves change color in the fall.\n:::::::\n"
  checkReused (docs largeDirective) (docs editedLargeDirective) `trees

/-
After an edit in a large incremental directive whose children are elaborated by priority, the
children before the edited one in the order of elaboration are reused. Among them is the last child,
which comes after the edit in the text and keeps its position. The directive is compiled in chunks.
-/
/-- info: reused: true, chunks: true, same as a fresh elaboration: true -/
#test_msgs in
run_cmd do
  let doc (directive : String) :=
    "open Verso.Tests.Incremental.LargeBlockReuse\n\n\
      #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ directive
  checkReused (doc largePriorityDirective) (doc editedLargePriorityDirective)
    (docName (← getMainModule))
