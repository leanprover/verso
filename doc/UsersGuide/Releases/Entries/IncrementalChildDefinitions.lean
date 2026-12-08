/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := true
  tag := "incremental-child-definitions"
  prs := [1160]

#doc (Manual) "Compiled Chunks of Large Blocks" =>

Very large top-level blocks are now compiled in chunks, rather than all at once.
This allows for incremental reuse of some compiled blocks while avoiding the substantial overhead of compiling each sub-block separately.

Changes for the authors of genres and extensions:
 * The term that results from elaborating a child block can't refer to local variables bound by the parent term.
 * The term that {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen` passes to its function is an array, but not always an array literal.
 * {name Verso.Doc.Elab.Incremental.elabChildren}`Incremental.elabChildren` now returns a term that denotes an array, rather than an array of terms that the caller should insert into an array literal.
 * {name Verso.Doc.Elab.Incremental.elabChildrenWithTraceRecords}`Incremental.elabChildrenWithTraceRecords` takes the type of the children's terms as its parameter `elemType` and returns the term of their array.
 * {name Verso.Doc.Elab.Incremental.elabChildArray}`Incremental.elabChildArray` is new.
    It elaborates children in the same order as {name Verso.Doc.Elab.Incremental.elabChildrenByPriority}`Incremental.elabChildrenByPriority` and returns a term that represents the resulting array of elaborated blocks.
 * {name Verso.Doc.Elab.DocElabContext}`DocElabContext` has an additional field {name Verso.Doc.Elab.DocElabContext.childDefinitionPrefix}`childDefinitionPrefix`, which is a prefix to be added to the names of the children's chunks.
 * {name Verso.Doc.Elab.FinishedPart.toSyntax}`FinishedPart.toSyntax` takes a function `blocksTerm` that turns an array of blocks into a term for a part.
 * {name Verso.Doc.Elab.Chunks.chunkLargeArrays}`Chunks.chunkLargeArrays` takes the parameter `bodyThreshold`.
   Its parameter for block elaboration is {name Verso.Doc.Elab.Chunks.definitionBodyThreshold}`Chunks.definitionBodyThreshold`.
 * `Verso.Doc.Elab.Monad` imports `Verso.Doc.Elab.Chunks` publicly.
