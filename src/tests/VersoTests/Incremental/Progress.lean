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
meta import VersoTests.Incremental.DocsCommandSnapshots
public meta import VersoTests.Incremental.ProgressPause

set_option doc.verso true

/-!
Tests of the progress that the language server reports while the children of a top-level block are
elaborated. A failure means that the editor marks finished children as still in progress.

Each test elaborates a document with Lean's incremental processing of commands and pauses the
elaboration of one child, which contains the {lit}`pauseHere` role: the role blocks until the test
resumes it. While the child is paused, the test computes the ranges in progress from the snapshot
tree by the language server's rule.
-/

namespace Verso.Tests.Incremental.Progress

open Lean Elab Command Language
open Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (serverOptions waitForAll)
open Verso.Tests.Incremental.Promises (waitInTime)

/-- Pauses with {name}`pause` and elaborates to an empty inline. -/
@[role]
public meta def pauseHere : RoleExpanderOf Unit
  | (), _ => do
    pause
    ``(Verso.Doc.Inline.concat #[])

/--
A directive whose value is its children's blocks. Its children are elaborated incrementally, and
then it pauses as the {lit}`pauseHere` role does.
-/
@[directive]
public meta def pauseAfterChildren : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents fun xs => do
    pause
    ``(Verso.Doc.Block.concat $xs)

/--
A {name}`pauseAfterChildren` directive that elaborates its block quotes before its other children.
-/
@[directive]
public meta def quotesFirst : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let priority (b : Lean.Doc.VersoBlock) : CallbackM Nat :=
      return if b.raw.isOfKind ``Lean.Doc.Parser.Block.blockquote then 1 else 0
    return Incremental.elabChildrenThen (priority := priority) contents fun xs => do
      pause
      ``(Verso.Doc.Block.concat $xs)

/-- The range {name}`r` in {name}`text` as lines and columns. -/
meta def showRange (text : String) (r : Syntax.Range) : String :=
  let fileMap := FileMap.ofString text
  let (start, stop) := (fileMap.toPosition r.start, fileMap.toPosition r.stop)
  s!"{start.line}:{start.column}-{stop.line}:{stop.column}"

/--
Whether one of the ranges {name}`ranges` is on the line of {name}`text` that has the first
occurrence of {name}`part`. The editor marks such a line as in progress.
-/
meta def marksLine (ranges : Array Syntax.Range) (text part : String) : Bool :=
  let fileMap := FileMap.ofString text
  let line := (fileMap.toPosition (text.find part).offset).line
  ranges.any fun r =>
    (fileMap.toPosition r.start).line ≤ line && line ≤ (fileMap.toPosition r.stop).line

/--
The ranges in progress while Lean elaborates {name}`input`: one array during each pause, and a last
one after the elaboration, as {name}`whilePaused` pauses.
-/
meta def progressWhilePaused (input : String) (pauses : Nat) :
    CommandElabM (Array (Array Syntax.Range)) :=
  whilePaused input pauses fun first => progress (.finished none (toSnapshotTree first))

/-
While the second item of a top-level list is elaborated, the ranges in progress are that item's
paragraph and the empty ranges that Lean reports for the list's command and for the commands after
it. The empty range of the list's command marks the first item's line, since the list starts there.
Once the elaboration finishes, nothing is in progress.
-/
/--
info: while the second item runs: [5:0-5:0, 7:2-7:39, 8:0-8:0]
first item's line marked: true
second item in progress: true
afterwards: []
-/
#test_msgs in
run_cmd do
  let input := "open Verso.Tests.Incremental.Progress\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n\
    * Oaks grow slowly.\n\n\
    * Moss {pauseHere}[] covers the stones.\n"
  let #[running, after] ← progressWhilePaused input 1
    | throwError "expected two steps"
  logInfo m!"while the second item runs: {running.map (showRange input)}\n\
    first item's line marked: {marksLine running input "Oaks"}\n\
    second item in progress: {marksLine running input "Moss"}\n\
    afterwards: {after.map (showRange input)}"

/-
In a list in the second item of a top-level list, the finished first item of the inner list isn't in
progress while its second item is elaborated, and neither is the paragraph before the inner list.
-/
/--
info: while the inner second item runs: [5:0-5:0, 11:4-11:33, 12:0-12:0]
inner first item in progress: false
paragraph before the inner list in progress: false
inner second item in progress: true
afterwards: []
-/
#test_msgs in
run_cmd do
  let input := "open Verso.Tests.Incremental.Progress\n\n\
    #doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n\
    * Oaks grow slowly.\n\n\
    * Moss covers the stones.\n\n  \
      * Ferns unfold.\n\n  \
      * Lichen {pauseHere}[] spreads.\n"
  let #[running, after] ← progressWhilePaused input 1
    | throwError "expected two steps"
  logInfo m!"while the inner second item runs: {running.map (showRange input)}\n\
    inner first item in progress: {marksLine running input "Ferns"}\n\
    paragraph before the inner list in progress: {marksLine running input "Moss"}\n\
    inner second item in progress: {marksLine running input "Lichen"}\n\
    afterwards: {after.map (showRange input)}"

/--
The document whose top-level blocks are {name}`blocks`, which can use the role and the directive of
this module that pause.
-/
meta def pausingDoc (blocks : String) : String :=
  "open Verso.Tests.Incremental.Progress\n\n#doc (Verso.Doc.Genre.none) \"Trees\" =>\n\n" ++ blocks

/-
While a directive nested in another is elaborated, the editor marks the delimiters of each
directive that hasn't finished and only the children that haven't finished. While the inner
directive's second child on line 11 is paused, the marked lines are the delimiters on lines 5, 8,
14 and 15, the children on lines 11 and 13, and the lines from 17 on. While the inner directive is
paused after its children, the delimiters of both directives are marked, and while the outer
directive is paused after its children, only the outer one's.
-/
/--
info: while the second child runs: [5, 8, 11, 13, 14, 15, 17, 18]
while the inner directive is paused: [5, 8, 14, 15, 17, 18]
while the outer directive is paused: [5, 15, 17, 18]
afterwards: []
-/
#test_msgs in
run_cmd do
  let input := pausingDoc "::::pauseAfterChildren\n\
    Oaks grow slowly.\n\n\
    :::pauseAfterChildren\n\
    Moss covers the stones.\n\n\
    Ferns {pauseHere}[] unfold.\n\n\
    Pines stand tall.\n\
    :::\n\
    ::::\n\n\
    Lichen spreads.\n"
  let #[child, inner, outer, after] ← progressWhilePaused input 3
    | throwError "expected four steps"
  logInfo m!"while the second child runs: {markedLines child input}\n\
    while the inner directive is paused: {markedLines inner input}\n\
    while the outer directive is paused: {markedLines outer input}\n\
    afterwards: {markedLines after input}"

/-
A directive without its closing delimiter marks only its opening delimiter while it pauses after its
children. The empty range at the end of line 8 stands for the child that finishes the document, and
the one on line 9 for the commands after the directive.
-/
/--
info: while the second child runs: [5:0-5:3, 8:0-8:37, 9:0-9:0]
while the directive is paused: [5:0-5:3, 8:37-8:37, 9:0-9:0]
afterwards: []
-/
#test_msgs in
run_cmd do
  let input := pausingDoc ":::pauseAfterChildren\n\
    Oaks grow slowly.\n\n\
    Moss {pauseHere}[] covers the stones.\n"
  let #[child, result, after] ← progressWhilePaused input 2
    | throwError "expected three steps"
  logInfo m!"while the second child runs: {child.map (showRange input)}\n\
    while the directive is paused: {result.map (showRange input)}\n\
    afterwards: {after.map (showRange input)}"

/-
While a child of a directive with priorities is paused, the editor marks only that child and the
directive's delimiters among the directive's lines, even when a child after it has finished. The
directive on lines 5 to 11 elaborates its block quote on line 10 first and then its paragraphs, so
the paragraph on line 6 and the block quote have finished while the paragraph on line 8 is paused.
-/
/--
info: while the paragraph on line 8 runs: [5, 8, 11, 13, 14]
while the directive is paused: [5, 11, 13, 14]
afterwards: []
-/
#test_msgs in
run_cmd do
  let input := pausingDoc ":::quotesFirst\n\
    Oaks grow slowly.\n\n\
    Moss {pauseHere}[] covers the stones.\n\n\
    > Ferns unfold.\n\
    :::\n\n\
    Lichen spreads.\n"
  let #[child, result, after] ← progressWhilePaused input 2
    | throwError "expected three steps"
  logInfo m!"while the paragraph on line 8 runs: {markedLines child input}\n\
    while the directive is paused: {markedLines result input}\n\
    afterwards: {markedLines after input}"
