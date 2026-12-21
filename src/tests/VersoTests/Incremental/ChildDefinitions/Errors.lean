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
meta import VersoTests.Incremental.ChildDefinitions.Documents

set_option doc.verso true

/-!
Tests of the errors of documents whose children and top-level blocks are in chunks.

A failure means that such a document reports an error that it wouldn't report otherwise, misses
one, or reports one that doesn't say what is wrong. The tests elaborate {lit}`#docs` documents
with Lean's incremental processing of commands under the options of the language server.
-/

namespace Verso.Tests.Incremental.ChildDefinitions

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)

/-- A global constant that has the name of a local variable of the directive {lit}`binder`. -/
public def boundAndGlobal : Nat := 3

/-- A role whose term refers to the local variable {lit}`boundInParent`. -/
@[role]
public meta def usesBound : RoleExpanderOf Unit
  | (), _ => ``(Verso.Doc.Inline.text (toString $(mkIdent `boundInParent)))

/-- A role whose term refers to {lit}`boundAndGlobal`. -/
@[role]
public meta def usesGlobal : RoleExpanderOf Unit
  | (), _ => ``(Verso.Doc.Inline.text (toString $(mkIdent `boundAndGlobal)))

/-- A role whose term has the type {name}`Nat` where an inline is expected. -/
@[role]
public meta def mistyped : RoleExpanderOf Unit
  | (), _ => ``(Verso.Doc.Inline.text (5 : Nat))

/-- The third word of each paragraph in the block {name}`b` as a number, at any depth. -/
meta partial def paragraphNumbers (b : Verso.Doc.Block Verso.Doc.Genre.none) : Array Nat :=
  match b with
  | .para xs => match xs[0]? with
    | some (Verso.Doc.Inline.text s) =>
      let digits (w : String) := String.ofList (w.toList.filter Char.isDigit)
      ((s.splitOn " ")[2]?.bind (digits · |>.toNat?)).toArray
    | _ => #[]
  | .concat bs => bs.flatMap paragraphNumbers
  | _ => #[]

/--
A directive whose term binds the local variables {lit}`boundInParent` and {lit}`boundAndGlobal`
around its children.
-/
@[directive]
public meta def binder : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents fun xs =>
      `(let $(mkIdent `boundInParent) : Nat := 7
        let $(mkIdent `boundAndGlobal) : Nat := 7
        Verso.Doc.Block.concat $xs)

/--
The directive {lit}`binder` with {name}`n` children. The first child and the last one are the
paragraph {name}`special`, and the others are paragraphs about trees. In a list, each child is an
item of the list.
-/
meta def binderWith (n : Nat) (special : String) (list := false) : String :=
  let child (text : String) := if list then s!"* {text}\n" else s!"{text}\n\n"
  let rest := (List.range (n - 2)).map fun i => child s!"Tree number {i} grows."
  let children := if n == 1 then [child special] else child special :: rest ++ [child special]
  s!":::binder\n{String.join children}:::\n"

/--
The errors of the elaboration {name}`st`, and whether they are at the places in {name}`input` where
{name}`special` starts, one error at each.
-/
meta def errorsAt (st : IncrementalState) (input special : String) :
    CommandElabM (Array String × Bool) := do
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  let errors := tree.getAll.flatMap (·.diagnostics.msgLog.toArray)
    |>.filter (·.severity == .error)
  let fileMap := FileMap.ofString (docs input)
  let places := ((docs input).splitOn special).dropLast.foldl (init := (#[], 0))
    (fun (acc, offset) piece =>
      let pos := fileMap.toPosition ⟨offset + piece.utf8ByteSize⟩
      (acc.push (pos.line, pos.column), offset + piece.utf8ByteSize + special.utf8ByteSize)) |>.1
  let positions := errors.map (fun m => (m.pos.line, m.pos.column))
    |>.qsort fun (l, c) (l', c') => l < l' || (l == l' && c < c')
  return (← errors.mapM (·.data.toString), positions == places)

/-
A child's term that refers to a local variable of its parent's term is an error at the child, with
the same message at every number of children. The first child is in a chunk of 64 children from 64
children on, and the last one isn't in a chunk at 65 and 130 children. The items of a list inside
the directive have the same errors.
-/
/--
info: 1 children: at the children: true, list: true
3 children: at the children: true, list: true
63 children: at the children: true, list: true
64 children: at the children: true, list: true
65 children: at the children: true, list: true
130 children: at the children: true, list: true
messages: [Unknown identifier `boundInParent`

A child's term can't refer to a local variable that its parent's term binds.]
-/
#test_msgs in
run_cmd do
  let special := "{usesBound}[]"
  let mut lines := #[]
  let mut messages := #[]
  for n in [1, 3, 63, 64, 65, 130] do
    let input := binderWith n s!"The value is {special}."
    let (errors, atChildren) ← errorsAt (← elabDocs input) input special
    let listInput := binderWith n s!"The value is {special}." (list := true)
    let (listErrors, inList) ← errorsAt (← elabDocs listInput) listInput special
    messages := (errors ++ listErrors).foldl (fun ms m => if ms.contains m then ms else ms.push m)
      messages
    lines := lines.push s!"{n} children: at the children: {atChildren}, list: {inList}"
  logInfo ("\n".intercalate (lines.push s!"messages: {messages.toList}").toList)

/-
An error in a child's term that isn't about an unknown identifier doesn't say that a child's term
can't refer to its parent's local variables, at every number of children.
-/
/--
info: 1 children: errors: 2, with the note: 0
3 children: errors: 4, with the note: 0
63 children: errors: 4, with the note: 0
64 children: errors: 4, with the note: 0
65 children: errors: 4, with the note: 0
130 children: errors: 4, with the note: 0
-/
#test_msgs in
run_cmd do
  let special := "{mistyped}[]"
  let mut lines := #[]
  for n in [1, 3, 63, 64, 65, 130] do
    let mut errors := #[]
    for list in [false, true] do
      let input := binderWith n s!"The value is {special}." (list := list)
      errors := errors ++ (← errorsAt (← elabDocs input) input special).1
    let noted := errors.filter (·.contains "can't refer to a local variable")
    lines := lines.push s!"{n} children: errors: {errors.size}, with the note: {noted.size}"
  logInfo ("\n".intercalate lines.toList)

/-
A child's term that refers to a name that is both a global constant and a local variable of its
parent's term refers to the global constant at every number of children.
-/
/--
info: 1 children: errors: #[], 3 appears 1 times, 7 appears 0 times
3 children: errors: #[], 3 appears 2 times, 7 appears 0 times
63 children: errors: #[], 3 appears 2 times, 7 appears 0 times
64 children: errors: #[], 3 appears 2 times, 7 appears 0 times
65 children: errors: #[], 3 appears 2 times, 7 appears 0 times
130 children: errors: #[], 3 appears 2 times, 7 appears 0 times
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [1, 3, 63, 64, 65, 130] do
    let st ← elabDocs (binderWith n "The value is {usesGlobal}[].")
    let text := toString (repr (← rootPart st))
    let count (value : String) := (text.splitOn s!"text \"{value}\"").length - 1
    lines := lines.push s!"{n} children: errors: {← messagesOf st}, \
      3 appears {count "3"} times, 7 appears {count "7"} times"
  logInfo ("\n".intercalate lines.toList)

/-
A child that doesn't refer to its parent's local variables has the same value in a directive that
binds them as in one that doesn't, at every number of children.
-/
/--
info: 1 children: true
3 children: true
63 children: true
64 children: true
65 children: true
130 children: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [1, 3, 63, 64, 65, 130] do
    let input := binderWith n "The value is fixed."
    let inBinder ← partOf (← elabDocs input)
    let inKept ← partOf (← elabDocs (input.replace ":::binder" ":::kept"))
    lines := lines.push s!"{n} children: {inBinder == inKept}"
  logInfo ("\n".intercalate lines.toList)

/-
A metadata block after a part's blocks is an error, whether or not the blocks are in chunks.
-/
/--
info: after 63 blocks: rejected: true
after 64 blocks: rejected: true
after 65 blocks: rejected: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 65] do
    let messages ← messagesOf (← elabDocs (paragraphs n ++ "%%%\ntag := \"trees\"\n%%%\n"))
    let rejected :=
      messages.any (·.contains "Metadata blocks must precede both content and subsections")
    lines := lines.push s!"after {n} blocks: rejected: {rejected}"
  logInfo ("\n".intercalate lines.toList)

/--
The number of elements of the array of children of the block {name}`b`, a list, a description list
or the block of a directive, and the paragraph numbers of each element. A directive's block is a
concatenation of one block, the directive's value.
-/
meta def childNumbers (b : Verso.Doc.Block Verso.Doc.Genre.none) : Nat × Array (Array Nat) :=
  match b with
  | .concat #[.concat bs] => (bs.size, bs.map paragraphNumbers)
  | .ul items => (items.size, items.map (·.contents.flatMap paragraphNumbers))
  | .dl items => (items.size, items.map (·.desc.flatMap paragraphNumbers))
  | _ => (0, #[])

/-
The array of children of a block has an element for each child, also when a chunk of the children
fails to compile, and each other child stays at its place. The block is a directive, a directive
with priorities, a list or a description list. The child with the error is the first one of a
chunk. Odd children mention pines, which the directive with priorities elaborates first.
-/
/--
info: kept, 65 children, error in 0: errors: 1, elements: 65, at their places: 1
kept, 130 children, error in 0: errors: 1, elements: 130, at their places: 66
kept, 130 children, error in 65: errors: 1, elements: 130, at their places: 66
ranked, 130 children, error in 1: errors: 1, elements: 130, at their places: 66
list, 130 children, error in 65: errors: 1, elements: 130, at their places: 66
description list, 130 children, error in 65: errors: 1, elements: 130, at their places: 66
-/
#test_msgs in
run_cmd do
  let child (kind : String) (i : Nat) (error : Bool) : String :=
    let text := s!"{if i % 2 == 1 then "Pines" else "Tree"} number {i}\
      {if error then " {mistyped}[]" else ""}."
    match kind with
    | "list" => s!"* {text}\n\n"
    | "description list" => s!": Item {i}\n\n  {text}\n\n"
    | _ => s!"{text}\n\n"
  let mut lines := #[]
  for (kind, n, error) in [("kept", 65, 0), ("kept", 130, 0), ("kept", 130, 65), ("ranked", 130, 1),
      ("list", 130, 65), ("description list", 130, 65)] do
    let children := String.join <| (List.range n).map fun i => child kind i (i == error)
    let input := if kind == "kept" || kind == "ranked" then s!":::{kind}\n{children}:::\n"
      else children
    let st ← elabDocs input
    let errors := (← messagesOf st).size
    let (size, numbers) := match (← rootPart st).content[0]? with
      | some b => childNumbers b
      | none => (0, #[])
    let atPlace := numbers.zipIdx.filter fun (ns, i) => ns == #[i]
    lines := lines.push s!"{kind}, {n} children, error in {error}: errors: {errors}, \
      elements: {size}, at their places: {atPlace.size}"
  logInfo ("\n".intercalate lines.toList)

/-
A chunk of a top-level block's children is compiled with the suppression of elaboration errors when
the errors of one of its children are suppressed. The top-level block has a parse error in its last
list item, so the unknown identifier in the first item is reported only when a chunk contains the
first item and not the last one.
-/
/--
info: 63 items: unknown identifier reported: false
64 items: unknown identifier reported: false
65 items: unknown identifier reported: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [63, 64, 65] do
    let items := String.join <| (List.range n).map fun i =>
      if i == 0 then "* The value is {usesBound}[].\n\n"
      else if i + 1 == n then s!"* Leaf {i} *unclosed\n\n"
      else s!"* Leaf {i}.\n\n"
    let messages ← messagesOf (← elabDocs items)
    let reported := messages.any (·.contains "boundInParent")
    lines := lines.push s!"{n} items: unknown identifier reported: {reported}"
  logInfo ("\n".intercalate lines.toList)

/-- A string that says whether elaboration errors are suppressed where the term is elaborated. -/
syntax (name := errorSuppressionStatus) "error_suppression_status%" : term

@[term_elab errorSuppressionStatus]
public meta def elabErrorSuppressionStatus : Term.TermElab := fun _ _ =>
  return toExpr (if (← readThe Core.Context).suppressElabErrors then "suppressed" else "reported")

/-- A role whose text says whether elaboration errors are suppressed in its term. -/
@[role]
public meta def showsErrorSuppression : RoleExpanderOf Unit
  | (), _ => ``(Verso.Doc.Inline.text error_suppression_status%)

/--
A list of {name}`n` items, of which the first is {name}`first` and the last is {name}`last`.
-/
meta def listWithFirstAndLast (n : Nat) (first last : String) : String :=
  s!"* {first}\n\n" ++
    String.join ((List.range (n - 2)).map fun i => s!"* Leaf {i}.\n\n") ++ s!"* {last}\n\n"

/-
An edit that adds or repairs a parse error in the last item of a long list gives the messages and
the value of a fresh elaboration of the edited document. The first item has an unknown identifier,
or it says whether its errors are suppressed. The chunks of the list's items are compiled before the
edit.
-/
/--
info: 65 items, adding a parse error: messages as fresh: true, value as fresh: true
65 items, repairing a parse error: messages as fresh: true, value as fresh: true
130 items, adding a parse error: messages as fresh: true, value as fresh: true
130 items, repairing a parse error: messages as fresh: true, value as fresh: true
-/
#test_msgs in
run_cmd do
  let mut lines := #[]
  for n in [65, 130] do
    for (edit, old, new) in [("adding a parse error", "Last complete.", "Last *unclosed"),
        ("repairing a parse error", "Last *unclosed", "Last complete.")] do
      let mut sameMessages := true
      let mut sameValue := true
      for first in ["First {usesBound}[].", "First {showsErrorSuppression}[]."] do
        let before ← elabDocs (listWithFirstAndLast n first old)
        let after ← elabInput (docs (listWithFirstAndLast n first new)) (some before)
        let fresh ← elabDocs (listWithFirstAndLast n first new)
        let sorted (st : IncrementalState) := return (← messagesOf st).qsort (· < ·)
        sameMessages := sameMessages && (← sorted after) == (← sorted fresh)
        sameValue := sameValue && (← partOf after) == (← partOf fresh)
      lines := lines.push s!"{n} items, {edit}: \
        messages as fresh: {sameMessages}, value as fresh: {sameValue}"
  logInfo ("\n".intercalate lines.toList)
