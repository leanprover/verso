/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoTests.Incremental.LeanCode
import VersoTests.Incremental.HighlightNamesWatch

/-!
Tests of the names of delayed highlights, the highlighted code that a document of the manual genre
refers to by name. A failure means that after an edit a delayed highlight has a name other than the
one that a fresh elaboration gives it, that two delayed highlights of a document have the same name,
or that the document depends on the order in which highlighting finishes.

The tests elaborate {lit}`#docs` documents with Lean's incremental processing of commands under the
options of the language server.
-/

namespace Verso.Tests.Incremental.HighlightNames

open Lean Elab Command Language Language.Lean Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.LeanCode (elabEdit sameAsFresh docValue)

/-- The term for the concatenation of the blocks {name}`xs`. -/
def concat (xs : Term) : DocElabM Term := ``(Verso.Doc.Block.concat $xs)

/-- Priority 1 for a code block, and 0 for every other block. -/
def codeBlocksFirst (b : Lean.Doc.VersoBlock) : CallbackM Nat :=
  return if (Lean.Doc.CodeBlockView.of b).isSome then 1 else 0

/-- A directive whose value is its children's blocks, which it elaborates code blocks first. -/
@[directive]
def codeFirst : IncrementalDirectiveExpanderOf Unit
  | (), contents => return Incremental.elabChildrenThen contents concat (priority := codeBlocksFirst)

/-- A {lit}`#docs` document of the manual genre with the given blocks. -/
def docs (blocks : String) : String :=
  s!"open Verso.Genre.Manual Verso.Genre.Manual.InlineLean Verso.Tests.Incremental.HighlightNames\n\n\
    #docs (Verso.Genre.Manual) leanDoc \"Lean\" :=\n:::::::\n{blocks}:::::::\n"

/--
The reconstruction data of the document's constant {lit}`leanDoc` in {name}`st`, or {name}`none`
when the document isn't defined.
-/
def reconstruction (st : IncrementalState) : Option Json := do
  let values ← docValue st
  let (_, doc) ← values.find? (·.1 == `leanDoc)
  let .lit (.strVal data) ← doc.getAppArgs.back? | none
  (Json.parse data).toOption

/-- The number of occurrences of the constant {name}`c` in {name}`e`, counting shared subterms. -/
partial def occurrences (c : Name) (e : Expr) : Nat :=
  match e with
  | .const n _ => if n == c then 1 else 0
  | .app f a => occurrences c f + occurrences c a
  | .lam _ t b _ | .forallE _ t b _ => occurrences c t + occurrences c b
  | .letE _ t v b _ => occurrences c t + occurrences c v + occurrences c b
  | .mdata _ b | .proj _ _ b => occurrences c b
  | _ => 0

/--
Whether each reference to a delayed highlight in the document of {name}`st` has an entry of its own
in the reconstruction data, so that the names of the delayed highlights are distinct, and there is
at least one.
-/
def namesDistinct (st : IncrementalState) : Bool := Id.run do
  let some values := docValue st | return false
  let some data := reconstruction st | return false
  let .ok (.obj entries) := data.getObjVal? "delayedHighlights" | return false
  let refs := values.foldl (init := 0) fun n (_, e) =>
    n + occurrences ``Doc.reconstructDelayedHighlight e
  return refs > 0 && refs == entries.size

/--
A document with delayed highlights in a paragraph, `lean` blocks, list items and a directive whose
children are elaborated code blocks first. The parameters change the text of single places.
-/
def sample (intro := "Oaks") (code := "1") (item := "one") (between := "x\n\n") (para := "Moss")
    (last := "Ferns") : String :=
  docs s!"{intro} \{lean}`1 + 1` and \{lean}`2 + 2`.\n\n\
    ```lean\ndef a := {code}\n```\n\n\
    * Item \{lean}`a` {item}.\n\n* Item \{lean}`a + 1` two.\n\n\
    :::codeFirst\nLichen \{lean}`a`.{between}{para} \{lean}`a + 2`.\n\n```lean\ndef b := a\n```\n:::\n\n\
    \{docstring List.map}\n\n\
    {last} \{lean}`b`.\n"

/--
Whether after the edit from {name}`old` to {name}`new` the document's value, with its
reconstruction data, and its messages equal those of a fresh elaboration, and the names of its
delayed highlights are distinct.
-/
def editSameAsFresh (old new : String) : CommandElabM Bool := do
  let (_, after, st) ← elabEdit old new
  let fresh ← elabInput new none
  waitForAll (toSnapshotTree fresh.initialSnap)
  return (← sameAsFresh new after st) && reconstruction st == reconstruction fresh &&
    (reconstruction st).isSome && namesDistinct st

/-
After an edit before, in or after a `lean` block, in a list item or in a directive, the document's
value and reconstruction data equal those of a fresh elaboration, and the names of its delayed
highlights are distinct. In the directive, the code block is elaborated first, and merging or
splitting the paragraphs before it with an edit of the same length leaves it reused at the same
place with another index among the directive's children.
-/
/--
info: before a lean block: true
in a lean block: true
after a lean block: true
in a list item: true
in a directive: true
merging the paragraphs before a code block elaborated first: true
splitting them: true
-/
#test_msgs in
run_cmd do
  let edits := [
    ("before a lean block", sample, sample (intro := "Elms")),
    ("in a lean block", sample, sample (code := "2")),
    ("after a lean block", sample, sample (last := "Reeds")),
    ("in a list item", sample, sample (item := "uno")),
    ("in a directive", sample, sample (para := "Mold")),
    ("merging the paragraphs before a code block elaborated first",
      sample, sample (between := "\nx\n")),
    ("splitting them", sample (between := "\nx\n"), sample)]
  let results ← edits.mapM fun (label, old, new) => return s!"{label}: {← editSameAsFresh old new}"
  logInfo ("\n".intercalate results)

/--
A document with a directive of 70 paragraphs, each with a delayed highlight, whose first 64 are a
chunk. The paragraph {name}`edited` begins with {name}`word`.
-/
def chunked (edited : Nat) (word : String) : String :=
  let paragraph (i : Nat) := s!"{if i == edited then word else "Moss"} \{lean}`{i} + 1` grows.\n\n"
  docs s!":::codeFirst\n{String.join ((List.range 70).map paragraph)}:::\n"

/-
After an edit in a directive whose children are in a chunk, the document's value and reconstruction
data equal those of a fresh elaboration, and the names of its delayed highlights are distinct. The
edit is in the chunk's first child, in its last child, or in a child after it.
-/
/--
info: in the first child of the chunk: true
in the last child of the chunk: true
after the chunk: true
-/
#test_msgs in
run_cmd do
  let edits := [("in the first child of the chunk", 0), ("in the last child of the chunk", 63),
    ("after the chunk", 66)]
  let results ← edits.mapM fun (label, i) => do
    return s!"{label}: {← editSameAsFresh (chunked i "Moss") (chunked i "Mold")}"
  logInfo ("\n".intercalate results)

/-- The state of {name}`wholeFirst`, which doesn't change. -/
structure WholeState where
deriving TypeName

/-- Priority 0 for a paragraph whose text begins with {lit}`Whole`. -/
def selectWhole : Incremental.ContentView → CallbackM (Option Nat)
  | .block (.para v) => do
    let some first := v.content[0]? | return none
    return if (inlinesToString (← CallbackM.getEnv) #[first.raw]).startsWith "Whole" then some 0 else none
  | _ => return none

/-- The term of the paragraph {name}`v`, a piece of a {name}`wholeFirst`. -/
def elabWhole : Incremental.ContentView → StateT WholeState DocElabM Term
  | .block (.para v) => do
    let inlines : Array Term ← v.content.mapM (liftM <| elabInline ·)
    ``(Verso.Doc.Block.para #[$inlines,*])
  | _ => throwUnsupportedSyntax

/--
A directive with extraction that elaborates its paragraphs that begin with {lit}`Whole` before its
other blocks, and whose value is its blocks.
-/
@[directive]
def wholeFirst : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.extractThen contents selectWhole ({} : WholeState) (fun _ => elabWhole)
      fun _ blocks => return Incremental.elabChildrenThen blocks concat

/--
A document with a {name}`wholeFirst` directive whose pieces and other paragraphs have delayed
highlights. The parameters change the text of single places.
-/
def extracting (piece := "oaks") (para := "Moss") : String :=
  docs s!":::wholeFirst\nMoss \{lean}`1 + 1` grows.\n\nWhole \{lean}`2 + 2` {piece}.\n\n\
    {para} \{lean}`3 + 3` grows.\n\nWhole \{lean}`4 + 4` elms.\n:::\n\n\
    Ferns \{lean}`5 + 5`.\n"

/-
After an edit in a directive with extraction, in a piece or in a block of its body, the document's
value and reconstruction data equal those of a fresh elaboration, and the names of its delayed
highlights are distinct.
-/
/--
info: in a piece: true
in the body: true
-/
#test_msgs in
run_cmd do
  let edits := [("in a piece", extracting, extracting (piece := "elms")),
    ("in the body", extracting, extracting (para := "Mold"))]
  let results ← edits.mapM fun (label, old, new) => return s!"{label}: {← editSameAsFresh old new}"
  logInfo ("\n".intercalate results)

/-! # The Order in Which Highlighting Finishes -/

/-- A type whose highlighting {name}`delabLate` delays. -/
def Late (_ : Nat) : Type := Nat

/-- A constant of type {lean}`Late n`, whose highlighting prints its type. -/
def late (n : Nat) : Late n := (0 : Nat)

open PrettyPrinter.Delaborator in
/--
Waits half a second when the number of the {name}`Late` type is {name}`lateOne`, records the number
in {name}`lateFinished`, and leaves the printing to the other delaborators.
-/
@[delab app.Verso.Tests.Incremental.HighlightNames.Late]
def delabLate : Delab := do
  let some n := (← SubExpr.getExpr).getAppArgs[0]?.bind (·.nat?) | failure
  if n == (← lateOne.get) then IO.sleep 500
  lateFinished.modify (·.push n)
  failure

/-- A document with two `lean` blocks, which highlight {lean}`late 1` and {lean}`late 2`. -/
def lateDoc : String :=
  docs "```lean\nexample := Verso.Tests.Incremental.HighlightNames.late 1\n```\n\n\
    Moss {lean}`1`.\n\n\
    ```lean\nexample := Verso.Tests.Incremental.HighlightNames.late 2\n```\n"

/-
The document's value and reconstruction data don't depend on the order in which the highlighting of
its `lean` blocks finishes.
-/
/--
info: finished first: [2, 1]
same value and reconstruction data: true
-/
#test_msgs in
run_cmd do
  let run (slow : Nat) := do
    lateOne.set slow
    lateFinished.set #[]
    let st ← elabInput lateDoc none
    waitForAll (toSnapshotTree st.initialSnap)
    return ((← lateFinished.get)[0]?, docValue st, reconstruction st)
  let (first₁, value₁, data₁) ← run 1
  let (first₂, value₂, data₂) ← run 2
  lateOne.set 0
  logInfo m!"finished first: {[first₁, first₂].filterMap id}\n\
    same value and reconstruction data: \
    {value₁ == value₂ && data₁ == data₂ && value₁.isSome && data₁.isSome}"

/-! # Containers in a Directive That Isn't Incremental -/

/-- A directive whose value is its blocks, which it elaborates one after the other. -/
@[directive]
def elaboratesBlocksInOrder : DirectiveExpanderOf Unit
  | (), blocks => do
    let body ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.concat #[$body,*])

/--
Two block quotes and two lists in {name}`elaboratesBlocksInOrder`, separated by paragraphs whose
text is {name}`word`, each with a delayed highlight.
-/
def containersInOrder (word := "Moss") : String :=
  docs s!":::elaboratesBlocksInOrder\n> Oaks \{lean}`111`\n\n{word}\n\n> Elms \{lean}`222`\n\n\
    {word}\n\n* Ash \{lean}`333`\n\n{word}\n\n* Fir \{lean}`444`\n:::\n\n"

/-
The delayed highlights in two block quotes and in two lists in a directive that isn't incremental
have distinct names, and each highlight's code is in the reconstruction data, in a fresh elaboration
and after an edit.
-/
/--
info: fresh: names distinct: true, every highlight present: true
after an edit, same as fresh: true
-/
#test_msgs in
run_cmd do
  let st ← elabInput containersInOrder none
  waitForAll (toSnapshotTree st.initialSnap)
  let data := (reconstruction st).map (·.compress) |>.getD ""
  let present := ["111", "222", "333", "444"].all (data.contains ·)
  logInfo m!"fresh: names distinct: {namesDistinct st}, every highlight present: {present}\n\
    after an edit, same as fresh: \
    {← editSameAsFresh containersInOrder (containersInOrder (word := "Mold"))}"
