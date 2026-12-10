/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Run
public import VersoGen.Fuzz.Oracle
public import VersoGen.Edit.Shrink
import VersoGen.Doc.Zipper.Lemmas

set_option doc.verso true

/-!
Shrinks a failing fuzz run to a smaller one that fails in the same way. Each edit is recorded by
node IDs, so that it still applies after a shrink step changes the base surface document or the
other edits.
-/

namespace VersoGen.Fuzz

open Lean Plausible

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Edit VersoGen.Genre VersoGen.TextEdit

/-! # Targeted Edits -/

/--
A targeted edit: an edit of an edit script with its target node's ID and the node IDs indexed by
the edit.
-/
public structure TargetedEdit where
  target : NodeId
  /-- The node IDs indexed by the edit, in the surface document before the edit. -/
  indexed : Array NodeId
  edit : Edit NodeId
  split : SplitStrategy
  splitSeed : Nat
  permuteSeed? : Option Nat
deriving Repr, Inhabited

/-- A targeted script: a base surface document with targeted edits. -/
public structure TargetedScript where
  base : Part NodeId
  edits : Array TargetedEdit
deriving Repr, Inhabited

/--
The node IDs of the inlines of a paragraph, a footnote definition or a description list item's
term, or of the lines of a code block.
-/
def contentIds : Node NodeId → Array NodeId
  | .block (.para _ c) | .block (.footnoteDef _ _ c) => c.map (·.id)
  | .descItem i => i.term.map (·.id)
  | .block (.code (lines := lines) ..) => lines.map (·.id)
  | _ => #[]

/-- The node IDs indexed by an edit, with the zipper {name}`z` at the edit's target node. -/
def indexedIds (z : Zipper NodeId) : Edit NodeId → Array NodeId
  | .sibling _ => (z.up?.map (·.focus.children.map (·.id))).getD #[]
  | .contents _ => z.focus.children.map (·.id)
  | .inlines _ | .code _ | .reference _ => contentIds z.focus
  | _ => #[]

/--
A node ID that occurs more than once among the node IDs of an edit script's base surface document
and of its edits, if there is one.
-/
def duplicateId? (s : EditScript NodeId) : Option NodeId :=
  let ids := do
    discard <| s.base.mapIdsM check
    discard <| s.edits.mapM fun (e : ScriptEdit NodeId) => e.edit.mapIdsM check
  match ids.run' {} with
  | .error i => some i
  | .ok _ => none
where
  check (i : NodeId) : StateT (Std.HashSet NodeId) (Except NodeId) Unit := do
    if (← get).contains i then throw i
    modify (·.insert i)

/--
The targeted script of an edit script. It is an error when a node ID occurs twice, or when an edit's
target node is missing, the edit can't be applied, or it leaves the concretized text unchanged.
-/
public def TargetedScript.ofScript (p : GenreProfile) (s : EditScript NodeId) :
    Except String TargetedScript := do
  if let some i := duplicateId? s then
    throw s!"the node ID {i} occurs more than once among the node IDs of the base surface \
      document and the edits"
  let mut z := Zipper.start s.base
  let mut out := #[]
  for e in s.edits, k in 0...s.edits.size do
    let some z' := z.nextN e.steps
      | throw s!"edit {k}: the traversal ends before step {e.steps}"
    let some z'' := applyEdit p e.edit z'
      | throw s!"edit {k} can't be applied: {repr e.edit}"
    if concretizeDocument p z''.root == concretizeDocument p z'.root then
      throw s!"edit {k} leaves the concretized text unchanged"
    out := out.push {
      target := z'.focus.id, indexed := indexedIds z' e.edit, edit := e.edit, split := e.split,
      splitSeed := e.splitSeed, permuteSeed? := e.permuteSeed?
    }
    z := z''
  return { base := s.base, edits := out }

/-- The node IDs indexed by an edit when it was recorded and when it is rebuilt. -/
structure Remap where
  /-- The node IDs recorded in the targeted edit. -/
  old : Array NodeId
  /-- The node IDs of the same kind at the target node, after the earlier rebuilt edits. -/
  cur : Array NodeId

namespace Remap

/-- The current index of the node ID at the old index {name}`i`, if the node ID remains. -/
def elem (r : Remap) (i : Nat) : Option Nat := r.old[i]? >>= (r.cur.idxOf? ·)

/--
The current index of an insertion at the old index {name}`i`: before the first remaining node ID
from {name}`i` on, or else after the last remaining one before it.
-/
def pos (r : Remap) (i : Nat) : Nat :=
  match (r.old.extract i).findSome? (r.cur.idxOf? ·) with
  | some j => j
  | none =>
    match (r.old.extract 0 i).reverse.findSome? (r.cur.idxOf? ·) with
    | some j => j + 1
    | none => Nat.min i r.cur.size

/--
The current range of the remaining node IDs at the old indices from {name}`start` up to
{name}`stop`, or {name}`none` when none remains or they aren't adjacent and in order.
-/
def range (r : Remap) (start stop : Nat) : Option (Nat × Nat) := do
  let js := (r.old.extract start stop).filterMap (r.cur.idxOf? ·)
  let first ← js[0]?
  guard (js == Array.range' first js.size)
  some (first, first + js.size)

end Remap

/-- Recomputes the indices of a sibling edit, if they can be recomputed. -/
def remapSibling (r : Remap) (oldFocus newFocus : Nat) (e : SiblingEdit NodeId) :
    Option (SiblingEdit NodeId) := do
  let rel (j : Nat) : Option Nat := if j < newFocus then none else some (j - newFocus)
  match e with
  | .insert i c => (.insert · c) <$> rel (r.pos (oldFocus + i))
  | .delete i => .delete <$> (rel (← r.elem (oldFocus + i)))
  | .wrap start stop k =>
    let (s, t) ← r.range (oldFocus + start) (oldFocus + stop)
    some (.wrap (← rel s) (← rel t) k)
  | .deparent i => .deparent <$> rel (← r.elem (oldFocus + i))
  | .reparent i =>
    let j ← r.elem (oldFocus + i)
    let j' ← r.elem (oldFocus + i + 1)
    guard (j' == j + 1)
    .reparent <$> rel j

/-- Recomputes the indices of an edit of inlines or lines, or of a reference edit. -/
def remapContent (r : Remap) : Edit NodeId → Option (Edit NodeId)
  | .inlines e =>
    .inlines <$> match e with
      | .editText i start count text => (.editText · start count text) <$> r.elem i
      | .insertInline i inl => some (.insertInline (r.pos i) inl)
      | .removeInline i => .removeInline <$> r.elem i
      | .wrapInlines start stop w => (fun (s, t) => .wrapInlines s t w) <$> r.range start stop
      | .unwrapInline i => .unwrapInline <$> r.elem i
  | .code le =>
    if le.count == 0 then some (.code { le with start := r.pos le.start })
    else (fun (s, t) => .code { le with start := s, count := t - s }) <$>
      r.range le.start (le.start + le.count)
  | .reference e => some (.reference { e with index := r.pos e.index })
  | e => some e

/--
Moves forward in document order until the focus has the node ID {name}`target`, counting the
steps from {name}`steps`. The result is {name}`none` when the traversal ends first.
-/
def findTarget (target : NodeId) (z : Zipper NodeId) (steps : Nat := 0) :
    Option (Nat × Zipper NodeId) :=
  if z.focus.id == target then some (steps, z)
  else
    match h : z.next? with
    | some z' => findTarget target z' (steps + 1)
    | none => none
termination_by z.rest.length
decreasing_by
  obtain ⟨pre, hpre⟩ := Zipper.exists_rest_eq_of_next?_eq_some h
  grind [List.length_append, List.length_cons]

/--
Recomputes the indices of the targeted edit {name}`e` with {name}`z1` at its target node, or gives
{name}`none` when they can't be recomputed.
-/
def rebuiltEdit (e : TargetedEdit) (z1 : Zipper NodeId) : Option (Edit NodeId) :=
  let r : Remap := { old := e.indexed, cur := indexedIds z1 e.edit }
  match e.edit with
  | .sibling se => do
    let oldFocus ← e.indexed.idxOf? e.target
    .sibling <$> remapSibling r oldFocus z1.indexInParent se
  | .contents se => .contents <$> remapSibling r 0 0 se
  | edit => remapContent r edit

/--
Rebuilds the edits of a targeted script for its base surface document. An edit is left out when its
target node isn't found, its indices can't be recomputed, it can't be applied, or it leaves the text
unchanged.
-/
public def TargetedScript.toEdits (p : GenreProfile) (a : TargetedScript) :
    Array (ScriptEdit NodeId) := Id.run do
  let mut z := Zipper.start a.base
  let mut out := #[]
  for e in a.edits do
    let some (steps, z1) := findTarget e.target z | continue
    let some edit := rebuiltEdit e z1 | continue
    let some z2 := applyEdit p edit z1 | continue
    if concretizeDocument p z2.root == concretizeDocument p z1.root then continue
    z := z2
    out := out.push {
      steps, edit, split := e.split, splitSeed := e.splitSeed, permuteSeed? := e.permuteSeed?
    }
  return out

/-! # Shrink Strategies -/

/-- A candidate for a shrink step: a targeted script and a delay, with the step's description. -/
public structure Candidate where
  description : String
  script : TargetedScript
  delay : Delay
deriving Inhabited

/--
The edit sequence at which a fuzz run fails, counted from 1, or 0 for a failure before the first.
-/
public structure FailingSequence where
  number : Nat
deriving BEq, Repr, Inhabited

/--
A shrink strategy, which gives candidates from a fuzz run's targeted script, delay and failing
sequence.
-/
abbrev ShrinkStrategy := TargetedScript → Delay → FailingSequence → Array Candidate

/--
The paths of child indices of a surface document's nodes other than the root part, in preorder.
-/
def nodePaths (n : Node NodeId) : Array (List Nat) :=
  n.children.zipIdx.attach.flatMap fun ⟨(c, i), _⟩ => #[[i]] ++ (nodePaths c).map (i :: ·)
termination_by n
decreasing_by exact Node.sizeOf_lt_of_mem_zipIdx_children ‹_›

/--
The candidate in which a sibling edit is applied to the base node at {name}`path`, with the
description {name}`description`.
-/
def siblingStep (a : TargetedScript) (delay : Delay) (path : List Nat) (description : String)
    (e : SiblingEdit NodeId) : Option Candidate := do
  let z ← Zipper.goto a.base path
  let z' ← Edit.apply (.sibling e) z
  some { description, script := { a with base := z'.root }, delay }

/--
The base surface document without {name}`count` of the children of the node at {name}`path`, from
the child {name}`start` on, if they can be removed.
-/
def removeChildren (base : Part NodeId) (path : List Nat) (start : Nat) :
    (count : Nat) → Option (Part NodeId)
  | 0 => some base
  | count + 1 => do
    let z ← Zipper.goto base (path ++ [start])
    removeChildren (← Edit.apply (.sibling (.delete 0)) z).root path start count

/-- The number of children from which a node's children are removed by halves. -/
def halvingThreshold : Nat := 4

/--
A run of children from {name}`start` on, as a range to remove and its two halves when it has at
least two children.
-/
def runAndHalves (start count : Nat) : Array (Nat × Nat) :=
  if count = 0 then #[]
  else if count = 1 then #[(start, 1)]
  else #[(start, count), (start, count / 2), (start + count / 2, count - count / 2)]

/--
The ranges of children, as starts and counts, that the shrinker removes from a node with
the children {name}`children`. The children that contain a node ID in {name}`kept` stay. The runs of
children before the first and after the last child that stays are removed, as are their halves.
Without children that stay, the two halves of the children are removed.
-/
def halvingRanges (children : Array (Node NodeId)) (kept : Array NodeId) : Array (Nat × Nat) :=
  let staying := (children.zipIdx.filter fun (c, _) => c.ids.any kept.contains).map (·.2)
  match staying.toList with
  | [] => #[(0, children.size / 2), (children.size / 2, children.size - children.size / 2)]
  | first :: rest =>
    let last := (first :: rest).getLast (List.cons_ne_nil _ _)
    runAndHalves 0 first ++ runAndHalves (last + 1) (children.size - (last + 1))

/--
The nodes below the node {name}`n`, each with its path of child indices from {name}`n`, in
preorder.
-/
def nodesWithPaths (n : Node NodeId) : Array (List Nat × Node NodeId) :=
  n.children.zipIdx.attach.flatMap fun ⟨(c, i), _⟩ =>
    #[([i], c)] ++ (nodesWithPaths c).map fun (path, d) => (i :: path, d)
termination_by n
decreasing_by exact Node.sizeOf_lt_of_mem_zipIdx_children ‹_›

/--
Candidates in which runs of children of a base node are removed with the nodes in them, for each
node with at least {name}`halvingThreshold` children. The children that contain the target node or
the nodes indexed by one of the edits stay, so that the edits apply as before.
-/
def removeHalves (a : TargetedScript) (delay : Delay) (_ : FailingSequence) : Array Candidate :=
  let kept := a.edits.flatMap fun e => e.indexed.push e.target
  (#[([], Node.part a.base)] ++ nodesWithPaths (.part a.base)).flatMap
    fun ((path, n) : List Nat × Node NodeId) =>
    if n.children.size < halvingThreshold then #[] else
    (halvingRanges n.children kept).filterMap fun (start, count) =>
      (removeChildren a.base path start count).map fun base =>
        { description := s!"remove the children {start}...{start + count} of the base node at \
            {path}",
          script := { a with base }, delay }

/-- Candidates in which a base node is removed with the nodes in it. -/
def removeSubtrees (a : TargetedScript) (delay : Delay) (_ : FailingSequence) : Array Candidate :=
  (nodePaths (.part a.base)).filterMap fun path =>
    siblingStep a delay path s!"remove the base node at {path}" (.delete 0)

/-- Candidates in which a base node is replaced with its children. -/
def hoistContainers (a : TargetedScript) (delay : Delay) (_ : FailingSequence) :
    Array Candidate :=
  (nodePaths (.part a.base)).filterMap fun path =>
    siblingStep a delay path s!"replace the base node at {path} with its children" (.deparent 0)

/-- The candidate in which the base node at {name}`path` is replaced with {name}`n`. -/
def replaceStep (a : TargetedScript) (delay : Delay) (path : List Nat) (description : String)
    (n : Node NodeId) : Option Candidate := do
  let z ← Zipper.goto a.base path
  let z' ← z.replaceFocus? n
  some { description, script := { a with base := z'.root }, delay }

/-- Candidates in which the inlines of the base node at {name}`path` are made smaller. -/
def simplifyInlines (a : TargetedScript) (delay : Delay) (path : List Nat) (what : String)
    (content : Array (Inline NodeId)) (make : Array (Inline NodeId) → Node NodeId) :
    Array Candidate :=
  (if content.size > 1 then
    (Array.range content.size).filterMap fun j =>
      replaceStep a delay path s!"remove inline {j} of the {what} at {path}"
        (make (content.eraseIdxIfInBounds j))
  else #[]) ++
  content.zipIdx.flatMap fun (inl, j) =>
    let smaller := (shrinkInline inl).toArray.filterMap fun s =>
      replaceStep a delay path s!"make inline {j} of the {what} at {path} smaller"
        (make (content.set! j s))
    let shorter := match inl with
      | .text id s =>
        let ws := (s.split ' ').toArray
        if h : ws.size < 2 then #[]
        else
          -- The text up to the end of the last word of the first half
          let last := ws[ws.size / 2 - 1]
          let short := (last.str.sliceTo last.endExclusive).copy
          (replaceStep a delay path s!"shorten inline {j} of the {what} at {path}"
            (make (content.set! j (.text id short)))).toArray
      | _ => #[]
    smaller ++ shorter

/-- Candidates in which a base node's own contents are made smaller. -/
def simplifyNodes (a : TargetedScript) (delay : Delay) (_ : FailingSequence) : Array Candidate :=
  (#[[]] ++ nodePaths (.part a.base)).flatMap fun path =>
    match (Zipper.goto a.base path).map Zipper.focus with
    | some (.block (.para id c)) =>
      simplifyInlines a delay path "paragraph" c (.block <| .para id ·)
    | some (.block (.footnoteDef id label c)) =>
      simplifyInlines a delay path "footnote definition" c (.block <| .footnoteDef id label ·)
    | some (.block (.code id name args lines)) =>
      if lines.size > 1 then
        (Array.range lines.size).filterMap fun j =>
          replaceStep a delay path s!"remove line {j} of the code block at {path}"
            (.block (.code id name args (lines.eraseIdxIfInBounds j)))
      else #[]
    | some (.part part) =>
      (part.metadata.filterMap fun ((f, _) : String × String) =>
        replaceStep a delay path s!"remove the metadata field {f} of the part at {path}"
          (.part { part with metadata := part.metadata.filter (·.1 != f) })) ++
      (let ws := (part.title.split ' ').toArray
       if h : ws.size ≥ 2 then
         (replaceStep a delay path s!"shorten the title of the part at {path}"
           (.part { part with title := ws[0].copy })).toArray
       else #[])
    | _ => #[]

/-- Candidates in which runs of edits are removed, the longest runs first. -/
def removeEdits (a : TargetedScript) (delay : Delay) (_ : FailingSequence) : Array Candidate :=
    Id.run do
  let n := a.edits.size
  let mut out := #[]
  let mut size := n
  while size > 0 do
    let mut start := 0
    while start < n do
      let stop := Nat.min n (start + size)
      out := out.push {
        description := if size == 1 then s!"remove edit {start}"
          else s!"remove edits {start} to {stop - 1}"
        script := { a with edits := replaceRange a.edits start stop #[] }, delay
      }
      start := start + size
    size := size / 2
  return out

/-- Candidates in which an edit's own content is made smaller by its {name}`Shrinkable` instance. -/
def shrinkEdits (a : TargetedScript) (delay : Delay) (_ : FailingSequence) : Array Candidate :=
  a.edits.zipIdx.flatMap fun (e, i) =>
    (Shrinkable.shrink e.edit).toArray.map fun edit =>
      { description := s!"make edit {i} smaller", delay,
        script := { a with edits := a.edits.set! i { e with edit } } }

/-- Candidates in which edits are split into whole hunks and their replacements aren't reordered. -/
def simplifySending (a : TargetedScript) (delay : Delay) (_ : FailingSequence) :
    Array Candidate :=
  let plain (e : TargetedEdit) := { e with split := .wholeHunks, permuteSeed? := none }
  let others := a.edits.zipIdx.filter fun (e, _) => e.split != .wholeHunks || e.permuteSeed?.isSome
  let all := if others.size > 1 then
      #[{ description := "send every edit as whole hunks, in order", delay,
          script := { a with edits := a.edits.map plain } }]
    else #[]
  all ++ others.map fun (_, i) =>
    { description := s!"send edit {i} as whole hunks, in order", delay,
      script := { a with edits := a.edits.modify i plain } }

/--
The candidate that keeps as many edits as the failing sequence's number, when the targeted script
has more.
-/
def keepFirstEdits (a : TargetedScript) (delay : Delay) (failedAt : FailingSequence) :
    Array Candidate :=
  let n := failedAt.number
  if n < a.edits.size then
    #[{ description := s!"keep the first {n} edits", delay,
        script := { a with edits := a.edits.extract 0 n } }]
  else #[]

/--
The candidate whose delay is waiting for diagnostics, when the fuzz run's delay {name}`delay` isn't.
-/
def waitAfterEachEdit (a : TargetedScript) (delay : Delay) (_ : FailingSequence) :
    Array Candidate :=
  if delay != .waitForDiagnostics then
    #[{ description := "wait for diagnostics after each LSP edit", delay := .waitForDiagnostics,
        script := a }]
  else #[]

/-- The shrink strategies, in the order they are tried. -/
def strategies : List ShrinkStrategy := [
  keepFirstEdits, waitAfterEachEdit, removeEdits, removeHalves, removeSubtrees, hoistContainers,
  simplifyNodes,
  shrinkEdits, simplifySending
]

/-- The candidates of every shrink strategy, in the order of {name}`strategies`. -/
public def shrinkCandidates (a : TargetedScript) (delay : Delay) (failedAt : FailingSequence) :
    Array Candidate :=
  strategies.toArray.flatMap (· a delay failedAt)

/-! # Shrinking -/

/-- The smallest failing fuzz run found by shrinking, with an account of the search. -/
public structure ShrinkResult where
  run : Run
  /-- The edit sequence of its failure. -/
  failedAt : FailingSequence
  /-- The number of executed candidates. -/
  attempts : Nat := 0
  /-- The descriptions of the kept shrink steps. -/
  steps : Array String := #[]
  /-- Errors that ended shrinking before its first round. -/
  errors : Array String := #[]
  /-- Whether shrinking ended because {lit}`stop` gave true. -/
  cutShort : Bool := false
deriving Inhabited

/--
The fuzz run of a candidate, with its edits rebuilt by {name}`TargetedScript.toEdits`. It compares
intermediate states for a splitting strategy only if {name}`run` does, and for
{name}`SplitStrategy.typo` exactly when {name}`run` does.
-/
def Candidate.toRun (p : GenreProfile) (run : Run) (c : Candidate) : Run :=
  let edits := c.script.toEdits p
  let provenance := match run.script.provenance with
    | .shrunk o => .shrunk o
    | o => .shrunk o
  let script := { run.script with base := c.script.base, edits, provenance }
  let config :=
    if c.delay == .waitForDiagnostics && run.delay != .waitForDiagnostics &&
        run.config.intermediateStates == .all then
      { run.config with intermediateStates := .typo }
    else run.config
  { run with script, delay := c.delay, config }

/-- A key that identifies a fuzz run by its delay, configuration, base document and edits. -/
def Run.key (run : Run) : String :=
  (toJson (run.delay, run.config, run.script.base, run.script.edits)).compress

def firstLine (d : Server.TextDiagnostic) : String := (d.text.takeWhile (· != '\n')).copy

/--
Whether two diagnostics have the same severity, are both or neither silent, and have the same first
line of the message.
-/
def sameDiagnosticKind (d d' : Server.TextDiagnostic) : Bool :=
  d.kind == d'.kind && firstLine d == firstLine d'

/--
Whether two changes are of the same kind: the same LSP feature and, for diagnostics, the same
servers, severities and first lines of the messages. Two changes in the published diagnostics also
agree in where a diagnostic lacks a counterpart.
-/
def Change.sameKind : Change → Change → Bool
  | .diagnostic inc cold _, .diagnostic inc' cold' _ =>
    sameDiagnosticKind inc inc' && sameDiagnosticKind cold cold'
  | .onlyDiagnostic server d, .onlyDiagnostic server' d' =>
    server == server' && sameDiagnosticKind d d'
  | .shown server mismatch d, .shown server' mismatch' d' =>
    server == server' && mismatch == mismatch' && sameDiagnosticKind d d'
  | .symbols _, .symbols _ | .folding _, .folding _ | .hover .., .hover ..
  | .proofState .., .proofState ..
  | .definition .., .definition .. | .highlight .., .highlight .. | .tokens .., .tokens .. => true
  | _, _ => false

/--
Whether two failures count as the same while shrinking. Beyond the oracle, semantic failures agree
in whether they are at the end of an edit sequence and in the kind of their first change, stall
failures in whether they are at the end of an edit sequence, early request failures in the request's
method, liveness failures in the kind of step,
and crashes in whether a file worker exited, the server of that
worker, and whether the server had reported the header as processed.
-/
def Failure.sameAs : Failure → Failure → Bool
  | .semantic (atEnd := atEnd) (differences := ds) ..,
    .semantic (atEnd := atEnd') (differences := ds') .. =>
    atEnd == atEnd' &&
      match ds[0]?, ds'[0]? with
      | some d, some d' => d.change.sameKind d'.change
      | none, none => true
      | _, _ => false
  | .liveness (step := step) .., .liveness (step := step') .. => step.sameKind step'
  | .stall (atEnd := atEnd) .., .stall (atEnd := atEnd') .. => atEnd == atEnd'
  | .early (method := m) .., .early (method := m') .. => m == m'
  | .crash (server? := c?) .., .crash (server? := c'?) .. =>
    c?.map (fun c => (c.role, c.headerProcessed)) == c'?.map (fun c => (c.role, c.headerProcessed))
  | .reuse .., .reuse .. | .languageServer .., .languageServer .. => true
  | _, _ => false

/--
Executes a fuzz run with {name}`exec` and gives the edit sequence of its failure, if it fails in the
same way as {name}`failure` by {name}`Failure.sameAs`.
-/
public def sameFailure [Monad m] (failure : Failure) (exec : Run → m (Option Failure)) (run : Run) :
    m (Option FailingSequence) := do
  return (← exec run).filter (·.sameAs failure) |>.map fun f => { number := f.sequence }

/--
Shrinks the fuzz run {name}`run`, which fails at {name}`failedAt`.

{name}`stillFailsAt?` gives the failing sequence of a fuzz run that fails in the same way as
{name}`run`. Shrinking ends when no candidate fails, after {name}`maxAttempts` executed
candidates, or when {name}`stop` gives true.
-/
public def shrink [Monad m] (stillFailsAt? : Run → m (Option FailingSequence)) (run : Run)
    (failedAt : FailingSequence) (maxAttempts : Nat := 1000) (stop : m Bool := pure false) :
    m ShrinkResult := do
  let some p := profile? run.script.profile
    | return { run, failedAt, errors := #[s!"unknown genre profile '{run.script.profile}'"] }
  if let .error e := TargetedScript.ofScript p run.script then
    return { run, failedAt, errors := #[s!"the edits' target nodes can't be recorded: {e}"] }
  let mut result : ShrinkResult := { run, failedAt }
  let mut tried : Std.HashSet String := {}
  tried := tried.insert (Run.key result.run)
  let mut progress := true
  while progress && result.attempts < maxAttempts do
    progress := false
    for strategy in strategies do
      let mut kept := true
      while kept && result.attempts < maxAttempts do
        kept := false
        let a ← match TargetedScript.ofScript p result.run.script with
          | .ok a => pure a
          -- Unreachable: `TargetedScript.ofScript` succeeds for the fuzz run of every kept
          -- candidate (exists_ofScript_toRun).
          | .error e => panic! s!"the target nodes of a shrunk fuzz run can't be recorded: {e}"
        for c in strategy a result.run.delay result.failedAt do
          if result.attempts ≥ maxAttempts then break
          unless p.valid c.script.base do continue
          let run' := c.toRun p result.run
          let key := Run.key run'
          if tried.contains key then continue
          if ← stop then return { result with cutShort := true }
          tried := tried.insert key
          result := { result with attempts := result.attempts + 1 }
          if let some k ← stillFailsAt? run' then
            result := { result with
              run := run', failedAt := k, steps := result.steps.push c.description }
            kept := true
            progress := true
            break
  return result
