/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Basic
import VersoGen.Doc.Zipper.Lemmas

set_option doc.verso true

/-!
The edit pass, which both the edit generator and construction use. The pass goes over a surface
document once, in document order. At each node it may make an edit, and it may make another one
where that edit leaves the zipper. It then moves on to the next node. Each edit changes the text at
or after the first character that the previous edit changed.

The pass records each edit with the number of nodes that it moved forward since the previous edit,
so replaying the recorded edits needs no random choices. A theorem shows that replaying them gives
the surface document where the pass ends.
-/

namespace VersoGen.Edit

open VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre VersoGen.Random

open Lean

/-- An edit, with the place of its node relative to the previous edit. -/
public structure RecordedEdit (ι : Type) where
  /--
  The number of nodes that the traversal moves forward in document order, one
  {name}`Zipper.next?` at a time, to reach the node where the edit is made. The traversal starts at
  the node where the previous edit left the zipper, or at the root part for the first edit. Replay
  moves that many nodes forward and then makes the edit.
  -/
  steps : Nat
  edit : Edit ι
deriving ToJson, FromJson, BEq, Repr, Inhabited

/-- The result of an edit pass. -/
public structure PassResult (ι σ : Type) where
  /-- The zipper where the pass ends. -/
  zipper : Zipper ι
  /-- The edits made by the pass. -/
  edits : List (RecordedEdit ι)
  /-- The state of the pass's choices. -/
  state : σ
  /-- Whether the pass ran out of fuel before the end of the document. -/
  outOfFuel : Bool

/--
Continues an edit pass from the node after {name}`z` with {name}`pass`. Without a next node, the
pass ends at {name}`z`.
-/
def continuePass (pass : Zipper ι → Nat → String.Pos.Raw → σ → PassResult ι σ) (z : Zipper ι)
    (steps : Nat) (earliestAllowedChange : String.Pos.Raw) (s : σ) : PassResult ι σ :=
  match z.next? with
  | some z' => pass z' (steps + 1) earliestAllowedChange s
  | none => { zipper := z, edits := [], state := s, outOfFuel := false }

/--
Makes an edit pass from a zipper. The edits are chosen by {name}`choose`.

The pass is pure: its choices come from {name}`choose`, which gives the edit to try at a focus, if
any, and the next state of its choices. After an edit, the pass stays where the edit leaves the
zipper, and it may edit there again. Without an edit, it moves to the next node. {name}`steps` is
the number of nodes that it has moved forward since the previous edit, and
{name}`earliestAllowedChange` is what {name}`changeStart` gives for the surface documents before and
after the previous edit. The pass visits at most {name}`fuel` nodes, counting a node again after
each edit there. It returns the zipper where it ends and its edits, also when it runs out of fuel.
-/
public def editPassWith (changeStart : Part ι → Part ι → String.Pos.Raw)
    (choose : Zipper ι → String.Pos.Raw → σ → Option (Edit ι) × σ) :
    (fuel : Nat) → Zipper ι → (steps : Nat) → (earliestAllowedChange : String.Pos.Raw) → σ →
      PassResult ι σ
  | 0, z, _, _, s => { zipper := z, edits := [], state := s, outOfFuel := true }
  | fuel + 1, z, steps, earliestAllowedChange, s =>
    let (e?, s) := choose z earliestAllowedChange s
    match e?.bind fun e => (e.apply z).map (e, ·) with
    | some (e, z') =>
      let r := editPassWith changeStart choose fuel z' 0 (changeStart z.root z'.root) s
      { r with edits := ⟨steps, e⟩ :: r.edits }
    | none => continuePass (editPassWith changeStart choose fuel) z steps earliestAllowedChange s

/--
The fuel of a traversal of the surface document {name}`doc` and of the edit generator's pass on it:
ten times the document's nodes and 100 more node visits.
-/
public def visitLimit (doc : Part ι) : Nat := 10 * doc.nodeCount + 100

/--
The number of nodes at or after the focus in document order, each counted as many times as
{name}`GenreProfile.editWeight` says.
-/
def nodesAhead (p : GenreProfile) (z : Zipper ι) : Nat :=
  go (visitLimit z.root) z (p.editWeight z.focus)
where
  go : Nat → Zipper ι → Nat → Nat
    | 0, _, n => n
    | fuel + 1, z, n =>
      match z.next? with
      | some z' => go fuel z' (n + p.editWeight z'.focus)
      | none => n

/-- What the edit generator's pass still has to do. -/
structure Wanted where
  /--
  The number of edits still wanted. The pass makes at most this many more edits, and exactly as many
  unless the document runs out of nodes that take an edit.
  -/
  edits : Nat
  /-- The number of nodes that the pass still visits, the focus included, as counted by
  {name}`nodesAhead`. -/
  ahead : Nat
  /-- Whether the focus is where the previous edit left the zipper. -/
  afterEdit : Bool := false

/--
Chooses whether to edit the focus and the edit, for the edit generator's pass. The focus is chosen
with the probability of the edits still wanted times its edit weight divided by the nodes still
ahead, as counted in {name}`w`. The edit at a chosen focus is the one given by {name}`pickEdit`,
and a chosen focus without an edit that fits gets none. The node where an edit leaves the zipper
counts as visited.
-/
def chooseEdit (p : GenreProfile) (params : Params) (z : Zipper NodeId)
    (earliestAllowedChange : String.Pos.Raw) (w : Wanted) :
    LoremGen (Option (Edit NodeId) × Wanted) := do
  if w.afterEdit then return (none, { w with afterEdit := false })
  let weight := p.editWeight z.focus
  let moveOn := { w with ahead := w.ahead - weight }
  if w.edits == 0 then return (none, moveOn)
  let choice ← Plausible.Gen.choose Nat 0 (w.ahead - 1) (Nat.zero_le _)
  unless choice.val < w.edits * weight do return (none, moveOn)
  let some (e, z') ← pickEdit p params z earliestAllowedChange | return (none, moveOn)
  return (some e, {
    edits := w.edits - 1, ahead := nodesAhead p z' - p.editWeight z'.focus, afterEdit := true })

/--
The edit generator's pass, whose choices come from {name}`chooseEdit`. The state of its choices is
what the pass still has to do and the state of the generated text and of the random source.
-/
def editPass (p : GenreProfile) (params : Params) :
    (fuel : Nat) → Zipper NodeId → (steps : Nat) → (earliestAllowedChange : String.Pos.Raw) →
      Wanted × LoremState × StdGen → PassResult NodeId (Wanted × LoremState × StdGen) :=
  editPassWith (firstChange p) fun z earliestAllowedChange (w, s) =>
    match (chooseEdit p params z earliestAllowedChange w).runFrom s with
    | .ok ((e?, w'), s') => (e?, (w', s'))
    | .error _ => (none, (w, s))

/--
Generates edits of a surface document, giving the edited surface document, the edits, and the
number of node visits after which the edit pass ran out of fuel, or {name}`none` if it didn't. There
are at most {name}`edits` edits, and exactly {name}`edits` unless the document runs out of nodes that
take an edit.

The edits are in document order, and their places are spread uniformly over the document's nodes,
each counted as many times as {name}`GenreProfile.editWeight` says. The pass visits each node once
and edits it with the probability of the edits still wanted times its edit weight divided by the
nodes still ahead. After an edit, the nodes ahead are those of the edited document. A node
without an edit that fits leaves its edit to the nodes after it.
-/
public def generateEdits (p : GenreProfile) (params : Params) (edits : Nat)
    (doc : Part NodeId) : LoremGen (Part NodeId × List (RecordedEdit NodeId) × Option Nat) :=
  LoremGen.ofStateFn fun s =>
    let wanted : Wanted := { edits, ahead := nodesAhead p (.start doc) }
    let r := editPass p params (visitLimit doc) (.start doc) 0 0 (wanted, s)
    ((r.zipper.root, r.edits, if r.outOfFuel then some (visitLimit doc) else none), r.state.2)

/-- Replays recorded edits from a zipper, giving the zipper after the last edit. -/
def replayZipper : Zipper ι → List (RecordedEdit ι) → Option (Zipper ι)
  | z, [] => some z
  | z, ⟨steps, e⟩ :: es => do
    let z ← z.nextN steps
    let z ← e.apply z
    replayZipper z es

public def replayDoc (doc : Part ι) (es : List (RecordedEdit ι)) : Option (Part ι) :=
  (replayZipper (.start doc) es).map Zipper.root

/-! # Edits at Paths -/

/-- An edit at the node at a path of child indices from the root part. -/
public structure PathEdit (ι : Type) where
  path : List Nat
  edit : Edit ι
deriving ToJson, FromJson, BEq, Repr, Inhabited

public abbrev Unidentified.PathEdit := Edit.PathEdit Unit

@[match_pattern] public abbrev Unidentified.PathEdit.mk (path : List Nat)
    (edit : Unidentified.Edit) : Unidentified.PathEdit :=
  Edit.PathEdit.mk path edit

/--
Records edits at paths in document order, as the edit generator would. Each path refers to the
surface document as the previous edits left it and must be at or after the previous edit's node.
-/
public def recordAtPath [Repr ι] (p : GenreProfile) (doc : Part ι) (edits : List (PathEdit ι)) :
    Except String (List (RecordedEdit ι)) :=
  go (.start doc) edits []
where
  /--
  The number of nodes from {name}`z` to the node at {name}`path` in document order, added to the
  count so far, and the zipper at that node.
  -/
  stepsTo (z : Zipper ι) (path : List Nat) (n : Nat) : Option (Nat × Zipper ι) :=
    if z.indexPath == path then some (n, z)
    else
      match h : z.next? with
      | some z' => stepsTo z' path (n + 1)
      | none => none
  termination_by z.rest.length
  decreasing_by
    obtain ⟨pre, hpre⟩ := Zipper.exists_rest_eq_of_next?_eq_some h
    grind [List.length_append, List.length_cons]
  go (z : Zipper ι) :
      List (PathEdit ι) → List (RecordedEdit ι) → Except String (List (RecordedEdit ι))
    | [], acc => .ok acc.reverse
    | ⟨path, e⟩ :: rest, acc =>
      match stepsTo z path 0 with
      | none => .error s!"no node at {path} after the previous edit"
      | some (n, z) =>
        match applyEdit p e z with
        | none => .error s!"the edit at {path} doesn't apply: {repr e}"
        | some z => go z rest (⟨n, e⟩ :: acc)
