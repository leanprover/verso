/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Meta.Basic
import Lean.Meta.Closure
import Lean.Meta.Transform
import Verso.Doc

set_option doc.verso true

/-!
Lean's compiler translates the body of a definition into LCNF, a sequence of {lit}`let`s with
roughly one for each function application and literal. The compiler's passes over LCNF recurse once
for each {lit}`let`, so a block or a document with a very large array exceeds the maximum recursion
depth. Before such a definition is compiled, {lit}`chunkLargeArrays` moves each large array literal
into auxiliary definitions, called chunks, and replaces it with their concatenation. An array is
large when its compiled size, an estimate of the number of {lit}`let`s in the LCNF that Lean's
compiler produces for it, reaches {lit}`chunkThreshold`. A chunk is a function of the local
variables that its elements use.
-/

namespace Verso.Doc.Elab.Chunks

open Lean Meta

initialize registerTraceClass `Elab.Verso.chunks

/--
The compiled size from which an array literal is chunked.

Lean's compiler fails on a definition whose LCNF has about 8000 {lit}`let`s, and the LCNF of a term
has between 1 and 1.5 {lit}`let`s for each unit of compiled size. The threshold is about a quarter
of the size at which the compiler fails.
-/
public def chunkThreshold : Nat := 1400

/--
The compiled size from which the array of a chunk of 64 children of a block, or of 64 top-level
blocks of a part, is chunked again. It is three times {name}`chunkThreshold`.
-/
public def definitionBodyThreshold : Nat := 3 * chunkThreshold

/--
Checks whether {name}`type` is a type of document content: blocks, inlines, list items or
description list items, of Verso's types or Lean's.
-/
public def isContentType (type : Expr) : Bool :=
  match type.getAppFn with
  | .const ``Verso.Doc.Block _ | .const ``Lean.Doc.Block _
  | .const ``Verso.Doc.Inline _ | .const ``Lean.Doc.Inline _
  | .const ``Lean.Doc.ListItem _ | .const ``Lean.Doc.DescItem _ => true
  | _ => false

/--
Checks whether {name}`type` is an element type of the arrays that are chunked in the body of the
definition of a document.

These are blocks, parts, link definitions (pairs of strings) and footnote definitions (pairs of a
label and a function from a {name}`Verso.Doc.DocReconstruction`).
-/
public def isDocumentElementType (type : Expr) : Bool :=
  match type.getAppFn, type.getAppArgs with
  | .const ``Verso.Doc.Block _, _ | .const ``Verso.Doc.Part _, _ => true
  -- Link definitions are stored as arrays of pairs of strings
  | .const ``Prod _, #[.const ``String _, .const ``String _] => true
  | .const ``Prod _, #[.const ``String _, .forallE _ reconst _ _] =>
    reconst.isAppOf ``Verso.Doc.DocReconstruction
  | _, _ => false

structure State where
  /-- The compiled size of each term that has been measured. -/
  sizes : Std.HashMap Expr Nat := {}
  /--
  The closed subterms that have been counted in the compiled size of a term that contains them.
  -/
  counted : Std.HashSet Expr := {}
  /-- The number of chunks that have been added. -/
  chunks : Nat := 0
  /-- Whether each term that has been checked contains an array that is a candidate for chunking. -/
  hasCandidate : Std.HashMap Expr Bool := {}

abbrev ChunkM := StateRefT State MetaM

mutual

/--
Computes the _compiled size_ of {name}`e`, which is an estimate of the number of {lit}`let`s in the
LCNF that the compiler produces for {name}`e`.

Types, variables and the arguments for a constant's implicit and instance-implicit parameters count
zero. A closed subterm counts only the first time that it is measured.
-/
partial def compiledSize (e : Expr) : ChunkM Nat := do
  if let some size := (← get).sizes[e]? then return size
  let size ← match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let explicit ← if f.isConst then
          pure <| (← getFunInfoNArgs f args.size).paramInfo.map (·.isExplicit)
        else pure #[]
      let mut size := 1 + (← subtermSize f)
      for h : i in [0:args.size] do
        -- Every argument counts when the head isn't a constant, and so does every argument beyond
        -- the head's parameters.
        if explicit[i]?.getD true then size := size + (← subtermSize args[i])
      pure size
    | .lam _ _ b _ | .mdata _ b => subtermSize b
    | .letE _ _ v b _ => pure (1 + (← subtermSize v) + (← subtermSize b))
    | .proj _ _ b => pure (1 + (← subtermSize b))
    | .lit _ | .const .. => pure 1
    | .fvar _ | .bvar _ | .mvar _ | .sort _ | .forallE .. => pure 0
  modify fun st => { st with sizes := st.sizes.insert e size }
  return size

/--
The compiled size of {name}`e` as a subterm of a larger term, which is 0 for a closed subterm that
has been counted before.
-/
partial def subtermSize (e : Expr) : ChunkM Nat := do
  if e.hasFVar || e.hasLooseBVars then return ← compiledSize e
  if (← get).counted.contains e then return 0
  modify fun st => { st with counted := st.counted.insert e }
  compiledSize e

end

/--
The elements of {name}`l`, in order, if {name}`l` is the elaboration of a list literal.

Lean elaborates a long list literal to a tree of {lit}`let`s. The value of each {lit}`let` is the
rest of the list. Its body is a list of the first elements, which ends in the variable that the
{lit}`let` binds.
-/
def listElements? (l : Expr) : Option (Array Expr) := go none l #[]
where
  /--
  Pushes the elements of {name}`l`, which ends in the bound variable {name}`restVar?` if given, and
  in {name}`List.nil` otherwise.
  -/
  go (restVar? : Option Nat) (l : Expr) (acc : Array Expr) : Option (Array Expr) :=
    match l with
    | .app (.app (.app (.const ``List.cons _) _) h) t =>
      if h.hasLooseBVars then none else go restVar? t (acc.push h)
    | .app (.const ``List.nil _) _ => if restVar?.isNone then some acc else none
    | .bvar i => if restVar? == some i then some acc else none
    | .letE _ _ v b _ => do go restVar? v (← go (some 0) b acc)
    | _ => none

/--
Splits {name}`elements`, each paired with its compiled size, into groups of consecutive elements.

A group's compiled size is below {name}`threshold`, unless the group consists of a single element.
-/
def group (threshold : Nat) (elements : Array (Expr × Nat)) : Array (Array Expr) := Id.run do
  let mut out := #[]
  let mut current := #[]
  let mut currentSize := 0
  for (e, size) in elements do
    if !current.isEmpty && currentSize + size + 1 ≥ threshold then
      out := out.push current
      current := #[]
      currentSize := 0
    current := current.push e
    currentSize := currentSize + size + 1
  unless current.isEmpty do out := out.push current
  return out

/--
Adds and compiles a chunk whose value is the array of {name}`elements`, which have the type
{name}`α` in the universe {name}`u`. Returns the chunk applied to the local variables that the
elements use and to {name}`param`.

The chunk is a function of {name}`param` even if the elements don't use it. It is compiled without
closed-term extraction.
-/
def defineChunk (param : Expr) (u : Level) (α : Expr) (elements : Array Expr) : ChunkM Expr := do
  let list := elements.foldr (mkApp3 (mkConst ``List.cons [u]) α) (mkApp (mkConst ``List.nil [u]) α)
  let value ← mkLambdaFVars #[param] (mkApp2 (mkConst ``List.toArray [u]) α list) (usedOnly := false)
  let type ← mkForallFVars #[param] (mkApp (mkConst ``Array [u]) α) (usedOnly := false)
  let name ← mkAuxDeclName `chunk
  let chunk ← withOptions (·.setBool `compiler.extract_closed false) <|
    mkAuxDefinition name type value (zetaDelta := false)
  modify fun st => { st with chunks := st.chunks + 1 }
  return mkApp chunk param

/--
Returns the universe level, the element type and the list of {name}`e` if {name}`e` is a candidate
array, that is, an application of {name}`List.toArray` whose element type satisfies
{name}`isElementType`.
-/
def candidateArray? (isElementType : Expr → Bool) (e : Expr) : Option (Level × Expr × Expr) := do
  let .app (.app (.const ``List.toArray [u]) α) l := e | none
  guard (isElementType α)
  return (u, α, l)

/--
Chunks {name}`e` if it is a large candidate array, as recognized by {name}`candidateArray?`.

The array is large if its compiled size is at least {name}`threshold` and its elements form more
than one group.
-/
def chunkArray (isElementType : Expr → Bool) (threshold : Nat) (param : Expr) (e : Expr) :
    ChunkM TransformStep := do
  let some (u, α, l) := candidateArray? isElementType e | return .done e
  let some elements := listElements? l | return .done e
  let sized ← elements.mapM fun x => return (x, ← subtermSize x)
  let total := sized.foldl (· + ·.2 + 1) 1
  let groups := group threshold sized
  if h : total ≥ threshold ∧ groups.size > 1 then
    let append := mkApp (mkConst ``Array.append [u]) α
    let mut joined ← defineChunk param u α (groups[0]'(by grind))
    for g in groups[1:] do
      joined := mkApp2 append joined (← defineChunk param u α g)
    return .done joined
  else
    modify fun st => { st with sizes := st.sizes.insert e total }
    return .done e

/--
Adds the number of nodes of {name}`e`, counted as a tree, to {name}`n`, and stops once the sum
reaches {name}`limit`.

The compiled size of {name}`e` and of each of its subterms is at most this number of nodes.
-/
def countNodes (limit : Nat) (e : Expr) (n : Nat := 0) : Nat :=
  if n ≥ limit then n else
  match e with
  | .app f a => countNodes limit a (countNodes limit f (n + 1))
  | .lam _ d b _ | .forallE _ d b _ => countNodes limit b (countNodes limit d (n + 1))
  | .letE _ t v b _ => countNodes limit b (countNodes limit v (countNodes limit t (n + 1)))
  | .mdata _ b | .proj _ _ b => countNodes limit b (n + 1)
  | _ => n + 1

/--
Checks whether {name}`e` contains a candidate array, as recognized by {name}`candidateArray?`.
-/
partial def hasCandidate (isElementType : Expr → Bool) (e : Expr) : ChunkM Bool := do
  if let some b := (← get).hasCandidate[e]? then return b
  let visit := hasCandidate isElementType
  let b ← if (candidateArray? isElementType e).isSome then pure true
    else match e with
      | .app f a => visit f <||> visit a
      | .lam _ d b _ | .forallE _ d b _ => visit d <||> visit b
      | .letE _ t v b _ => visit t <||> visit v <||> visit b
      | .mdata _ b | .proj _ _ b => visit b
      | _ => pure false
  modify fun st => { st with hasCandidate := st.hasCandidate.insert e b }
  return b

/--
Moves the large arrays in the body of the lambda abstraction {name}`value` into chunks, which it
adds and compiles, and returns the resulting expression.

With {name}`skipWithoutCandidates`, the pass doesn't descend into a subterm that doesn't satisfy
{name}`hasCandidate`.
-/
def chunkArrays (isElementType : Expr → Bool) (threshold : Nat) (name : Name) (value : Expr)
    (skipWithoutCandidates := true) (bodyThreshold := threshold) : MetaM Expr :=
  withDeclNameForAuxNaming name do
    lambdaBoundedTelescope value 1 fun params body => do
      let some param := params[0]? | return value
      -- The number of terms that the traversal has entered and not yet left. The body is the only
      -- term that is left at depth 0.
      let depth ← IO.mkRef 0
      let pre (e : Expr) : ChunkM TransformStep := do
        if !skipWithoutCandidates || (← hasCandidate isElementType e) then
          depth.modify (· + 1)
          return .continue
        return .done e
      let post (e : Expr) : ChunkM TransformStep := do
        depth.modify (· - 1)
        let threshold := if (← depth.get) == 0 then bodyThreshold else threshold
        chunkArray isElementType threshold param e
      let (body, st) ← (transform body (pre := pre) (post := post)).run {}
      if st.chunks == 0 then return value
      trace[Elab.Verso.chunks] "{name}: {st.chunks} chunks"
      mkLambdaFVars params body

/--
Moves the large arrays in the body of the lambda abstraction {name}`value` into chunks, which it
adds and compiles, and returns the resulting expression.

An array is large if its element type satisfies {name}`isElementType` and its compiled size reaches
{name}`threshold`, or {name}`bodyThreshold` for an array that is the body of {name}`value`. The
predicate {name}`isElementType` must be a syntactic test on the type, since it is applied to types
with loose bound variables. The chunks' names have {name}`name` as their prefix. A {name}`value`
that isn't a lambda abstraction is returned unchanged. A {name}`value` with a metavariable is
returned unchanged.

The result is definitionally equal to {name}`value`.
-/
public def chunkLargeArrays (isElementType : Expr → Bool) (threshold : Nat) (name : Name)
    (value : Expr) (bodyThreshold := threshold) : MetaM Expr := do
  let least := min threshold bodyThreshold
  if value.hasMVar || countNodes least value < least then return value
  chunkArrays isElementType threshold name value (bodyThreshold := bodyThreshold)
