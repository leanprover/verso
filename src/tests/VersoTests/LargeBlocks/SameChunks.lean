/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Errata
public import Verso
public meta import Verso
meta import all Verso.Doc.Elab.Chunks

/-!
These tests check that {lit}`chunkLargeArrays` adds the same chunks and returns the same term as a
pass that visits every subterm. A failure means that a shortcut of {lit}`chunkLargeArrays` changes
the chunks that it makes.
-/

namespace Verso.Tests.LargeBlocks.SameChunks

open Lean Elab Meta Command
open Verso.Doc.Elab.Chunks

/-- A block whose definition is the identity on its explicit argument. -/
def withImplicit {_xs : Array (Verso.Doc.Block Verso.Doc.Genre.none)}
    (b : Verso.Doc.Block Verso.Doc.Genre.none) : Verso.Doc.Block Verso.Doc.Genre.none := b

/--
Functions whose bodies are small blocks: a flat block, nested blocks, blocks that repeat a closed
paragraph, a block under binders whose element type depends on a parameter, an array whose element
type is a variable, a pair of blocks that share a closed paragraph, a long array whose list literal
is elaborated to a tree of {lit}`let`s, an array in an implicit argument, and a pair whose first
component also occurs in a later array.
-/
meta def terms : TermElabM (Array Term) := do
  let p (s : String) : TermElabM Term :=
    `(Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote s)])
  let long ← (Array.range 36).mapM fun i => p s!"tree {i}"
  let blocks : Array Term := #[
    ← `(Verso.Doc.Block.concat #[$(← p "a"), $(← p "b"), $(← p "c"), $(← p "d")]),
    ← `(Verso.Doc.Block.concat #[$(← p "a"),
        Verso.Doc.Block.concat #[$(← p "b"), $(← p "c"), $(← p "d"), $(← p "e")],
        $(← p "f")]),
    ← `(Verso.Doc.Block.concat #[Verso.Doc.Block.concat #[$(← p "a"), $(← p "b")],
        $(← p "a"), $(← p "a"), Verso.Doc.Block.concat #[$(← p "a"), $(← p "c")]]),
    ← `(Verso.Doc.Block.concat #[$long,*,
        Verso.Doc.Block.concat #[$(← p "x"), $(← p "y"), $(← p "z")]]),
    ← `(@withImplicit #[$(← p "a"), $(← p "b"), $(← p "c"), $(← p "d")] $(← p "e"))]
  let typed ← blocks.mapM fun b =>
    `(fun (_ : Nat) => ($b : Verso.Doc.Block Verso.Doc.Genre.none))
  return typed ++ #[
    ← `(fun (n : Nat) =>
        (fun (g : Verso.Doc.Genre) (y : Verso.Doc.Inline g) =>
          (Verso.Doc.Block.concat (genre := g) #[Verso.Doc.Block.para #[y],
            Verso.Doc.Block.para #[y, Verso.Doc.Inline.text "b"], Verso.Doc.Block.para #[y]] :
            Verso.Doc.Block g))
        Verso.Doc.Genre.none (Verso.Doc.Inline.text (toString n))),
    ← `(fun (n : Nat) => (fun (α : Type) (x : α) => (#[x, x, x, x] : Array α).size) Nat n),
    ← `(fun (_ : Nat) =>
        ((Verso.Doc.Block.concat #[$(← p "a"), $(← p "b"), $(← p "c")],
          Verso.Doc.Block.concat #[$(← p "a"), $(← p "d")]) :
          Verso.Doc.Block Verso.Doc.Genre.none × Verso.Doc.Block Verso.Doc.Genre.none)),
    ← `(fun (_ : Nat) =>
        ((Verso.Doc.Inline.text "shared",
          Verso.Doc.Block.concat #[Verso.Doc.Block.para #[Verso.Doc.Inline.text "shared"],
            $(← p "b"), $(← p "c")]) :
          Verso.Doc.Inline Verso.Doc.Genre.none × Verso.Doc.Block Verso.Doc.Genre.none))]

/--
Runs {name}`chunk` on {name}`value`, and returns its result and the names and values of the
constants under {name}`name` that it adds. The environment is restored afterwards.
-/
meta def chunkResult (chunk : Nat → Name → Expr → MetaM Expr) (threshold : Nat) (name : Name)
    (value : Expr) : MetaM (Expr × Array (Name × Expr)) := do
  let env ← getEnv
  let result ← chunk threshold name value
  let added := (← getEnv).constants.map₂.foldl (init := #[]) fun acc c info =>
    if name.isPrefixOf (privateToUserName c) then acc.push (c, info.value?.getD (.sort 0)) else acc
  setEnv env
  return (result, added.qsort (·.1.toString < ·.1.toString))

/-
For each of these terms and each threshold up to 50, `chunkLargeArrays` returns the same term and
adds the same chunks as `chunkArrays` when it visits every subterm.
-/
/-- info: equal: true, chunks: true -/
#test_msgs in
run_cmd liftTermElabM do
  let mut equal := true
  let mut chunks := false
  let ts ← terms
  for i in [0:ts.size] do
    let value ← instantiateMVars (← Term.elabTermAndSynthesize ts[i]! none)
    for threshold in [1:51] do
      let name := Name.mkSimple s!"sameChunks{i}_{threshold}"
      let fast ← chunkResult (chunkLargeArrays isContentType) threshold name value
      let plain ← chunkResult (chunkArrays isContentType (skipWithoutCandidates := false))
        threshold name value
      equal := equal && fast == plain
      chunks := chunks || !fast.2.isEmpty
  logInfo m!"equal: {equal}, chunks: {chunks}"
