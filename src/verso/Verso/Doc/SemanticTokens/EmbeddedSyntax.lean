/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Elab.InfoTree

set_option doc.verso true

/-!
Lean code embedded in a document gets the semantic tokens that Lean derives from syntax, such as
keywords. Code that elaborates embedded Lean saves its syntax with {lit}`EmbeddedLeanSyntax.save`,
which records it locally in the info tree, which allows it to survive environments being reset but
makes it expensive to access. Thus, {lit}`EmbeddedLeanSyntax.collect` is used to bracket the
elaboration of a document and transfer its saved token syntax into an environment extension that's
read by Verso's semantic token handler.
-/

namespace Verso.Doc

open Lean Elab

/-- The data of an info node whose syntax was saved by {lit}`EmbeddedLeanSyntax.save`. -/
public structure EmbeddedLeanSyntax where
deriving TypeName

private initialize collectedExt : EnvExtension (PersistentArray Syntax) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

private partial def addSaved (infoState : InfoState) (acc : Array Syntax) : InfoTree → Array Syntax
  | .context _ t => addSaved infoState acc t
  | .node info children =>
    let acc :=
      match info with
      | .ofCustomInfo { stx, value } =>
        if value.get? EmbeddedLeanSyntax |>.isSome then acc.push stx else acc
      | _ => acc
    children.foldl (addSaved infoState) acc
  | .hole id =>
    match infoState.assignment.find? id with
    | some t => addSaved infoState acc t
    | none => acc

/--
Runs {name}`act` and moves the embedded Lean syntax saved during it to where the semantic token
handler reads it.

The syntax doesn't get semantic tokens if this function runs in a declaration body elaborated
asynchronously, or where changes to the environment are discarded, as in Lean's `example`.
-/
public def EmbeddedLeanSyntax.collect [Monad m] [MonadInfoTree m] [MonadEnv m] [MonadFinally m]
    (act : m α) : m α := do
  let collected := collectedExt.getState (← getEnv)
  let start := (← getInfoTrees).size
  try act
  finally
    let infoState ← getInfoState
    let found := infoState.trees.foldl (addSaved infoState) #[] (start := start)
    let found := found.qsort (·.getPos?.getD 0 < ·.getPos?.getD 0)
    -- The environment is left as it is when nothing was found, so that an action that doesn't
    -- change the environment leaves the same environment.
    unless found.isEmpty do
      modifyEnv (collectedExt.setState · (found.foldl PersistentArray.push collected))

/-- The embedded Lean syntax moved into {name}`env` by {name}`EmbeddedLeanSyntax.collect`. -/
public def EmbeddedLeanSyntax.collected (env : Environment) : PersistentArray Syntax :=
  collectedExt.getState env

/--
Locally saves {name}`stx` for later production of semantic tokens. The positions of {name}`stx` must
be positions in the document's file.

The computation that calls this function must be in the dynamic extent of
{name}`EmbeddedLeanSyntax.collect`, which moves the locally saved syntax to the place where the
semantic token handler expects it.
-/
public def EmbeddedLeanSyntax.save [Monad m] [MonadInfoTree m] (stx : Syntax) : m Unit :=
  pushInfoLeaf <| .ofCustomInfo { stx, value := .mk EmbeddedLeanSyntax.mk }
