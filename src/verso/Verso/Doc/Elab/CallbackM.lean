/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.CoreM
import Lean.ReservedNameAction

set_option linter.missingDocs true

namespace Verso.Doc.Elab

open Lean

/--
A computation that can read the environment, the current namespace, the current `open` declarations
and the current options, with the ability to resolve global constant names.
-/
public structure CallbackM (α : Type) where
  private mk ::
  private run : CoreM α

namespace CallbackM

/-- Returns {name}`x`. -/
public protected def pure (x : α) : CallbackM α := ⟨Pure.pure x⟩

/-- Runs {name}`x` and then {name}`f` on its result. -/
public protected def bind (x : CallbackM α) (f : α → CallbackM β) : CallbackM β :=
  ⟨x.run >>= fun a => (f a).run⟩

public instance : Monad CallbackM where
  pure := CallbackM.pure
  bind := CallbackM.bind

/-- The options. -/
public protected def getOptions : CallbackM Options := ⟨Lean.getOptions⟩

public instance : MonadOptions CallbackM where
  getOptions := CallbackM.getOptions

/-- The current namespace. -/
public protected def getCurrNamespace : CallbackM Name := ⟨Lean.getCurrNamespace⟩

/-- The open declarations. -/
public protected def getOpenDecls : CallbackM (List OpenDecl) := ⟨Lean.getOpenDecls⟩

public instance : MonadResolveName CallbackM where
  getCurrNamespace := CallbackM.getCurrNamespace
  getOpenDecls := CallbackM.getOpenDecls

/-- The environment. -/
public protected def getEnv : CallbackM Environment := ⟨Lean.getEnv⟩

/--
Resolves the identifier {name}`id` to a global constant, returning {name}`none` if there is no such
constant or if it is ambiguous.
-/
public def resolveConst? (id : Ident) : CallbackM (Option Name) := ⟨do
  try some <$> realizeGlobalConstNoOverload id
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return none⟩

/-- Throws an interrupt when the elaboration is interrupted or its cancellation token is set. -/
def checkInterrupted : CallbackM Unit := ⟨Core.checkInterrupted⟩

/--
Runs {name}`x` and then sets the environment and the message log back to their values before it.
Interrupts and runtime exceptions propagate.
-/
def runRestoringState (x : CallbackM α) : CoreM α := do
  let env ← Lean.getEnv
  let messages := (← get).messages
  try x.run
  finally
    setEnv env
    modify ({ · with messages })
