/-
Copyright (c) 2023-2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Environment
public meta import Lean.Elab.Term
public meta import Verso.Doc.Elab.Monad

namespace Verso.Doc.Concrete

open Lean Verso Doc Elab

/--
The elaboration state of a `#doc` or `#docs` document that persists from one top-level block to the
next, stored in the environment extension `docEnvironmentExt`.

Since the state is part of the environment, it persists from one Lean command to the next in a
`#doc` document, and a reused top-level block restores it as it was after the block.
-/
public meta structure DocElabEnvironment where
  genreSyntax : Term := ⟨.missing⟩
  ctx : DocElabContext := {
    genreSyntax := .missing, genre := mkConst ``Unit, refsAllowed := .always,
    docReconstructionPlaceholder := none, docConstName := .anonymous
  }
  docState : DocElabM.State := { highlightDeduplicationTable := some {} }
  partState : PartElabM.State := .init (.node .none nullKind #[]) (.node .none nullKind #[])
deriving Inhabited

public meta initialize docEnvironmentExt : EnvExtension DocElabEnvironment ← registerEnvExtension (pure {})
