/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import VersoStem.Ref
public import VersoManual.Basic

public section

namespace Verso.Genre.Manual

export Stem (Inline.ref ref RefArgs suggestRefTargets unresolvedRefMessage)

@[deprecated Stem.RefArgs (since := "2026-12-13")]
abbrev RoleArgs := Stem.RefArgs
