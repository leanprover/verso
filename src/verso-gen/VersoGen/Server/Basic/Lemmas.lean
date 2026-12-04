/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Server.Basic
import all VersoGen.Server.Basic
import Verso.Instances

set_option doc.verso true

namespace VersoGen.Server

open Lean.Lsp

public section

deriving instance ReflBEq, LawfulBEq for TextDiagnostic

end
