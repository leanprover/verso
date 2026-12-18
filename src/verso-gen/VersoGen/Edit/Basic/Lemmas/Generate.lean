/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Edit.Basic
import all VersoGen.Edit.Basic
public import VersoGen.Random.Lorem.Lemmas
public import VersoGen.Random.Basic.Lemmas
public import Std.WP

set_option doc.verso true
set_option experimental.vcgen true

namespace VersoGen.Edit

open Lean.Order Std.WP Plausible VersoGen.Doc VersoGen.Doc.SurfaceDoc VersoGen.Genre
  VersoGen.Random

/--
An edit given by {name}`pickEdit` applies with {name}`applyEdit` at the zipper, and gives the
zipper that {name}`pickEdit` gives with it.
-/
@[spec]
public theorem pickEdit_spec {p : GenreProfile} {params : Params}
    {z : Zipper NodeId} {earliestAllowedChange : String.Pos.Raw} :
    ⦃fun _ _ _ => True⦄ pickEdit p params z earliestAllowedChange
      ⦃fun r _ _ _ => ∀ e z', r = some (e, z') → applyEdit p e z = some z'; ⊤⦄ := by
  have hcandidate (c : LoremGen (Option Unidentified.Edit)) := loremGen_spec c
  vcgen [pickEdit, hcandidate] invariants
  · fun _ _ b _ _ _ => ∀ e z', b.1 = some (some (e, z')) → applyEdit p e z = some z'
  with finish
