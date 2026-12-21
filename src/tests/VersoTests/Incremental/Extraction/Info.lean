/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import VersoTests.Incremental.Extraction.Orchard

set_option doc.verso true

/-!
Tests of the information for the editor at the names of pieces of extracted syntax.

The tests elaborate {lit}`#docs` documents with the directive {lit}`orchard` and search the info
trees as the language server does for a hover.
-/

namespace Verso.Tests.Incremental.Extraction.Info

open Lean Elab Command Language
open Verso.Tests.Incremental.Extraction.Orchard
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Children.Reuse (docsCommand)

/--
The hovers and the constants at the first occurrence of {name}`part` in {name}`text`, in the info
tree that the language server finds there after the elaboration {name}`st`.
-/
meta def infoAt (st : IncrementalState) (text part : String) : IO String := do
  let pos := (text.find part).offset
  let some cmd := docsCommand st | return "no #docs command"
  let some tree := (toSnapshotTree cmd.elabSnap |>.findInfoTreeAtPos (FileMap.ofString text) pos
      (includeStop := true)).get
    | return "no info tree"
  let at? (stx : Syntax) := (stx.getRange? (canonicalOnly := true)).any (·.contains pos)
  let hovers := tree.foldInfo (init := #[]) fun _ i acc => match i with
    | .ofCustomInfo { stx, value } =>
      match value.get? Verso.Hover.CustomHover with
      | some h => if at? stx then acc.push ((h.markedString.splitOn "\n")[0]?.getD "") else acc
      | none => acc
    | _ => acc
  let constants := tree.foldInfo (init := #[]) fun _ i acc => match i with
    | .ofTermInfo { stx, expr := .const n _, .. } => if at? stx then acc.push n else acc
    | _ => acc
  -- The names are shown without the namespace of the test's directive.
  let short (s : String) := s.replace "Verso.Tests.Incremental.Extraction.Orchard." ""
  return short s!"hovers {hovers.toList}, constants {constants.toList}"

/-- An orchard with a code block and a role, whose last paragraph ends with {name}`last`. -/
meta def named (last : String) : String :=
  docs s!":::orchard\nOaks \{fruit}[apple] grow slowly.\n\n```seed\nbirch\n```\n\n\
    Leaves fall {last}.\n:::\n"

/-
The name of an extracted code block or role has the hover of its expander and refers to the
expander's constant, also after an edit that reuses the piece.
-/
/--
info: code block: hovers [Code block `seed`], constants [seed]
role: hovers [Role `fruit`], constants [fruit]
after an edit: hovers [Code block `seed`], constants [seed]
-/
#test_msgs in
run_cmd do
  let (old, new) := (named "in October", named "in the fall")
  let before ← elabInput old none
  waitForAll (toSnapshotTree before.initialSnap)
  let after ← elabInput new (some before)
  waitForAll (toSnapshotTree after.initialSnap)
  logInfo m!"code block: {← infoAt before old "seed"}\n\
    role: {← infoAt before old "fruit"}\n\
    after an edit: {← infoAt after new "seed"}"
