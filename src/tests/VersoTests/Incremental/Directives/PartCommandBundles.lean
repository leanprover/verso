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
meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Children.Reuse

set_option doc.verso true

/-!
Tests of the snapshot bundles of top-level blocks whose kind has an incremental part command and
doesn't have an incremental block expander.
-/

namespace Verso.Tests.Incremental.Directives.PartCommandBundles

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt)

/--
Logs whether a paragraph that begins with {lit}`Bundled` receives a snapshot bundle, and then adds
the paragraph to the current part. It rejects the other paragraphs.
-/
@[part_command Lean.Doc.Parser.Block.para, incremental]
public meta def logWhetherParagraphReceivesBundle : PartCommand
  | .para v => do
    unless (v.stx.raw.reprint.getD "").startsWith "Bundled" do throwUnsupportedSyntax
    logInfo m!"snapshot bundle: {(← readThe DocElabContext).snap?.isSome}"
    PartElabM.elabAndAddBlock (elabBlock ⟨v.stx.raw⟩)
  | _ => throwUnsupportedSyntax

/-
In the language server, a top-level paragraph receives a snapshot bundle, since its kind has an
incremental part command.
-/
/-- info: [snapshot bundle: true] -/
#test_msgs in
run_cmd do
  let st ← elabInput
    "#docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\nBundled paragraph.\n:::::::\n" none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  logInfo m!"{(← reportedAt tree).filterMap fun (_, m) =>
    if m.startsWith "snapshot bundle" then some m else none}"
