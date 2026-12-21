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
Tests of the message log of a block whose own code logs before its children are elaborated. A
failure means that after an edit, a diagnostic of the block or of a reused child differs from a
fresh elaboration's, or that the block sees a different message log after its children.

This module registers a block expander for lists, which is tried before the built-in one. It
accepts the lists whose first item starts with "Ivy".
-/

namespace Verso.Tests.Incremental.Children.Messages

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt sameStamp docs)

/-- Logs the warning "caution" and elaborates to an empty inline. -/
@[role]
public meta def caution : RoleExpanderOf Unit
  | (), _ => do
    logWarning "caution"
    ``(Verso.Doc.Inline.concat #[])

/--
An incremental block expander for the lists whose first item starts with "Ivy".

It logs a warning at the list before it elaborates the items' blocks with
{name}`Incremental.elabChildrenByPriority`. After the items, it logs whether the message log has
errors and how many messages the log has.
-/
@[block_expander Lean.Doc.Parser.Block.ul, incremental]
public meta def warningList : BlockExpander
  | .ul v => do
    let first? := v.items[0]?.bind (·.stx.raw.reprint)
    unless first?.any (·.trimAsciiStart.drop 2 |>.startsWith "Ivy") do throwUnsupportedSyntax
    logWarning "the warning list"
    let genre := (← readThe DocElabContext).genreSyntax
    let items ← Incremental.elabChildrenByPriority (v.items.map (·.stx.raw)) fun item _ => do
      let blocks ← Incremental.elabChildren (item[1].getArgs.map (⟨·⟩))
      ``(Verso.Doc.ListItem.mk (α := Verso.Doc.Block $(⟨genre⟩)) #[$blocks,*])
    let log ← Core.getMessageLog
    logInfo m!"after the items: errors {log.hasErrors}, \
      messages {log.reportedPlusUnreported.size}"
    ``(Verso.Doc.Block.ul (genre := $(⟨genre⟩)) #[$items,*])
  | _ => throwUnsupportedSyntax

/--
The diagnostics in the finished snapshots of {name}`t`, each with its range and severity, and with a
stamp's time left out.
-/
public meta partial def diagnosticsWithRanges (t : SnapshotTree) : IO (Array String) := do
  let mut out ← t.element.diagnostics.msgLog.toArray.mapM fun m => do
    let text ← m.data.toString
    let text := if text.startsWith "stamped at" then "stamped" else text
    let stop := m.endPos.map fun p => s!"{p.line}:{p.column}"
    return s!"{m.pos.line}:{m.pos.column}-{stop} {repr m.severity}: {text}"
  for c in t.children do
    if ← IO.hasFinished c.task then
      out := out ++ (← diagnosticsWithRanges c.get)
  return out

/-- A document with the list {name}`blocks`, which can use the roles of this module. -/
meta def document (blocks : String) : String :=
  "open Verso.Tests.Incremental.Children.Messages\n" ++ docs blocks

/-- A list with two items, the first with a stamp, an error and a warning. -/
meta def twoItems : String :=
  "* Ivy {stamp}[] climbs {nosuchrole}[x] the {caution}[] wall.\n\n* Moss covers the stones.\n"

/-- The list {name}`twoItems` with a third item. -/
meta def threeItems : String := twoItems ++ "\n* Leaves fall.\n"

/-
After an item is added to or removed from a list whose expander logs a warning at the list before
its items, every diagnostic equals a fresh elaboration's, including the error and the warning of the
reused first item.
-/
/--
info: adding an item: first item reused true, same as a fresh elaboration true
removing an item: first item reused true, same as a fresh elaboration true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (name, old, new) in [("adding an item", twoItems, threeItems),
      ("removing an item", threeItems, twoItems)] do
    let before ← elabInput (document old) none
    let beforeTree := toSnapshotTree before.initialSnap
    waitForAll beforeTree
    let after ← elabInput (document new) (some before)
    let afterTree := toSnapshotTree after.initialSnap
    waitForAll afterTree
    let fresh ← elabInput (document new) none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    let reused := sameStamp (← reportedAt beforeTree) (← reportedAt afterTree)
      (document old) (document new) "Ivy"
    let a ← diagnosticsWithRanges afterTree
    let f ← diagnosticsWithRanges freshTree
    out := out.push s!"{name}: first item reused {reused}, same as a fresh elaboration {a == f}"
    unless a == f do
      out := out.push s!"after the edit: {a}\nfresh: {f}"
  logInfo ("\n".intercalate out.toList)
