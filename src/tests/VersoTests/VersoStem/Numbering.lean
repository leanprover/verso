/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoStem

open Errata
open Lean (Name)
open Verso.Stem

namespace Verso.Tests.VersoStem.Numbering

/-! Tests for the numbering of numbered blocks' counters. -/

/-- A traversal context inside numbered sections with the given numbers, from the outermost. -/
def inSections (schemes : Lean.NameMap NumberingScheme) (nums : List Nat) : TraverseContext :=
  let root : PartHeader := { titleString := "Root", metadata := none, properties := {} }
  let header (n : Nat) : PartHeader := {
    titleString := s!"Section {n}"
    metadata := some { assignedNumber := some (.nat n) }
    properties := {}
  }
  { numberingSchemes := schemes, headers := #[root] ++ (nums.map header).toArray }

/--
Numbers one new block of the given counter in each context, in order, and returns their numbers.
-/
def numbers (steps : List (TraverseContext × Name)) : List String :=
  let act : StateM TraverseState (List String) :=
    steps.mapM fun (ctx, counter) => do
      let id ← freshId
      (assignNumber id counter : ReaderT TraverseContext (StateM TraverseState) String).run ctx
  act.run' (TraverseState.initialize {})

/- Counters that genres don't list are numbered through the document. -/
/--
info: ["1", "2", "3"]
-/
#test_msgs in
#eval numbers [(inSections {} [1], `figure), (inSections {} [1, 2], `figure), (inSections {} [2], `figure)]

/-
Genres can number a counter within sections, which restarts its count in each section. Other
counters are still numbered through the document. Blocks outside numbered sections are numbered
through the document.
-/
/--
info: ["1.1", "1.2", "1", "2.1", "2", "1"]
-/
#test_msgs in
#eval
  let schemes : Lean.NameMap NumberingScheme := ({} : Lean.NameMap NumberingScheme).insert `figure (.withinSections 1)
  numbers [
    (inSections schemes [1], `figure),
    (inSections schemes [1, 3], `figure),
    (inSections schemes [1], `table),
    (inSections schemes [2], `figure),
    (inSections schemes [2], `table),
    (inSections schemes [], `figure)
  ]

/- Counters that genres number through the document, which is depth 0, never restart. -/
/--
info: ["1", "2", "3", "4"]
-/
#test_msgs in
#eval
  let schemes : Lean.NameMap NumberingScheme :=
    ({} : Lean.NameMap NumberingScheme).insert `figure .document
  numbers [(inSections schemes [1], `figure), (inSections schemes [1, 3], `figure),
    (inSections schemes [2], `figure), (inSections schemes [], `figure)]

/- Blocks keep their numbers when they're numbered again in later traversal passes. -/
/--
info: ["1", "2", "1", "2"]
-/
#test_msgs in
#eval
  let act : StateM TraverseState (List String) := do
    let ctx := inSections {} [1]
    let a ← freshId
    let b ← freshId
    let run (id : Verso.Multi.InternalId) : StateM TraverseState String :=
      (assignNumber id `figure : ReaderT TraverseContext (StateM TraverseState) String).run ctx
    pure [← run a, ← run b, ← run a, ← run b]
  act.run' (TraverseState.initialize {})
