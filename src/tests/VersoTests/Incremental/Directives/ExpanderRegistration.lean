/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
public import VersoTests.Incremental.Directives.Children
meta import Lean.Elab.Frontend
meta import Verso
meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Children.Reuse
meta import all VersoTests.Incremental.Directives.Children

set_option doc.verso true

/-!
Tests of the attribute {lit}`directive_expander` on the incremental expander
{name}`Verso.Tests.Incremental.Directives.Children.labelled`, which is declared in another module.
-/

namespace Verso.Tests.Incremental.Directives.ExpanderRegistration

open Lean hiding labelled
open Lean.Elab.Command Verso.Doc.Elab
open Verso.Tests.Incremental.Directives.Children
  (docs elabEdit elabCommandLine sameAsCommandLine labelled)
open Verso.Tests.Incremental.Children.Reuse (sameStamp)

/-- The name of a directive elaborated by {name}`labelled`. -/
public def thicket : Unit := ()

attribute [directive_expander thicket] labelled

/-- A document with the directive {name}`name`, whose argument is {lit}`"Ferns"`. -/
meta def fernsIn (name last : String) : String :=
  s!"open Verso.Tests.Incremental.Directives.ExpanderRegistration\n\n" ++
    docs s!":::{name} \"Ferns\"\nOaks \{stamp}[] grow slowly.\n\nLeaves fall {last}.\n:::\n"

/-- Whether {name}`labelled` elaborated the directive in {name}`text`. -/
meta def elaboratedByLabelled (text : String) : CommandElabM Bool := do
  return (← elabCommandLine text).any (·.2.contains "\"Ferns\"")

/- The expander elaborates the directive under the name registered here, with reuse. -/
/--
info: value has the label: true
first child reused: true
same as the command line: true
-/
#test_msgs in
run_cmd do
  let (old, new) := (fernsIn "thicket" "in October", fernsIn "thicket" "in the fall")
  let (before, after) ← elabEdit old new
  logInfo m!"value has the label: {after.any (·.2.contains "\"Ferns\"")}\n\
    first child reused: {sameStamp before after old new "Oaks"}\n\
    same as the command line: {← sameAsCommandLine after new}"

namespace Hidden

/-- The name of a directive that is registered only where the namespace {lit}`Hidden` is open. -/
public def grotto : Unit := ()

attribute [scoped directive_expander grotto] labelled

end Hidden

/- A `scoped` registration applies only where its namespace is open. -/
/--
info: namespace open: true
namespace not open: false
-/
#test_msgs in
run_cmd do
  let text := fernsIn "Hidden.grotto" "in October"
  let opened := "open Verso.Tests.Incremental.Directives.ExpanderRegistration.Hidden\n\n" ++ text
  logInfo m!"namespace open: {← elaboratedByLabelled opened}\n\
    namespace not open: {← elaboratedByLabelled text}"

/-- The name of a directive that is registered only in a section. -/
public def glen : Unit := ()

/- A `local` registration applies only in its section. -/
section
attribute [local directive_expander glen] labelled

/-- info: in the section: true -/
#test_msgs in
run_cmd do
  logInfo m!"in the section: {← elaboratedByLabelled (fernsIn "glen" "in October")}"

end

/-- info: after the section: false -/
#test_msgs in
run_cmd do
  logInfo m!"after the section: {← elaboratedByLabelled (fernsIn "glen" "in October")}"

/- Erasing the attribute removes every registration of the expander until the section's end. -/
section
attribute [-directive_expander] labelled

/--
info: labelled in the section: false
thicket in the section: false
-/
#test_msgs in
run_cmd do
  logInfo m!"labelled in the section: \
      {← elaboratedByLabelled (fernsIn "labelled" "in October")}\n\
    thicket in the section: {← elaboratedByLabelled (fernsIn "thicket" "in October")}"

end

/--
info: labelled after the section: true
thicket after the section: true
-/
#test_msgs in
run_cmd do
  logInfo m!"labelled after the section: \
      {← elaboratedByLabelled (fernsIn "labelled" "in October")}\n\
    thicket after the section: {← elaboratedByLabelled (fernsIn "thicket" "in October")}"

/- A declaration whose type isn't that of a directive expander can't be registered. -/
/--
error: `notAnExpander` has type
  Nat
but a directive expander has type `DirectiveExpander` or `IncrementalDirectiveExpander`
-/
#test_msgs in
@[directive_expander thicket]
public meta def notAnExpander : Nat := 5

/- An expander that depends on `sorry` reports only the use of `sorry`. -/
/-- warning: declaration uses `sorry` -/
#test_msgs in
@[directive_expander thicket]
public meta def unfinished : IncrementalDirectiveExpander := sorry

/-- The name of a directive whose expander's name extends this declaration's name. -/
public def groveKey : Unit := ()

/-- A directive expander for {name}`groveKey` whose name extends the name {name}`groveKey`. -/
@[directive_expander groveKey]
public meta def groveKey.directiveExpander : DirectiveExpander
  | _, _ => return #[← ``(Verso.Doc.Block.concat #[])]

/-
Erasing the attribute from a declaration that doesn't have it is an error, also when an expander's
name extends the declaration's name.
-/
/-- error: Cannot erase attribute `directive_expander`: `groveKey` does not have this attribute -/
#test_msgs in
attribute [-directive_expander] groveKey
