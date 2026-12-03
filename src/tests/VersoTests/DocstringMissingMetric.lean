/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
import Lean.Linter.PersistentLintLog
public import VersoManual

open Lean Elab Command
open Verso.Genre.Manual

set_option guard_msgs.diff true

/-!
When missing docstrings are allowed, each missing docstring is recorded as a
`verso.docstring.missing` code quality entry. `lake lint --code-quality` reports these entries.
A missing docstring that is reported as an error is not recorded.
-/

/-- Logs the JSON of each code quality entry in the current module. -/
meta def logCodeQualityEntries : CommandElabM Unit := do
  let entries := Lean.Linter.codeQualityLogExt.getState (← getEnv)
  logInfo m!"{entries.map (toJson ·.entry |>.compress)}"

/--
error: 'Verso.Genre.Manual.Signature.mk' is not documented.

Hint: If `Signature.mk` is documented, add `import all VersoManual.Docstring.Basic` to import docstrings from `VersoManual.Docstring.Basic`.

Set option 'verso.docstring.allowMissing' to 'true' to allow missing docstrings.
-/
#test_msgs in
run_cmd do
  discard <| getDocString? (← getEnv) ``Verso.Genre.Manual.Signature.mk

/-- info: [] -/
#test_msgs in
run_cmd logCodeQualityEntries

set_option verso.docstring.allowMissing true in
/--
warning: 'Verso.Genre.Manual.Signature.mk' is not documented.

Hint: If `Signature.mk` is documented, add `import all VersoManual.Docstring.Basic` to import docstrings from `VersoManual.Docstring.Basic`.

Set option 'verso.docstring.allowMissing' to 'false' to disallow missing docstrings.
-/
#test_msgs in
run_cmd do
  discard <| getDocString? (← getEnv) ``Verso.Genre.Manual.Signature.mk

/--
info: [{"name":"verso.docstring.missing","source":{"module":{"name":"VersoTests.DocstringMissingMetric"}},"value":{"dict":{"dictionary":{"Verso.Genre.Manual.Signature.mk":1}}}}]
-/
#test_msgs in
run_cmd logCodeQualityEntries
