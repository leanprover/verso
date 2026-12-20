/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso
public import VersoManual
public meta import Verso
public meta import VersoManual
import Errata

namespace Verso.Integration.Footnotes

open Lean Verso Genre Manual

#docs (Manual) doc "Footnotes" :=
:::::::
A claim[^note] and the same claim again[^note], with a nested note[^outer].

[^note]: The note.

[^outer]: An outer note with an inner one[^inner].

[^inner]: The inner note.
:::::::

/--
Counts the occurrences of {name}`needle` in {name}`haystack`.
-/
private def occurrences (haystack needle : String) : Nat :=
  (haystack.splitOn needle).length - 1

/-- Checks that a manual's footnotes render as margin notes, one per use, each with its own ID. -/
private def checkFootnotes : IO Unit :=
  IO.FS.withTempDir fun destination => do
    let cfg : RenderConfig := { destination, features := {} }
    let exitCode ← withLogger fun logger => do
      let (part, state) ← (traverseHtmlSingle cfg doc.toPart).run extension_impls% |>.run logger
      emitXrefsJson (destination / "html-single") state
      (emitHtmlSingle cfg part state).run extension_impls% |>.run logger
    unless exitCode == 0 do
      throw <| IO.userError "Generating the manual logged errors"
    let html ← IO.FS.readFile (destination / "html-single" / "index.html")
    if occurrences html "class=\"footnote\"" > 0 then
      throw <| IO.userError "Expected no footnote boxes"
    let notes := (html.splitOn "class=\"marginalia-note\" id=\"").drop 1
    unless notes.length == 4 do
      throw <| IO.userError s!"Expected four margin notes, one per use, got {notes.length}"
    let ids := notes.map (·.takeWhile (· != '"') |>.copy)
    unless ids.eraseDups.length == ids.length do
      throw <| IO.userError s!"Expected distinct margin note IDs, got {ids}"
    -- The note inside another note is moved out of it, to directly after it.
    let inner := notes.find? (·.startsWith "--marginalia-footnote-inner\"")
    unless inner.any (fun n => (n.takeWhile (· != '>')).copy.contains "data-verso-hoisted=\"after\"") do
      throw <| IO.userError "Expected the inner note to be placed after the note that contains it"

/-- Footnotes in a manual render as margin notes, one per use, each with its own ID. -/
@[test]
def footnotesAreMarginNotes : Errata.Test := do
  checkFootnotes
