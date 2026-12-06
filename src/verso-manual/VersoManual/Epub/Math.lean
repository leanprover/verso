/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Html
import Verso.Output.Html.KaTeX
import Std.Data.HashMap
import Std.Data.HashSet

namespace Verso.Genre.Manual.Epub.Math

open Lean (Html Json FromJson fromJson?)
open Std (HashMap HashSet)

private abbrev Formula := String × Bool

private def formula? : Html → Option Formula
  | .element "code" attrs (.text tex) => do
    let (_, value) ← attrs.find? (·.1 == "class")
    let classes := value.splitOn " "
    let display := classes.contains "display"
    if classes.contains "math" && (display || classes.contains "inline") then
      some (tex, display)
    else none
  | _ => none

private def script : String := include_str "math.cjs"

/-- Runs the bundled KaTeX once for all formulas in the book. -/
private def typeset (formulas : Array Formula) : IO (HashMap Formula Html) := do
  if formulas.isEmpty then return {}

  IO.FS.withTempDir fun dir => do
    let driver := dir / "math.cjs"
    IO.FS.writeFile driver script
    IO.FS.writeFile (dir / "katex.cjs") Verso.Output.Html.katex.js

    let input := (Lean.toJson formulas).compress
    let output ← try
      IO.Process.output { cmd := "node", args := #[driver.toString] } (some input)
    catch e =>
      throw <| IO.userError s!"Could not start Node.js to render EPUB math: {e}"
    unless output.exitCode == 0 do
      throw <| IO.userError s!"KaTeX could not render EPUB math:\n{output.stderr}"

    let .ok (trees : Array Html) := Json.parse output.stdout >>= fromJson?
      | throw <| IO.userError "KaTeX returned invalid EPUB math trees"
    unless trees.size == formulas.size do
      throw <| IO.userError "KaTeX returned the wrong number of EPUB math trees"

    return HashMap.ofArray (formulas.zip trees)

/-- Replaces TeX code nodes with MathML and marks the chapters that contain it. -/
public def render (bodies : Array Html) : IO (Array (Html × Bool)) := do
  let collection : StateM (HashSet Formula) Unit := do
    for body in bodies do
      let _ ← body.rewritePostM fun node => do
        if let some formula := formula? node then
          modify (·.insert formula)
        return node

  let trees ← typeset (collection.run {}).2.toArray
  return bodies.map fun body => (body.rewritePostM (replace trees)).run false
where
  replace (trees : HashMap Formula Html) (node : Html) : StateM Bool Html := do
    if let some formula := formula? node then
      if let some tree := trees[formula]? then
        set true

        -- MathML does not reflow across lines. Keep wide expressions in a scrollable box.
        let cls := if formula.2 then "math-display" else "math-inline"
        return .element "span" #[("class", cls)] tree

    if let .element "math" _ _ := node then set true
    return node

end Verso.Genre.Manual.Epub.Math
