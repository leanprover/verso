/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoManual

open Lean Verso.Genre.Manual

/-!
A page's asset files record the declarations that added them, and files with the same filename that
differ are reported with those declarations.
-/

def js (name contents : String) : JsFile :=
  { filename := name, contents := ⟨contents⟩, sourceMap? := none }

def addsA : HtmlAssets := { extraJsFiles := .ofArray #[js "a.js" "x"] }
def alsoAddsA : HtmlAssets := { extraJsFiles := .ofArray #[js "a.js" "x"] }
def addsDifferentA : HtmlAssets := { extraJsFiles := .ofArray #[js "a.js" "y"] }
def addsDeferredA : HtmlAssets := { extraJsFiles := .ofArray #[{ js "a.js" "x" with defer := true }] }

-- A file that two declarations add identically is one file with both declarations.
/-- info: (1, [("a.js", [["addsA", "alsoAddsA"]])], 0) -/
#test_msgs in
#eval
  let files := (addsA.combine alsoAddsA).extraJsFiles
  let decls := files.versions.toList.map fun (name, vs) => (name, vs.values.map fun (ps : Std.TreeSet String) => ps.toList)
  (files.size, decls, files.conflicts.size)

-- Files that differ are reported with the declarations that add them, whichever order they are
-- combined in.
/--
info: true
Different files have the filename `a.js`:
 * a script from `addsA`, `alsoAddsA`
 * a script from `addsDifferentA`
-/
#test_msgs in
#eval show IO Unit from do
  let a := addsA.combine alsoAddsA
  IO.println ((a.combine addsDifferentA).conflicts == (addsDifferentA.combine a).conflicts)
  for m in (a.combine addsDifferentA).conflicts do IO.println m

-- Scripts that differ only in how they load are different files.
/--
info: Different files have the filename `a.js`:
 * a script from `addsA`
 * a script from `addsDeferredA`
-/
#test_msgs in
#eval show IO Unit from do
  for m in (addsA.combine addsDeferredA).conflicts do IO.println m

def addsScriptAndStyle : HtmlAssets where
  extraJsFiles := .ofArray #[js "app.css" "x"]
  extraCssFiles := .ofArray #[{ filename := "app.css", contents := ⟨"x"⟩ }]

-- Files of different kinds with the same filename conflict.
/--
info: Different files have the filename `app.css`:
 * a script from `addsScriptAndStyle`
 * a stylesheet from `addsScriptAndStyle`
-/
#test_msgs in
#eval show IO Unit from do
  for m in addsScriptAndStyle.conflicts do IO.println m

def addsMapA : HtmlAssets :=
  { extraJsFiles := .ofArray #[{ js "a.js" "x" with sourceMap? := some { filename := "shared.map", contents := "a" } }] }
def addsMapB : HtmlAssets :=
  { extraJsFiles := .ofArray #[{ js "b.js" "x" with sourceMap? := some { filename := "shared.map", contents := "b" } }] }

-- Source maps of different scripts conflict when they have the same filename and differ.
/--
info: Different files have the filename `shared.map`:
 * a source map from `addsMapA`
 * a source map from `addsMapB`
-/
#test_msgs in
#eval show IO Unit from do
  for m in (addsMapA.combine addsMapB).conflicts do IO.println m

-- Saving and loading assets keeps their files, provenance and conflicts.
/-- info: true -/
#test_msgs in
#eval
  let assets := (addsA.combine alsoAddsA).combine addsDifferentA
  match fromJson? (toJson assets) with
  | .ok (loaded : HtmlAssets) => loaded == assets && loaded.conflicts == assets.conflicts
  | .error _ => false

-- Tippy loads after Popper, which it requires.
/-- info: #["popper.min.js", "tippy-bundle.umd.min.js"] -/
#test_msgs in
#eval
  (sortJs <| highlightAssets.extraJsFiles.toArray.map (false, ·.toStaticJsFile)).map (·.2.filename)
