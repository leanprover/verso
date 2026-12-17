/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoManual

open Verso.Genre.Manual

/-! A page's asset files have at most one file per filename, chosen independently of order. -/

def js (name contents : String) : JsFile := { filename := name, contents := ⟨contents⟩, sourceMap? := none }

def short := js "a.js" "x"
def long := js "a.js" "xyz"
def other := js "a.js" "abc"

-- The longer of two files with the same filename is kept, whichever is added first.
/-- info: (#["xyz"], #["xyz"]) -/
#test_msgs in
#eval
  ((({short, long} : AssetFiles JsFile).toArray.map (·.contents.js)),
   (({long, short} : AssetFiles JsFile).toArray.map (·.contents.js)))

-- Between files of the same size, the one with the lexicographically greater contents is kept.
/-- info: (#["xyz"], #["xyz"]) -/
#test_msgs in
#eval
  ((({other, long} : AssetFiles JsFile).toArray.map (·.contents.js)),
   (({long, other} : AssetFiles JsFile).toArray.map (·.contents.js)))

-- Combining assets doesn't depend on the order of the arguments.
/-- info: (true, 2) -/
#test_msgs in
#eval
  let a : HtmlAssets := { extraJsFiles := {short, js "b.js" "b"} }
  let b : HtmlAssets := { extraJsFiles := {long} }
  (a.combine b == b.combine a, (a.combine b).extraJsFiles.size)
