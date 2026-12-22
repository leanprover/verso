/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json
import Std.Data.HashSet
import Verso.BEq
public import VersoStem.Html.AssetFiles
public import VersoStem.Html.DataFile
public import VersoStem.Html.JsFile
public import VersoStem.Html.CssFile
import Verso.DataDir
import Verso.Output.Html.MathJax
public import VersoStem.LicenseInfo
import VersoStem.LicenseInfo.Licenses

set_option doc.verso true
set_option linter.missingDocs true

namespace Verso.Stem
open Lean
open Std
open Verso.Output.Html

/--
A built-in feature supported by the HTML backend.
-/
public inductive HtmlFeature where
  /--
  Rendering mathematics.

  Enabling this feature causes the page's math renderer to be included in the emitted HTML. The
  renderer typesets the page's math elements on page load. Math in hovers is rendered when they
  open. The renderer is chosen by {lit}`HtmlAssets.mathRenderer`. It defaults to KaTeX.
  -/
  | math
  /--
  The search box.

  Enabling this feature causes the search box JavaScript to be included.
  -/
  | search
deriving ToJson, FromJson, Repr, BEq, DecidableEq, Ord, Hashable

/-- Rendering mathematics, with the page's math renderer. -/
@[deprecated HtmlFeature.math (since := "2026-12-22")]
public def HtmlFeature.KaTeX : HtmlFeature := .math

/--
A program that renders a page's mathematics in the browser.
-/
public inductive MathRenderer where
  /-- KaTeX. -/
  | katex
  /--
  MathJax. Math is rendered in New Computer Modern unless the page selects another font with
  {name}`Verso.Output.Html.MathJax.fontScript`.
  -/
  | mathJax
deriving ToJson, FromJson, Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

namespace MathRenderer

/-- Returns the license information for a math renderer. -/
public def licenseInfo : MathRenderer → Array LicenseInfo
  | .katex => #[Licenses.KaTeX]
  | .mathJax => #[Licenses.MathJax]

/-- Returns the CSS file paths that page headers reference for a math renderer. -/
public def cssFilePaths : MathRenderer → Array String
  | .katex => #["katex/katex.css"]
  | .mathJax => #[]

/-- Returns the JS file paths and whether they're deferred, for page headers. -/
public def jsFilePaths : MathRenderer → Array (String × Bool)
  | .katex => #[("katex/katex.js", true), ("katex/math.js", true)]
  | .mathJax => #[("mathjax/verso-mathjax.js", true), ("mathjax/tex-chtml-nofont.js", true)]

/--
Returns the name of the subdirectory of Verso's data files that holds a math renderer's files. The
files are written to a subdirectory with the same name.
-/
public def dataDirName : MathRenderer → String
  | .katex => "katex"
  | .mathJax => "mathjax"

/-- Writes the files for a math renderer to the destination directory. -/
public def emitFiles : MathRenderer → System.FilePath → IO Unit
  | .katex, dir => writeKaTeX (dir / "katex")
  | .mathJax, dir => writeMathJax (dir / "mathjax")

end MathRenderer

/--
A set of HTML features.
-/
public structure HtmlFeatures where
  private mk ::
  private hasMath : Bool
  private hasSearch : Bool
deriving Repr, Inhabited, BEq

public instance : LawfulBEq HtmlFeature where
  rfl := by
    intro f; cases f <;> rfl
  eq_of_beq := by
    intro f f' hEq
    cases f <;> cases f' <;> first | rfl | contradiction

public instance : LawfulHashable HtmlFeature where
  hash_eq := by
    intro f f' hEq
    cases f <;> cases f' <;> first | rfl | contradiction

namespace HtmlFeature
/--
Returns the license information for a feature, given the page's math renderer.
-/
public def licenseInfo (math : MathRenderer) : HtmlFeature → Array LicenseInfo
  | .math => math.licenseInfo
  | .search => #[Licenses.fuzzysort, Licenses.w3Combobox, Licenses.elasticlunr.js]

/--
Returns the CSS file paths that should be referenced in page headers for a feature, given the page's
math renderer.
-/
public def cssFilePaths (math : MathRenderer) : HtmlFeature → Array String
  | .math => math.cssFilePaths
  -- This is handled specially due to the need to generate the search index
  | .search => #[]

/--
Returns the JS file paths and whether they should be deferred, for page headers, given the page's
math renderer.
-/
public def jsFilePaths (math : MathRenderer) : HtmlFeature → Array (String × Bool)
  | .math => math.jsFilePaths
  -- This is handled specially due to the need to generate the search index
  | .search => #[]

/--
Returns the name of the subdirectory of Verso's data files that holds a feature's files, given the
page's math renderer, if the feature has files there. The files are written to a subdirectory with
the same name.
-/
public def dataDirName? (math : MathRenderer) : HtmlFeature → Option String
  | .math => some math.dataDirName
  -- This is handled specially due to the need to generate the search index
  | .search => none

/--
Writes the files for a feature to the destination directory, given the page's math renderer.
-/
public def emitFiles (math : MathRenderer) : HtmlFeature → System.FilePath → IO Unit
  | .math, dir => math.emitFiles dir
  -- This is handled specially due to the need to generate the search index
  | .search, _ => pure ()

end HtmlFeature

namespace HtmlFeatures
/--
No HTML features are enabled.
-/
public def empty : HtmlFeatures := ⟨false, false⟩

public instance : EmptyCollection HtmlFeatures := ⟨.empty⟩

@[simp, grind _=_]
theorem empty_is_empty : empty = {} := by simp [EmptyCollection.emptyCollection]

@[simp, grind =]
private theorem not_empty_hasMath : ({} : HtmlFeatures).hasMath = false := by
  simp [EmptyCollection.emptyCollection, empty]

@[simp, grind =]
private theorem not_empty_hasSearch : ({} : HtmlFeatures).hasSearch = false := by
  simp [EmptyCollection.emptyCollection, empty]

/--
Constructs a singleton set of HTML features.
-/
public def singleton (f : HtmlFeature) : HtmlFeatures :=
  match f with
    | .math => { hasMath := true, hasSearch := false }
    | .search => { hasMath := false, hasSearch := true }

public instance : Singleton HtmlFeature HtmlFeatures where
  singleton x := singleton x

/--
Adds a feature to the feature set.
-/
public def insert (feature : HtmlFeature) (features : HtmlFeatures) : HtmlFeatures :=
  match feature with
  | .math => { features with hasMath := true }
  | .search => { features with hasSearch := true }

public instance : Insert HtmlFeature HtmlFeatures where
  insert x xs := insert x xs

@[simp, grind =]
theorem insert_empty_singleton : ({} : HtmlFeatures).insert f = {f} := by
  cases f <;> simp [insert, Singleton.singleton, singleton]

/--
Converts a feature set into an array of features.
-/
public def toArray (features : HtmlFeatures) : Array HtmlFeature :=
  (if features.hasMath then #[.math] else #[]) ++
  (if features.hasSearch then #[.search] else #[])

/--
Converts an array of features into a feature set.
-/
public def ofArray (features : Array HtmlFeature) : HtmlFeatures :=
  features.foldl (init := {}) (·.insert ·)

/--
Returns a feature set that contains the features in either set.
-/
public def union (fs fs' : HtmlFeatures) : HtmlFeatures :=
  { hasMath := fs.hasMath || fs'.hasMath, hasSearch := fs.hasSearch || fs'.hasSearch }

public instance : Union HtmlFeatures where
  union := union

/--
Returns a feature set that contains the features in both sets.
-/
public def inter (fs fs' : HtmlFeatures) : HtmlFeatures :=
  { hasMath := fs.hasMath && fs'.hasMath, hasSearch := fs.hasSearch && fs'.hasSearch }

public instance : Inter HtmlFeatures where
  inter := inter

/--
The feature set that includes all HTML features.
-/
public def all : HtmlFeatures := ⟨true, true⟩

/--
Checks whether the feature {name}`f` is enabled in {name}`features`.
-/
public def contains (features : HtmlFeatures) (f : HtmlFeature) : Bool :=
  match f with
  | .math => features.hasMath
  | .search => features.hasSearch

/--
{name}`f` is a member of {name}`features`.
-/
public def Mem (features : HtmlFeatures) (f : HtmlFeature) : Prop :=
  features.contains f

public instance : Membership HtmlFeature HtmlFeatures where
  mem fs f := Mem fs f

@[grind _=_]
public theorem mem_iff_contains {fs : HtmlFeatures} {f : HtmlFeature} : f ∈ fs ↔ (fs.contains f = true) := by
  cases fs <;> cases f <;> repeat (cases ‹Bool›) <;>
  simp [contains, Membership.mem, Mem]

@[simp, grind .]
public theorem mem_all {f : HtmlFeature} : f ∈ all := by
  cases f <;> simp [all, Membership.mem, Mem, contains]

@[simp, grind =]
public theorem mem_union {f : HtmlFeature} {fs fs' : HtmlFeatures} :
    f ∈ (fs ∪ fs') ↔ (f ∈ fs) ∨ (f ∈ fs') := by
  simp [Union.union, union]
  cases fs <;> cases fs' <;> cases f <;> repeat (cases ‹Bool›) <;>
  simp [contains, Membership.mem, Mem]

@[simp, grind =]
public theorem union_empty {fs : HtmlFeatures} :
    fs ∪ {} = fs := by
  simp [Union.union, union, EmptyCollection.emptyCollection, empty]

@[simp, grind =]
public theorem empty_union {fs : HtmlFeatures} :
    {} ∪ fs = fs := by
  simp [Union.union, union, EmptyCollection.emptyCollection, empty]

@[simp, grind =]
public theorem union_all {fs : HtmlFeatures} :
    fs ∪ all = all := by
  simp [Union.union, union, all]

@[simp, grind =]
public theorem all_union {fs : HtmlFeatures} :
    all ∪ fs = all := by
  simp [Union.union, union, all]

@[simp, grind =]
public theorem mem_inter {f : HtmlFeature} {fs fs' : HtmlFeatures} :
    f ∈ (fs ∩ fs') ↔ (f ∈ fs) ∧ (f ∈ fs') := by
  simp [Inter.inter, inter]
  cases fs <;> cases fs' <;> cases f <;> repeat (cases ‹Bool›) <;>
  simp [contains, Membership.mem, Mem]

@[simp, grind =]
public theorem inter_empty {fs : HtmlFeatures} :
    fs ∩ {} = {} := by
  simp [Inter.inter, inter, EmptyCollection.emptyCollection, empty]

@[simp, grind =]
public theorem empty_inter {fs : HtmlFeatures} :
    {} ∩ fs = {} := by
  simp [Inter.inter, inter, EmptyCollection.emptyCollection, empty]

@[simp, grind =]
public theorem inter_all {fs : HtmlFeatures} :
    fs ∩ all = fs := by
  simp [Inter.inter, inter, all]

@[simp, grind =]
public theorem all_inter {fs : HtmlFeatures} :
    all ∩ fs = fs := by
  simp [Inter.inter, inter, all]

/--
Membership is decidable.
-/
public instance instDecidableMem : Decidable (Mem fs f) :=
  if h : fs.contains f then
    .isTrue <| by simp [Mem, *]
  else .isFalse <| by simp [Mem, *]

@[inherit_doc instDecidableMem]
public instance instDecidableMembership {f : HtmlFeature} {fs : HtmlFeatures} : Decidable (f ∈ fs) :=
  instDecidableMem

@[simp, grind .]
public theorem all_contains_all (f : HtmlFeature) : all.contains f := by
  cases f <;> simp [all, contains]

public instance : ToJson HtmlFeatures where
  toJson fs := private ToJson.toJson fs.toArray

public instance : FromJson HtmlFeatures where
  fromJson? json := private do
    let arr ← FromJson.fromJson? (α := Array HtmlFeature) json
    return .ofArray arr

public instance [Monad m] : ForIn m HtmlFeatures HtmlFeature where
  forIn fs init step := private ForIn.forIn fs.toArray init step

/--
Writes the files for all enabled features to the destination directory, given the page's math
renderer.
-/
public def emitFiles (features : HtmlFeatures) (math : MathRenderer) (dir : System.FilePath) :
    IO Unit := do
  for f in features do
    f.emitFiles math dir

end HtmlFeatures

/--
A collection of HTML assets that can be initialized in the document's configuration and enlarged
by custom elements during traversal.
-/
public structure HtmlAssets where
  /-- Which bundled features should be included? -/
  -- This default value is overridden in HtmlConfig
  features : HtmlFeatures := .empty
  /-- Extra CSS to be included inline into every `<head>` via `<style>` tags -/
  extraCss : HashSet CSS := {}
  /-- Extra JS to be included inline into every `<head>` via `<script>` tags -/
  extraJs : HashSet JS := {}
  /-- Extra JS to be written to the filesystem in the Verso data directory and loaded by each `<head>` -/
  extraJsFiles : AssetFiles JsFile := {}
  /-- Extra CSS to be written to the filesystem in the Verso data directory and loaded by each `<head>` -/
  extraCssFiles : AssetFiles CssFile := {}
  /-- Extra files to be placed in the Verso data directory -/
  extraDataFiles : AssetFiles DataFile := {}
  /--
  Open-source licenses, to be collected for display in the final document. The licenses of the
  enabled {name (full := HtmlAssets.features)}`features` are added automatically, so they don't need
  to be listed here.
  -/
  licenseInfo : HashSet LicenseInfo := {}
  /--
  The program that renders the page's math when {name}`HtmlFeature.math` is enabled. Defaults to
  KaTeX when {name}`none`.
  -/
  mathRenderer : Option MathRenderer := none
deriving Repr, Inhabited

/--
The program that renders the page's math.
-/
public def HtmlAssets.math (assets : HtmlAssets) : MathRenderer :=
  assets.mathRenderer.getD .katex

/--
Returns the open-source licenses of the assets, including the licenses of the enabled features.
-/
public def HtmlAssets.allLicenseInfo (assets : HtmlAssets) : HashSet LicenseInfo := Id.run do
  let mut licenses := assets.licenseInfo
  for f in assets.features do
    licenses := licenses.insertMany (f.licenseInfo assets.math)
  return licenses

/--
Describes the filenames that are used by files that differ, with the definitions of those files.

There is one message for each such filename, in the order of the filenames. Scripts, source maps,
stylesheets and data files share the filenames of the {lit}`-verso-data` directory, so files of
different kinds with the same filename always conflict.
-/
public def HtmlAssets.conflicts (assets : HtmlAssets) : Array String := Id.run do
  let mut maps : HashMap String (Array (JsSourceMap × TreeSet String)) := {}
  for (js, provenance) in assets.extraJsFiles.entries do
    if let some m := js.sourceMap? then
      maps := maps.alter m.filename fun vs => some <|
        let vs := vs.getD #[]
        match vs.findIdx? (·.1 == m) with
        | some i => vs.modify i fun (m, decls) => (m, decls.insertMany provenance)
        | none => vs.push (m, provenance)
  let mut byName : TreeMap String (Array (String × TreeSet String)) := {}
  for (name, vs) in assets.extraJsFiles.versions do
    byName := add byName name "script" vs.values.toArray
  for (name, vs) in maps do
    byName := add byName name "source map" (vs.map (·.2))
  for (name, vs) in assets.extraCssFiles.versions do
    byName := add byName name "stylesheet" vs.values.toArray
  for (name, vs) in assets.extraDataFiles.versions do
    byName := add byName name "data file" vs.values.toArray
  let mut messages := #[]
  for (name, vs) in byName do
    if vs.size > 1 then
      let lines := vs.toList.map fun (kind, decls) => s!"\n * a {kind} from {describe decls}"
      messages := messages.push (s!"Different files have the filename `{name}`:" ++ String.join lines)
  return messages
where
  add (byName : TreeMap String (Array (String × TreeSet String compare)) compare) (name kind : String)
      (versions : Array (TreeSet String compare)) :=
    byName.alter name fun vs => some <| vs.getD #[] ++ versions.map (kind, ·)
  describe (decls : TreeSet String compare) : String :=
    ", ".intercalate <| decls.toList.map fun s =>
      if s.isEmpty then "unknown provenance" else s!"`{s}`"

/--
Returns all the files that should be written in the {lit}`-verso-data` directory, in the order of
their filenames.

When files conflict, the result has one of them for each filename. {name}`HtmlAssets.conflicts`
describes the conflicts.
-/
public def HtmlAssets.files (assets : HtmlAssets) : Array (String × (String ⊕ ByteArray)) := Id.run do
  let mut out : HashMap String (String ⊕ ByteArray) := {}
  for data in assets.extraDataFiles do
    out := out.insert data.filename (.inr data.contents)
  for css in assets.extraCssFiles do
    out := out.insert css.filename (.inl css.contents.css)
  for js in assets.extraJsFiles do
    if let some m := js.sourceMap? then
      out := out.insert m.filename (.inl m.contents)
  for js in assets.extraJsFiles do
    out := out.insert js.filename (.inl js.contents.js)
  return out.toArray.qsort (·.1 < ·.1)

/--
Emits the extra CSS, JS, and data files to the specified destination directory, ensuring that it
exists.
-/
public def HtmlAssets.writeFiles (assets : HtmlAssets) (destination : System.FilePath) : IO Unit := do
  for (name, content) in assets.files do
    let path := destination / name
    path.parent.forM IO.FS.createDirAll
    match content with
    | .inl string => IO.FS.writeFile path string
    | .inr bytes => IO.FS.writeBinFile path bytes
  assets.features.emitFiles assets.math destination

open Verso.BEq in
public instance : BEq HtmlAssets where
  beq := private ptrEqThen fun
    | { features := features1, extraCss := css1, extraJs := js1, extraJsFiles := jsFiles1, extraCssFiles := cssFiles1, extraDataFiles := data1, licenseInfo := license1, mathRenderer := math1 },
      { features := features2, extraCss := css2, extraJs := js2, extraJsFiles := jsFiles2, extraCssFiles := cssFiles2, extraDataFiles := data2, licenseInfo := license2, mathRenderer := math2 } =>
      features1 == features2 && math1 == math2 &&
      css1.size == css2.size && css1.all css2.contains &&
      js1.size == js2.size && js1.all js2.contains &&
      jsFiles1 == jsFiles2 &&
      cssFiles1 == cssFiles2 &&
      data1 == data2 &&
      license1.size == license2.size && license1.all license2.contains

public instance : ToJson HtmlAssets where
  toJson := private fun
    | { features, extraCss, extraJs, extraJsFiles, extraCssFiles, extraDataFiles, licenseInfo, mathRenderer } =>
      json%{
        "features": $features,
        "mathRenderer": $mathRenderer,
        "extraCss": $extraCss.toArray,
        "extraJs": $extraJs.toArray,
        "extraJsFiles": $extraJsFiles,
        "extraCssFiles": $extraCssFiles,
        "extraDataFiles": $extraDataFiles,
        "licenseInfo": $licenseInfo.toArray
      }

public instance : FromJson HtmlAssets where
  fromJson? v := private do
    let features ← v.getObjValAs? _ "features"
    let extraCss ← HashSet.ofArray <$> v.getObjValAs? (Array CSS) "extraCss"
    let extraJs ← HashSet.ofArray <$> v.getObjValAs? (Array JS) "extraJs"
    let extraJsFiles ← v.getObjValAs? (AssetFiles JsFile) "extraJsFiles"
    let extraCssFiles ← v.getObjValAs? (AssetFiles CssFile) "extraCssFiles"
    let extraDataFiles ← v.getObjValAs? (AssetFiles DataFile) "extraDataFiles"
    let licenseInfo ← HashSet.ofArray <$> v.getObjValAs? (Array LicenseInfo) "licenseInfo"
    let mathRenderer ← v.getObjValAs? _ "mathRenderer"
    return {
      features, extraCss, extraJs, extraJsFiles, extraCssFiles, extraDataFiles, licenseInfo,
      mathRenderer
    }

/--
Combines two sets of HTML assets.

The result keeps every file of both, including files that conflict, so it doesn't depend on the
order of the arguments. When the two choose different math renderers, the result uses MathJax.
-/
public def HtmlAssets.combine (assets moreAssets : HtmlAssets) : HtmlAssets := {
    features := assets.features ∪ moreAssets.features,
    extraCss := assets.extraCss.insertMany moreAssets.extraCss,
    extraJs := assets.extraJs.insertMany moreAssets.extraJs,
    extraJsFiles := assets.extraJsFiles ∪ moreAssets.extraJsFiles
    extraCssFiles := assets.extraCssFiles ∪ moreAssets.extraCssFiles
    extraDataFiles := assets.extraDataFiles ∪ moreAssets.extraDataFiles
    licenseInfo := assets.licenseInfo.insertMany moreAssets.licenseInfo
    mathRenderer :=
      match assets.mathRenderer, moreAssets.mathRenderer with
      | some r, some r' => some (if r == .mathJax || r' == .mathJax then .mathJax else r)
      | r, r' => r <|> r'
  }


/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (List String) (HashSet CSS) where
  coe xs := xs.map CSS.mk |> .ofList

/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (List String) (HashSet JS) where
  coe xs := xs.map JS.mk |> .ofList

/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (List CSS) (HashSet CSS) where
  coe xs := .ofList xs

/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (List JS) (HashSet JS) where
  coe xs := .ofList xs

/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (HashSet String) (HashSet CSS) where
  coe xs := xs.toList.map CSS.mk |> .ofList

/--
This is a legacy coercion for API compatibility.
-/
public instance : Coe (HashSet String) (HashSet JS) where
  coe xs := xs.toList.map JS.mk |> .ofList
