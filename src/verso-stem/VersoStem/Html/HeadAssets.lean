/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Output.Html
public import VersoStem.Traverse

set_option doc.verso true
set_option linter.missingDocs true

namespace Verso.Stem
open Verso.Output Html
open Lean (Html)

/--
Orders scripts so that each one comes after the scripts that its {name}`StaticJsFile.after` field
lists.

Scripts keep their relative order otherwise. Scripts whose requirements can't be met, because they
refer to missing scripts or form a cycle, come last.
-/
public partial def sortJs (extraJs : Array (Bool × StaticJsFile)) : Array (Bool × StaticJsFile) :=
  helper #[] extraJs
where
  helper (acc todo : Array (Bool × StaticJsFile)) : Array (Bool × StaticJsFile) :=
    if todo.isEmpty then acc
    else
      let (ok, notYet) := todo.partition (fun f => f.2.after.all (fun f' => acc.any (·.2.filename == f')))
      if ok.isEmpty then acc ++ todo
      else
        helper (acc ++ ok) notYet

/-- The scripts and stylesheets that a page's head refers to, and the inline code that it contains. -/
public structure HeadAssets where
  /-- The paths of script files, each with whether it is deferred, in the order they load. -/
  scripts : Array (String × Bool)
  /-- The paths of stylesheets. -/
  stylesheets : Array String
  /-- Inline stylesheets. -/
  css : Array CSS
  /-- Inline scripts. -/
  js : Array JS

/--
Collects the head assets of a traversed document: the files of its enabled features and of its
extensions, and their inline code.

The data directory is the path that the files are written to, relative to the page, as by
{name}`TraverseState.writeFiles` and {name}`HtmlFeatures.emitFiles`.
-/
public def TraverseState.headAssets (state : TraverseState) (dataDir : String := "-verso-data") :
    HeadAssets :=
  let inData := (s!"{dataDir}/" ++ ·)
  let extraJsFiles :=
    sortJs (state.extraJsFiles.toArray.map (false, ·.toStaticJsFile))
      |>.map fun (_, f) => (inData f.filename, f.defer)
  let featureJsFiles :=
    state.features.toArray.flatMap fun f =>
      (f.jsFilePaths state.math).map fun (name, defer) => (inData name, defer)
  let stylesheets :=
    (state.extraCssFiles.toArray.map (·.filename) ++
        state.features.toArray.flatMap (·.cssFilePaths state.math))
      |>.map inData
  { scripts := featureJsFiles ++ extraJsFiles, stylesheets,
    css := state.extraCss.toArray, js := state.extraJs.toArray }

/-- The tags for the stylesheets and inline styles. -/
public def HeadAssets.stylesHtml (assets : HeadAssets) : Html :=
  html%{
    {assets.stylesheets.map fun href => html%{<link rel="stylesheet" href={href}/>} }
    {assets.css.map (html%{<style>{Html.raw ·.css}</style>})}
  }

/--
The tags for the script files and inline scripts.

An inline script runs after the stylesheets that come before it in the page have loaded.
-/
public def HeadAssets.scriptsHtml (assets : HeadAssets) : Html :=
  let defer := #[("defer", "defer")]
  html%{
    {assets.scripts.map fun (src, d) => html%{<script src={src} {...if d then defer else #[]}></script>} }
    {assets.js.map (html%{<script>{Html.raw ·.js}</script>})}
  }
