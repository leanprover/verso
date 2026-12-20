/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Lean.Data.Json
public import Verso.Doc.Elab.Monad
public meta import Verso.Doc.Elab.Inline
meta import Verso.Doc.Elab.Monad
public import VersoStem.Extension

open Lean (Json)

public section

namespace Verso.Stem

/-- The key of the document's image files in the traversal state. -/
abbrev imagesKey : Lean.Name := `Verso.Stem.images

/--
The document's image files, each with its path relative to the project root and its file name in
the output's {lit}`images` directory.
-/
def TraverseState.imageFiles (state : TraverseState) : Array (String × String) :=
  match state.get? imagesKey with
  | some (.ok files) => files
  | _ => #[]

/--
Chooses a file name in the output for the image at {name}`path`. The name is the file's own name,
with a number added in case of filename conflicts.
-/
private def outputName (taken : Array String) (path : String) : String :=
  let file : System.FilePath := path
  let name := file.fileName.getD path
  if !taken.contains name then name else
  let stem := file.fileStem.getD name
  let ext := file.extension.map ("." ++ ·) |>.getD ""
  let rec go (n : Nat) (fuel : Nat) : String :=
    let candidate := s!"{stem}-{n}{ext}"
    match fuel with
    | 0 => candidate
    | fuel + 1 => if taken.contains candidate then go (n + 1) fuel else candidate
  go 2 taken.size

/--
Whether the image at {name}`path` is an SVG file, which is included in TeX output with the
{lit}`svg` package.
-/
def isSvg (path : String) : Bool :=
  (System.FilePath.mk path).extension.map (·.toLower) == some "svg"

/--
An image that is a file in the project, with its alternative text and its path relative to the
project root.

The output refers to the image as a file in an {lit}`images` directory, under the image's own file
name, with a number added when two image files have the same name. HTML shows the image with
{lit}`<img>`, and TeX includes it with {lit}`\includegraphics`, or {lit}`\includesvg` for SVG files.
Genres that use images call {name}`copyImageFiles` to copy them into their output's {lit}`images`
directory.
-/
inline_extension Inline.image (alt : String) (path : String) where
  data := Json.arr #[.str alt, .str path]
  traverse _ data _ := do
    let .arr #[.str _, .str path] := data
      | reportError "Expected two-element JSON for an image"; pure none
    let files := (← get).imageFiles
    unless files.any (·.1 == path) do
      let name := outputName (files.map (·.2)) path
      modify (·.set imagesKey (files.push (path, name)))
      if isSvg path then
        modify (·.addExtensionResources {} ["\\usepackage{svg}"] [])
    pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let .arr #[.str alt, .str path] := data
        | reportError "Expected two-element JSON for an image"; pure .empty
      match (← Doc.Html.HtmlT.state).imageFiles.find? (·.1 == path) with
      | some (_, name) => pure html%{<img src={s!"images/{name}"} alt={alt}/>}
      | none => reportError s!"The image `{path}` wasn't found during traversal"; pure .empty
  toTeX :=
    some <| fun _ _ data _ => do
      let .arr #[.str _, .str path] := data
        | reportError "Expected two-element JSON for an image"; pure .empty
      match (← Doc.TeX.state).imageFiles.find? (·.1 == path) with
      | some (_, name) =>
        let command := if isSvg path then "includesvg" else "includegraphics"
        pure <| .raw s!"\\{command}\{images/{name}}"
      | none => reportError s!"The image `{path}` wasn't found during traversal"; pure .empty

/--
Copies the document's image files from the project into the {lit}`images` directory of
{name}`dir`.
-/
def copyImageFiles (state : TraverseState) (dir : System.FilePath) : IO Unit := do
  let files := state.imageFiles
  if files.isEmpty then return
  IO.FS.createDirAll (dir / "images")
  for (path, name) in files do
    IO.FS.writeBinFile (dir / "images" / name) (← IO.FS.readBinFile path)
