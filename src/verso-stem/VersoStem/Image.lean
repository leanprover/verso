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
public import VersoStem.PictureSize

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
with a number added when another image has the name. Names are compared modulo ASCII case so the
output works on file systems that ignore case.
-/
private def outputName (taken : Array String) (path : String) : String :=
  let file : System.FilePath := path
  let name := file.fileName.getD path
  let isTaken (candidate : String) := taken.any (·.toLower == candidate.toLower)
  if !isTaken name then name else
  let stem := file.fileStem.getD name
  let ext := file.extension.map ("." ++ ·) |>.getD ""
  let rec go (n : Nat) (fuel : Nat) : String :=
    let candidate := s!"{stem}-{n}{ext}"
    match fuel with
    | 0 => candidate
    | fuel + 1 => if isTaken candidate then go (n + 1) fuel else candidate
  go 2 taken.size

/--
Whether the image at {name}`path` is an SVG file, which is included in TeX output with the
{lit}`svg` package.
-/
def isSvg (path : String) : Bool :=
  (System.FilePath.mk path).extension.map (·.toLower) == some "svg"

/--
The stylesheet for images. It registers {lit}`--verso-text-width`, which sized images use for the
text width, and keeps images without a size within the line.
-/
def imagesCssFile : CssFile where
  filename := "verso-images.css"
  contents := CSS.mk
    r#"/* The width of the text column, which lengths use for the text width. Genres must set it to
   100cqi on the children of its text column, where that column is the nearest size container.
   Because the property is registered as a length, the computed value is inherited as a fixed
   length and so containers nested in the column don't interfere. */
@property --verso-text-width {
    syntax: "<length>";
    inherits: true;
    initial-value: 0px;
}

/* Images without sizes keep their natural sizes, at most the width of the line. */
img.verso-image:not([style]) {
    max-width: 100%;
    height: auto;
}
"#

/--
An image that is a file in the project, with its alternative text, its path relative to the project
root, and an optional size.

The output refers to the image as a file in an {lit}`images` directory, under the image's own file
name, with a number added when two image files have the same name. HTML shows the image with
{lit}`<img>`, and TeX includes it with {lit}`\includegraphics`, or {lit}`\includesvg` for SVG files.
An image without a size keeps its natural size, at most the width of the line. Genres that use
images call {name}`copyImageFiles` to copy them into their output's {lit}`images` directory.
-/
inline_extension Inline.image (alt : String) (path : String) (size : Option PictureSize := none) where
  data := Json.mkObj <| [("alt", .str alt), ("path", .str path)] ++
    (size.map (("size", Lean.toJson ·))).toList
  traverse _ data _ := do
    let .ok path := data.getObjValAs? String "path"
      | reportError "Expected an image's path in its JSON"; pure none
    let files := (← get).imageFiles
    unless files.any (·.1 == path) do
      let name := outputName (files.map (·.2)) path
      modify (·.set imagesKey (files.push (path, name)))
    let packages := (if isSvg path then ["\\usepackage{svg}"] else []) ++ ["\\usepackage{adjustbox}"]
    modify (·.addExtensionResources { extraCssFiles := .ofArray #[imagesCssFile] } packages [])
    pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let (.ok alt, .ok path) := (data.getObjValAs? String "alt", data.getObjValAs? String "path")
        | reportError "Expected an image's alternative text and path in its JSON"; pure .empty
      let size? := (data.getObjValAs? PictureSize "size").toOption
      match (← Doc.Html.HtmlT.state).imageFiles.find? (·.1 == path) with
      | some (_, name) =>
        match size? with
        | none => pure html%{<img class="verso-image" src={s!"images/{name}"} alt={alt}/>}
        | some size =>
          pure html%{<img class="verso-image" src={s!"images/{name}"} alt={alt} style={size.cssStyle}/>}
      | none => reportError s!"The image `{path}` wasn't found during traversal"; pure .empty
  toTeX :=
    some <| fun _ _ data _ => do
      let .ok path := data.getObjValAs? String "path"
        | reportError "Expected an image's path in its JSON"; pure .empty
      let size? := (data.getObjValAs? PictureSize "size").toOption
      match (← Doc.TeX.state).imageFiles.find? (·.1 == path) with
      | some (_, name) =>
        let svg := isSvg path
        let command := if svg then "includesvg" else "includegraphics"
        match size? with
        | none =>
          pure <| .raw s!"\\adjustbox\{max width=\\linewidth}\{\\{command}\{images/{name}}}"
        | some size => pure <| .raw s!"\\{command}[{size.texOptions svg}]\{images/{name}}"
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
