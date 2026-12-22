/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Basic
public import VersoArticle.Templates.Fonts
public import VersoArticle.Abstract

set_option doc.verso true

public section

open Verso.Doc (Part)
open Verso.Stem
open Verso.Output (TeX)

namespace Verso.Genre.Article

/-- The heading commands of a LaTeX article, from the top-level sections down. -/
def articleHeadings : Array String := #["section", "subsection", "subsubsection", "paragraph", "subparagraph"]

/-- A main font size that a LaTeX document class offers as a class option. -/
inductive FontSize where
  | pt8
  | pt9
  | pt10
  | pt11
  | pt12
deriving DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The class option that selects the font size. -/
def FontSize.classOption : FontSize → String
  | .pt8 => "8pt"
  | .pt9 => "9pt"
  | .pt10 => "10pt"
  | .pt11 => "11pt"
  | .pt12 => "12pt"

instance : OfNat FontSize 8 := ⟨.pt8⟩
instance : OfNat FontSize 9 := ⟨.pt9⟩
instance : OfNat FontSize 10 := ⟨.pt10⟩
instance : OfNat FontSize 11 := ⟨.pt11⟩
instance : OfNat FontSize 12 := ⟨.pt12⟩

/-- An article rendered to TeX, in pieces that a template arranges. -/
structure RenderedTeX where
  /-- The article's title. -/
  title : TeX
  /--
  The text of the article's abstract, if present.
  -/
  abstract : Option TeX
  /-- The rest of the article's text before its first section. -/
  body : Array TeX
  /-- The article's sections, with {lit}`\appendix` before the first appendix. -/
  sections : Array TeX
  /-- Additional files that the rendered TeX refers to. -/
  extraFiles : Std.HashMap String String
  /--
  The image files that the rendered TeX includes, each with its path relative to the project root
  and its file name in the {lit}`images` directory.
  -/
  images : Array (String × String)

/--
Joins a TeX document with the article's additional files, such as its BibTeX file.

The result contains all the text that can appear in the typeset document, so templates use it to
find the characters that need fonts.
-/
def RenderedTeX.typesetText (tex : RenderedTeX) (document : TeX) : String :=
  tex.extraFiles.fold (init := document.asString) fun out _ content => out ++ "\n" ++ content

open Verso.Output.TeX in
/--
Renders an article to TeX. The abstract at the start of the article's text is rendered separately,
so that templates can place it where their document class requires.

When the article cites works and has no bibliography section, the bibliography command of the
{name}`renderer` follows the last section before the appendices.
-/
def renderArticleTeX
    (doc : Part Article) (state : TraverseState) (renderer : Citation.Renderer := .default)
    : BuildM RenderedTeX := do
  let appendixErrors := appendixProblems doc
  unless appendixErrors.isEmpty do
    throw <| .userError <| "\n".intercalate appendixErrors.toList
  let opts : Doc.TeX.Options Article := {
    headerLevels := articleHeadings
    headerLevel := some ⟨0, by decide⟩
  }
  let (abstract, doc) :=
    match extractAbstract doc with
    | some (a, rest) => (some a, rest)
    | none => (none, doc)
  let act : Doc.TeX.TeXT Article BuildM (TeX × Option TeX × Array TeX × Array TeX) := do
    let title ← doc.titleToTeX
    let abstract ←
      abstract.mapM fun
        | .other _ content => TeX.seq <$> content.mapM (·.toTeX)
        | b => b.toTeX
    let body ← doc.content.mapM (·.toTeX)
    let sections ← doc.subParts.mapM (·.toTeX none)
    pure (title, abstract, body, sections)
  let ((title, abstract, body, sections), out) ← act (opts, {}, state, {}) {}
  -- A bibliography section in the document already contains the bibliography. Traversal has
  -- removed the draft-only content that isn't shown, so draft-only content here is shown.
  let bibliography : Array TeX :=
    if Citation.citedCount state == 0 || Citation.partHasBibliography doc (draft := true) then
      #[]
    else
      (renderer.tex?.map (·.bibliography)).toArray
  -- `\appendix` switches TeX to lettered sections for the rest of the document.
  let sections :=
    match doc.subParts.findIdx? (·.metadata.any (·.appendix)) with
    | some i => sections.extract 0 i ++ bibliography ++ #[\TeX{\appendix}] ++ sections.extract i
    | none => sections ++ bibliography
  return {
    title
    abstract
    body
    sections
    extraFiles := out.extraFiles
    images := state.imageFiles
  }

open Verso.Output.TeX in
/--
The packages that select a pdfLaTeX document's fonts: UTF-8 input and the {lit}`T1` encoding,
followed by the class-specific font packages.

For other engines, this is empty because they use {name}`fontSetup`.
-/
def pdfLaTeXFonts (engine : TeXEngine) (fontPackages : List String) : TeX :=
  if engine == .pdflatex then
    .seq <| (["\\usepackage[utf8]{inputenc}", "\\usepackage[T1]{fontenc}"] ++ fontPackages).toArray.map
      (.raw <| · ++ "\n")
  else .empty

/--
The definition of {lit}`\LeanVerb`, which shows inline code.

The command sets the flag that tells the character declarations that they are in code.
-/
def leanVerbDefinition : TeX :=
  .raw "\\CustomVerbatimCommand{\\LeanVerb}{Verb}{commandchars=\\\\\\{\\},breaklines=true,formatcom=\\versocodetrue}\n"

/--
Writes a TeX document as {lit}`main.tex` in a directory, with its additional files, fonts and
images, and returns the path of {lit}`main.tex`.

Each image is copied into the directory's {lit}`images` subdirectory under its output name. A
{lit}`latexmkrc` in the directory makes {lit}`latexmk` use the document's engine. When an image is
an SVG file, the {lit}`latexmkrc` also turns on shell escape. The first line of {lit}`main.tex` is
a {lit}`% !TEX program` comment that tells TeX editors which engine to use.
-/
def writeTeX (outDir : System.FilePath) (engine : TeXEngine) (document : TeX)
    (extraFiles : Std.HashMap String String) (fontFiles : Array (String × ByteArray) := #[])
    (images : Array (String × String) := #[]) :
    IO System.FilePath := do
  IO.FS.createDirAll outDir
  for (file, content) in extraFiles do
    IO.FS.writeFile (outDir / file) content
  if !images.isEmpty then
    IO.FS.createDirAll (outDir / "images")
    for (path, name) in images do
      IO.FS.writeBinFile (outDir / "images" / name) (← IO.FS.readBinFile path)
  for (file, content) in fontFiles do
    let path := outDir / file
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeBinFile path content
  let shellEscape := if images.any (isSvg ·.1) then "set_tex_cmds('-shell-escape %O %S');\n" else ""
  IO.FS.writeFile (outDir / "latexmkrc") s!"$pdf_mode = {engine.latexmkMode};\n{shellEscape}"
  let file := outDir / "main.tex"
  IO.FS.writeFile file s!"% !TEX program = {engine.program}\n{document.asString}"
  return file
