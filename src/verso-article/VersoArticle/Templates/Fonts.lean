/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Templates.Basic
public import VersoStem.UnicodeTeX
import Verso.DataDir
public meta import Lean.Elab.Term

set_option doc.verso true

public section

open Lean (ToJson FromJson)
open Verso.Stem

namespace Verso.Genre.Article

/-- A TeX engine that compiles an edition's LaTeX. -/
inductive TeXEngine where
  /--
  pdfLaTeX, which uses the document class's own fonts and shows other characters with math symbols.
  -/
  | pdflatex
  /-- XeLaTeX, which uses OpenType fonts. -/
  | xelatex
  /-- LuaLaTeX, which uses OpenType fonts. -/
  | lualatex
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The engine's program name, as {lit}`latexmk` and TeX editors know it. -/
def TeXEngine.program : TeXEngine → String
  | .pdflatex => "pdflatex"
  | .xelatex => "xelatex"
  | .lualatex => "lualatex"

/-- The {lit}`latexmk` PDF mode that selects the engine. -/
def TeXEngine.latexmkMode : TeXEngine → Nat
  | .pdflatex => 1
  | .xelatex => 5
  | .lualatex => 4

/-- Where an edition's font comes from. -/
inductive FontSource where
  /-- A font that ships with TeX Live in the given package. -/
  | texLive (package : String)
  /--
  A font that Verso bundles in the given directory. Editions that use the font copy the directory
  into their {lit}`fonts` directory.
  -/
  | bundled (directory : String)
  /--
  A font whose files are in a directory of the project, for a font that isn't part of TeX Live.
  Editions that use the font copy its files into their {lit}`fonts` directory.

  The path is relative to the project's root. Use {lit}`font_file "dir"` to indicate the directory
  relative to the Lean file instead.
  -/
  | projectFile (path : System.FilePath)
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- An OpenType font for XeLaTeX and LuaLaTeX. -/
structure Font where
  /-- The font's name, for messages. -/
  name : String
  /-- Where the font comes from. -/
  source : FontSource
  /-- The file of the regular style. -/
  regular : String
  /-- The file of the bold style, if the font has one. -/
  bold : Option String := none
  /-- The file of the italic style, if the font has one. -/
  italic : Option String := none
  /-- The file of the bold italic style, if the font has one. -/
  boldItalic : Option String := none
  /-- Additional {lit}`fontspec` features, such as {lit}`StylisticSet=3`. -/
  features : List String := []
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The files of the font's styles. -/
def Font.files (font : Font) : List String :=
  font.regular :: (font.bold.toList ++ font.italic.toList ++ font.boldItalic.toList)

/--
The fonts that show one kind of text, such as prose or code.

A character is shown in the first font of the cascade that has it.
-/
structure FontCascade where
  /-- The font that replaces the document class's own font, if any. -/
  primary : Option Font := none
  /--
  The fonts for characters that the primary font lacks, in order. They are scaled to the primary
  font's x-height.
  -/
  fallbacks : List Font := []
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- The fonts of an edition that XeLaTeX or LuaLaTeX compiles. -/
structure Fonts where
  /-- The fonts for prose. -/
  text : FontCascade := {}
  /-- The fonts for code. -/
  code : FontCascade := {}
deriving BEq, Repr, Inhabited, ToJson, FromJson

namespace Font

/-- JuliaMono, a monospace font that covers the characters of Lean code. -/
def juliaMono : Font where
  name := "JuliaMono"
  source := .texLive "juliamono"
  regular := "JuliaMono-Regular.ttf"
  bold := "JuliaMono-Bold.ttf"
  italic := "JuliaMono-RegularItalic.ttf"
  boldItalic := "JuliaMono-BoldItalic.ttf"

/-- DejaVu Sans Mono. -/
def dejaVuSansMono : Font where
  name := "DejaVu Sans Mono"
  source := .texLive "dejavu"
  regular := "DejaVuSansMono.ttf"
  bold := "DejaVuSansMono-Bold.ttf"
  italic := "DejaVuSansMono-Oblique.ttf"
  boldItalic := "DejaVuSansMono-BoldOblique.ttf"

/-- DejaVu Sans, which has many symbols that math fonts lack. -/
def dejaVuSans : Font where
  name := "DejaVu Sans"
  source := .texLive "dejavu"
  regular := "DejaVuSans.ttf"

/-- Inconsolata LGC, which Verso bundles. -/
def inconsolataLGC : Font where
  name := "Inconsolata LGC"
  source := .bundled "InconsolataLGC"
  regular := "Inconsolata-LGC.otf"
  bold := "Inconsolata-LGC-Bold.otf"
  italic := "Inconsolata-LGC-Italic.otf"
  boldItalic := "Inconsolata-LGC-BoldItalic.otf"

/-- Latin Modern Math. -/
def latinModernMath : Font where
  name := "Latin Modern Math"
  source := .texLive "lm-math"
  regular := "latinmodern-math.otf"

/-- Libertinus Math, the math font of {lit}`acmart`. -/
def libertinusMath : Font where
  name := "Libertinus Math"
  source := .texLive "libertinus-fonts"
  regular := "LibertinusMath-Regular.otf"

/-- STIX Two Math. -/
def stixTwoMath : Font where
  name := "STIX Two Math"
  source := .texLive "stix2-otf"
  regular := "STIXTwoMath-Regular.otf"

end Font

/--
Fonts for document classes that use Computer Modern: Latin Modern from the class, Latin Modern Math
for symbols, and fonts with broad coverage for the rest.
-/
def Fonts.computerModern : Fonts where
  text.fallbacks := [.latinModernMath, .stixTwoMath, .dejaVuSans]
  code.fallbacks := [.latinModernMath, .juliaMono]

/--
Fonts for {lit}`acmart`: its Libertine text and Libertinus Math, and Inconsolata LGC for code.

{lit}`acmart` sets Inconsolata with {lit}`StylisticSet=3`, which gives it straight quotation marks.
Stylistic sets differ between fonts, and in Inconsolata LGC set 3 is a pedantic style for composed
letters. Inconsolata LGC has straight quotation marks by default, so it needs no features.
-/
def Fonts.acmart : Fonts where
  text.fallbacks := [.libertinusMath, .stixTwoMath, .dejaVuSans]
  code := { primary := Font.inconsolataLGC, fallbacks := [.juliaMono, .dejaVuSansMono] }

/-- The setup of an edition's fonts and characters, and the font files that it uses. -/
structure FontSetup where
  /-- The preamble's definitions. -/
  preamble : String
  /-- Files to write next to the document, by path. -/
  files : Array (String × ByteArray) := #[]

/-- The characters of a text that need a declaration, in order. -/
private def declaredChars (text : String) : Array Char :=
  let chars := text.foldl (init := (∅ : Std.HashSet Char)) fun s c =>
    if UnicodeTeX.latexSupports c then s else s.insert c
  chars.toArray.qsort (·.val < ·.val)

/--
Whether a character is a variation selector.

A variation selector chooses between the text and emoji forms of the character before it. TeX
output omits variation selectors so that every character appears in its text form.
-/
private def isVariationSelector (c : Char) : Bool :=
  0xFE00 ≤ c.val && c.val ≤ 0xFE0F

/-- A character's code as a TeX number. -/
private def hexCode (c : Char) : String :=
  let digits := (Nat.toDigits 16 c.val.toNat).map Char.toUpper
  String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

/--
The directory in the edition's {lit}`fonts` directory into which the font files will be copied, if
any.
-/
private def Font.copiedDirectory (font : Font) : Option String :=
  match font.source with
  | .bundled dir => some dir
  | .projectFile path =>
    -- The hash of the project-relative path keeps directories with the same name apart, and it is
    -- the same on every machine.
    let key := "/".intercalate path.components
    let digits := Nat.toDigits 16 (hash key).toNat |>.take 8
    some s!"{path.fileName.getD "font"}-{String.ofList digits}"
  | .texLive _ => none

/-- The {lit}`fontspec` options of a font. -/
private def fontOptions (font : Font) (extra : List String) : String :=
  let path := match font.copiedDirectory with
    | some dir => [s!"Path=fonts/{dir}/"]
    | none => []
  let styles :=
    (font.bold.map (s!"BoldFont={·}")).toList ++ (font.italic.map (s!"ItalicFont={·}")).toList ++
    (font.boldItalic.map (s!"BoldItalicFont={·}")).toList
  ", ".intercalate (path ++ styles ++ extra ++ font.features)

/-- A {lit}`fontspec` font command with its options. -/
private def fontCommand (command : String) (font : Font) (extra : List String := []) : String :=
  let opts := fontOptions font extra
  if opts.isEmpty then s!"{command}\{{font.regular}}" else s!"{command}\{{font.regular}}[{opts}]"

/-- The name of the TeX command for the {lean}`i`th fallback of a cascade. -/
private def fallbackName (kind : String) (i : Nat) : String :=
  "\\verso" ++ kind ++ "fallback" ++ String.singleton (Char.ofNat ('A'.toNat + i))

/--
TeX that shows the character whose code is {lit}`#1` in the first of the fallback fonts that has it.
-/
private def cascadeTeX (kind : String) (count : Nat) : String :=
  let tests := (List.range count).map fun i =>
    s!"{fallbackName kind i}\\iffontchar\\font#1\\relax\\char#1\\relax\\else"
  String.join tests ++ "\\versomissing{#1}" ++ String.join (List.replicate count "\\fi")

/--
The fonts of both cascades: the text cascade's fonts followed by the code cascade's, each with its
primary font before its fallbacks.
-/
def Fonts.all (fonts : Fonts) : List Font :=
  fonts.text.primary.toList ++ fonts.text.fallbacks ++ fonts.code.primary.toList ++ fonts.code.fallbacks

/--
Reports an error for each font from TeX Live that isn't installed.
-/
private def checkTeXLiveFonts (fonts : List Font) : BuildM Unit := do
  let wanted := fonts.filter (·.source matches .texLive _)
  let files := (wanted.flatMap (·.files)).eraseDups
  if files.isEmpty then return
  let out ← try
      IO.Process.output { cmd := "kpsewhich", args := files.toArray }
    catch _ =>
      reportWarning "The fonts weren't checked, because `kpsewhich` isn't available."
      return
  let found := (out.stdout.splitOn "\n").filterMap (System.FilePath.mk · |>.fileName)
  for font in wanted do
    let .texLive package := font.source | continue
    let missing := font.files.filter (!found.contains ·)
    unless missing.isEmpty do
      let names := ", ".intercalate (missing.map (s!"`{·}`"))
      reportError s!"The font {font.name} isn't installed, because TeX Live can't find {names}. \
        It is in the TeX Live package `{package}`, which `tlmgr install {package}` installs."

/--
The files that an edition copies for its bundled fonts and its fonts from the project.
-/
private def copiedFontFiles (fonts : List Font) : BuildM (Array (String × ByteArray)) := do
  let mut files := #[]
  for font in fonts do
    match font.source with
    | .bundled dir =>
      let src := (← Verso.dataDir) / "fonts" / dir
      for file in ← src.walkDir do
        unless ← file.isDir do
          let rel := "/".intercalate (file.components.drop src.components.length)
          files := files.push (s!"fonts/{dir}/{rel}", ← IO.FS.readBinFile file)
    | .projectFile path =>
      let some dir := font.copiedDirectory | continue
      for file in font.files do
        let source := path / file
        if ← source.pathExists then
          files := files.push (s!"fonts/{dir}/{file}", ← IO.FS.readBinFile source)
        else
          reportError s!"The font {font.name} is missing its file `{source}`."
    | .texLive _ => pure ()
  -- A font can appear in more than one cascade, and fonts can share a directory.
  return files.foldl (init := #[]) fun acc f => if acc.any (·.1 == f.1) then acc else acc.push f

/-- The setup for XeLaTeX and LuaLaTeX. -/
private def openTypeSetup (fonts : Fonts) (text : String) : FontSetup := Id.run do
  let mut lines : Array String := #["\\usepackage{fontspec}", "\\usepackage{newunicodechar}"]
  if let some f := fonts.text.primary then lines := lines.push (fontCommand "\\setmainfont" f)
  if let some f := fonts.code.primary then lines := lines.push (fontCommand "\\setmonofont" f)
  for h : i in [0:fonts.text.fallbacks.length] do
    let f := fonts.text.fallbacks[i]
    lines := lines.push (fontCommand ("\\newfontfamily" ++ fallbackName "text" i) f ["Scale=MatchLowercase"])
  -- fontspec scales to the main font's x-height, so code fallbacks get a scale that is computed
  -- from the mono font.
  lines := lines.push r"\newcommand\versocodefallbackfamily[3]{%
  \begingroup\ttfamily\xdef\versocodexheight{\the\fontdimen5\font}\endgroup
  \newfontfamily#1{#2}[#3]%
  \begingroup#1\xdef\versocodescale{\fpeval{(\versocodexheight)/(\the\fontdimen5\font)}}\endgroup
  \setfontfamily#1{#2}[#3, Scale=\versocodescale]}"
  for h : i in [0:fonts.code.fallbacks.length] do
    let f := fonts.code.fallbacks[i]
    lines := lines.push s!"\\versocodefallbackfamily{fallbackName "code" i}\{{f.regular}}\{{fontOptions f []}}"
  lines := lines ++ #[
    r"\newif\ifversocode",
    r"\newcommand\versomissing[1]{\fbox{\tiny U+\number#1}}",
    "\\newcommand\\versotextchar[1]{\\iffontchar\\font#1\\relax\\char#1\\relax\\else{" ++
      cascadeTeX "text" fonts.text.fallbacks.length ++ "}\\fi}",
    "\\newcommand\\versocodechar[1]{\\iffontchar\\font#1\\relax\\char#1\\relax\\else" ++
      "\\makebox[\\fontcharwd\\font`x][c]{" ++ cascadeTeX "code" fonts.code.fallbacks.length ++ "}\\fi}",
    r"\newcommand\versochar[1]{\ifversocode\versocodechar{#1}\else\versotextchar{#1}\fi}",
    r"\AtBeginDocument{\ifdefined\pdfstringdefDisableCommands\pdfstringdefDisableCommands{\def\versochar#1{\Uchar#1 }}\fi}"
  ]
  for c in declaredChars text do
    if isVariationSelector c then
      lines := lines.push s!"\\newunicodechar\{{c}}\{}"
    else
      lines := lines.push s!"\\newunicodechar\{{c}}\{\\versochar\{\"{hexCode c}}}"
  return { preamble := "\n".intercalate lines.toList }

/-- The setup for pdfLaTeX. Characters that the table lacks produce warnings. -/
private def pdfSetup (text : String) : BuildM FontSetup := do
  let mut lines : Array String := #[
    r"\newif\ifversocode",
    r"\newcommand\versosymbol[1]{\ifversocode\makebox[\fontcharwd\font`x][c]{\ensuremath{#1}}\else\ensuremath{#1}\fi}",
    r"\newcommand\versomissing[1]{\fbox{\tiny U+#1}}"
  ]
  let mut amssymb := false
  let mut unknown := #[]
  let mut declarations := #[]
  for c in declaredChars text do
    if isVariationSelector c then
      declarations := declarations.push s!"\\DeclareUnicodeCharacter\{{hexCode c}}\{}"
      continue
    match UnicodeTeX.table[c]? with
    | some r =>
      amssymb := amssymb || r.amssymb
      declarations := declarations.push s!"\\DeclareUnicodeCharacter\{{hexCode c}}\{\\versosymbol\{{r.math}}}"
    | none =>
      unknown := unknown.push c
      declarations := declarations.push s!"\\DeclareUnicodeCharacter\{{hexCode c}}\{\\versomissing\{{hexCode c}}}"
  if amssymb then
    -- Some classes provide these symbols with fonts that clash with amssymb.
    lines := lines.push r"\makeatletter\@ifundefined{mathbb}{\usepackage{amssymb}}{}\makeatother"
  unless unknown.isEmpty do
    let described := ", ".intercalate (unknown.toList.map fun c => s!"“{c}” (U+{hexCode c})")
    reportWarning s!"pdfLaTeX can't show these characters, which appear as placeholders: {described}. \
      XeLaTeX and LuaLaTeX can show them with suitable fonts."
  return { preamble := "\n".intercalate (lines ++ declarations).toList }

/--
The preamble definitions that show the characters of a document's text with an engine, and the font
files that it needs.

The text is the rendered document, which determines the characters that need declarations. For
XeLaTeX and LuaLaTeX, using a font from TeX Live that isn't installed is an error.
-/
def fontSetup (engine : TeXEngine) (fonts : Fonts) (text : String) : BuildM FontSetup :=
  match engine with
  | .pdflatex => pdfSetup text
  | .xelatex | .lualatex => do
    checkTeXLiveFonts fonts.all
    return { openTypeSetup fonts text with files := ← copiedFontFiles fonts.all }

/--
The font directory at a path relative to the Lean file, as a {name}`FontSource`.

The directory must exist and be inside the project when the file is elaborated. The source saves its
path relative to the project's root.
-/
syntax:max (name := fontFile) "font_file " str : term

open Lean Elab Term in
@[term_elab fontFile]
meta def elabFontFile : TermElab := fun stx _ => do
  let `(font_file $path:str) := stx | throwUnsupportedSyntax
  let relative : System.FilePath := path.getString
  if relative.isAbsolute then
    throwErrorAt path "The font directory `{relative}` must be relative to the Lean file."
  let some srcDir := (System.FilePath.mk (← getFileName)).parent
    | throwErrorAt path "The directory of the Lean file is unknown."
  let dir : System.FilePath := srcDir / relative
  unless ← dir.isDir do
    throwErrorAt path "The font directory `{dir}` doesn't exist."
  let dir ← IO.FS.realPath dir
  let root ← IO.FS.realPath (← IO.currentDir)
  let some inProject := (dir.components.drop root.components.length) |> fun rest =>
      if root.components.isPrefixOf dir.components then some rest else none
    | throwErrorAt path "The font directory `{dir}` must be inside the project `{root}`."
  let inProject := mkApp (.const ``System.FilePath.mk []) (mkStrLit ("/".intercalate inProject))
  return mkApp (.const ``FontSource.projectFile []) inProject

