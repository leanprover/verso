/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Init.System.FilePath
public import Init.System.IO
import Verso.DataDir

set_option doc.verso true

namespace Verso.Genre.Article

/-- One file of a web font, with the weights and style that it provides. -/
public structure WebFont.Face where
  /-- The file's name in the font's directory. -/
  file : String
  /--
  The CSS {lit}`font-weight` that the file covers, which is a single weight or, for a variable
  font, a range such as {lit}`200 900`.
  -/
  weight : String
  /-- Whether the file is the italic. -/
  italic : Bool := false

/-- A font bundled by HTML editions, with its license, from Verso's data files. -/
public structure WebFont where
  /-- The CSS font family name. -/
  family : String
  /-- The font's directory in {lit}`fonts` in Verso's data files. -/
  directory : String
  /-- The font's files. -/
  faces : Array WebFont.Face
  /-- The URL of the font's source. -/
  source : String
  /-- The name of the font's license. -/
  license : String := "SIL Open Font License 1.1"

namespace WebFont

/-- Literata, the body text font. -/
public def literata : WebFont where
  family := "Literata"
  source := "https://github.com/googlefonts/literata"
  directory := "Literata"
  faces := #[
    { file := "Literata.woff2", weight := "200 900" },
    { file := "Literata-Italic.woff2", weight := "200 900", italic := true }
  ]

/-- Fira Sans, the font for structure and interface text. -/
public def firaSans : WebFont where
  family := "Fira Sans"
  source := "https://github.com/mozilla/Fira"
  directory := "FiraSans"
  faces := Id.run do
    let mut faces := #[]
    for (name, weight) in [("Regular", "400"), ("Medium", "500"), ("SemiBold", "600"),
        ("Bold", "700")] do
      let italic := if name == "Regular" then "Italic" else name ++ "Italic"
      faces := faces.push { file := s!"FiraSans-{name}.woff2", weight }
      faces := faces.push { file := s!"FiraSans-{italic}.woff2", weight, italic := true }
    return faces

/-- Iosevka Extended, the code font. -/
public def iosevkaExtended : WebFont where
  family := "Iosevka Extended"
  source := "https://github.com/be5invis/Iosevka"
  directory := "IosevkaExtended"
  faces := #[
    { file := "Iosevka-ExtendedMedium.woff2", weight := "500" },
    { file := "Iosevka-ExtendedMediumItalic.woff2", weight := "500", italic := true },
    { file := "Iosevka-ExtendedBold.woff2", weight := "700" },
    { file := "Iosevka-ExtendedBoldItalic.woff2", weight := "700", italic := true }
  ]

/-- The fonts bundled by HTML editions. -/
public def all : Array WebFont := #[literata, firaSans, iosevkaExtended]

/--
The CSS {lit}`@font-face` rules for the font.

The rules refer to the files at {lit}`url/directory/file`. Here, {name}`url` is the URL of the
directory that {lit}`WebFont.write` writes the fonts to, relative to the stylesheet.
-/
public def fontFaces (font : WebFont) (url : String := "fonts") : String := Id.run do
  let mut css := ""
  for face in font.faces do
    css := css ++ "@font-face {\n" ++
      s!"  font-family: \"{font.family}\";\n" ++
      s!"  src: url(\"{url}/{font.directory}/{face.file}\") format(\"woff2\");\n" ++
      s!"  font-weight: {face.weight};\n" ++
      s!"  font-style: {if face.italic then "italic" else "normal"};\n" ++
      "  font-display: swap;\n" ++
      "}\n"
  return css

/--
Writes the font's directory from Verso's data files to {lit}`dir/directory`.

The directory contains the font's files, its license and a README with its source and version.
-/
public def write (font : WebFont) (dir : System.FilePath) : IO Unit :=
  Verso.copyDataDir ("fonts" / font.directory) (dir / font.directory)
