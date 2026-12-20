/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoArticle

open Errata
open Verso.Genre.Article

namespace Verso.Tests.VersoArticle.WebFonts

/-! Tests for the fonts that HTML editions bundle. -/

/--
Writing each bundled web font produces every one of its faces' files, together with its license and
its README.
-/
@[test]
def writesFacesAndLicenses : Test := IO.FS.withTempDir fun dir => do
  for font in WebFont.all do
    font.write dir
    let fontDir := dir / font.directory
    for face in font.faces do
      assertTrue (← (fontDir / face.file).pathExists) s!"{font.family} lacks the face {face.file}"
    let files := (← fontDir.readDir).map (·.fileName)
    assertTrue (files.any (·.startsWith "LICENSE")) s!"{font.family} lacks its license"
    assertTrue (files.contains "README.md") s!"{font.family} lacks its README"

/--
info: @font-face {
  font-family: "Literata";
  src: url("fonts/Literata/Literata.woff2") format("woff2");
  font-weight: 200 900;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: "Literata";
  src: url("fonts/Literata/Literata-Italic.woff2") format("woff2");
  font-weight: 200 900;
  font-style: italic;
  font-display: swap;
}
-/
#test_msgs in
#eval IO.print WebFont.literata.fontFaces
