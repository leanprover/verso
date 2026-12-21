/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Length

set_option doc.verso true

namespace Verso.Stem

open Lean

/--
The size of a picture: a width and an optional maximum height.

A picture whose width would make it taller than its maximum height is shrunk to fit, keeping its
aspect ratio. Each target can instead be given its own raw sizing, which replaces the sizing that is
generated from the lengths for that target.
-/
public structure PictureSize where
  /-- The picture's width. -/
  width : Length
  /-- The picture's maximum height. -/
  maxHeight : Option Length := none
  /-- CSS declarations that replace the generated inline style, such as {lit}`width: 30vw`. -/
  css : Option String := none
  /--
  {lit}`\includegraphics` options that replace the generated ones, such as {lit}`height=4cm`.
  -/
  tex : Option String := none
deriving DecidableEq, Repr, ToJson, FromJson

namespace PictureSize

/--
The picture's inline CSS style.

A maximum height uses {lit}`object-fit: contain` so the picture keeps its aspect ratio and is
centered in a box that has the given width.
-/
public def cssStyle (size : PictureSize) : String :=
  size.css.getD <|
    match size.maxHeight with
    | none => s!"width: {size.width.toCss}"
    | some h => s!"width: {size.width.toCss}; max-height: {h.toCss}; object-fit: contain"

/--
The picture's {lit}`\includegraphics` options.

A maximum height uses {lit}`keepaspectratio` so the picture fits within both the width and the
height. The {lit}`svg` package's {lit}`\includesvg` keeps the aspect ratio by itself, so
{name}`svg` omits {lit}`keepaspectratio`.
-/
public def texOptions (size : PictureSize) (svg : Bool := false) : String :=
  size.tex.getD <|
    match size.maxHeight with
    | none => s!"width={size.width.toTeX}"
    | some h =>
      s!"width={size.width.toTeX},height={h.toTeX}" ++ (if svg then "" else ",keepaspectratio")
