/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Image
public import VersoStem.LengthSyntax
public meta import VersoStem.LengthSyntax
public meta import Verso.Doc.Elab.Inline
meta import Verso.Doc.Elab.Monad
meta import Verso.Doc.Elab.InlineString

set_option doc.verso true

namespace Verso.Stem

open Lean Elab Verso Doc Elab ArgParse

/-- The arguments of the {lit}`image` role. -/
public structure ImageArgs where
  /-- The image's path, relative to the source file. -/
  path : StrLit
  /-- The image's width. -/
  width : Length
  /-- The image's maximum height. -/
  maxHeight : Option (ArgParse.WithSyntax Length)
  /-- CSS declarations that replace the generated inline style. -/
  css : Option String
  /-- {lit}`\includegraphics` options that replace the generated ones. -/
  tex : Option String

public meta instance : FromArgs ImageArgs DocElabM where
  fromArgs :=
    ImageArgs.mk <$> .positional `path .strLit <*> .named `width .length false <*>
      .named `maxHeight (.withSyntax .length) true <*> .named `css .string true <*>
      .named `tex .string true

/-- Syntax for a rational number. -/
meta def quoteRat (k : Rat) : MacroM Term := do
  let num : Term ←
    if k.num ≥ 0 then `(($(quote k.num.toNat) : Int)) else `((-$(quote k.num.natAbs) : Int))
  `(mkRat $num $(quote k.den))

/-- Syntax for a length. -/
meta def quoteLength (x : Length) : MacroM Term := do
  `(({ textWidth := $(← quoteRat x.textWidth), lineWidth := $(← quoteRat x.lineWidth),
       em := $(← quoteRat x.em), ex := $(← quoteRat x.ex), cm := $(← quoteRat x.cm) } : Length))

/--
An image with a size, given as {lit}`{image "plot.png" (width := "0.5textwidth")}[A plot]`.

The path is relative to the source file.

The role's content is the image's alternative text. The width is required. The maximum height is
optional, and it can't use the line width, which CSS measures only in widths. {lit}`css` and
{lit}`tex` replace the generated sizing for one target.
-/
@[role]
public meta def image : RoleExpanderOf ImageArgs
  | {path, width, maxHeight, css, tex}, content => do
    let alt := inlineToString (← getEnv) (mkNullNode content)
    let path ←
      match ← resolveImageFile (← getFileName) path.getString with
      | .ok p => pure p
      | .error msg => throwErrorAt path msg
    if let some h := maxHeight then
      if h.val.lineWidth != 0 then
        throwErrorAt h.syntax "Maximum height settings can't use the line width"
    let maxHeight : Term ←
      match maxHeight with
      | some h => liftMacroM do `(some $(← quoteLength h.val))
      | none => `(none)
    let width ← liftMacroM <| quoteLength width
    ``(Doc.Inline.other
        (Inline.image $(quote alt) $(quote path)
          (some (PictureSize.mk $width $maxHeight $(quote css) $(quote tex))))
        #[])
