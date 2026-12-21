/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.ToExpr
public import Lean.Data.Json.FromToJson
import Lean.Data.Json.Elab

set_option doc.verso true

namespace Verso.Stem

open Lean

/--
A length that can be used to control the sizing of images or other visual aids. Lengths mix physical
units (centimeters), font-relative units (ems and exes), and layout-relative units (text width and
line width). A length is a linear combination of these units.

Length literals in Lean code are written using the {lit}`length%(...)` syntax, such as
{lit}`length%(0.9textwidth - 1cm)`.
-/
public structure Length where
  /-- The multiple of the text block's width. -/
  textWidth : Rat := 0
  /-- The multiple of the current line's width. -/
  lineWidth : Rat := 0
  /-- The multiple of the font's em. -/
  em : Rat := 0
  /-- The multiple of the font's ex. -/
  ex : Rat := 0
  /-- The physical amount, in centimeters. -/
  cm : Rat := 0
deriving DecidableEq, Hashable, Inhabited, Repr

namespace Length

public instance : Add Length where
  add x y := {
    textWidth := x.textWidth + y.textWidth
    lineWidth := x.lineWidth + y.lineWidth
    em := x.em + y.em
    ex := x.ex + y.ex
    cm := x.cm + y.cm
  }

public instance : HMul Rat Length Length where
  hMul k x := {
    textWidth := k * x.textWidth
    lineWidth := k * x.lineWidth
    em := k * x.em
    ex := k * x.ex
    cm := k * x.cm
  }

public instance : HMul Nat Length Length where
  hMul n x := (n : Rat) * x

public instance : HMul Int Length Length where
  hMul n x := (n : Rat) * x

public instance : SMul Rat Length := ⟨(· * ·)⟩

public instance : SMul Nat Length := ⟨(· * ·)⟩

public instance : SMul Int Length := ⟨(· * ·)⟩

@[simp]
public theorem rat_smul_eq_mul (k : Rat) (x : Length) : k • x = k * x := rfl

@[simp]
public theorem nat_smul_eq_mul (n : Nat) (x : Length) : n • x = n * x := rfl

@[simp]
public theorem int_smul_eq_mul (n : Int) (x : Length) : n • x = n * x := rfl

@[simp]
public theorem nat_mul_eq_rat_mul (n : Nat) (x : Length) : n * x = (n : Rat) * x := rfl

@[simp]
public theorem int_mul_eq_rat_mul (n : Int) (x : Length) : n * x = (n : Rat) * x := rfl

public instance : Neg Length where
  neg x := (-1 : Rat) * x

public instance : Sub Length where
  sub x y := x + -y

public instance : OfNat Length 0 := ⟨{}⟩

public instance : ToExpr Length where
  toTypeExpr := mkConst ``Length
  toExpr x :=
    mkAppN (mkConst ``Length.mk)
      #[toExpr x.textWidth, toExpr x.lineWidth, toExpr x.em, toExpr x.ex, toExpr x.cm]

public instance : ToJson Length where
  toJson x :=
    letI : ToJson Rat := ⟨fun k => .arr #[toJson k.num, toJson k.den]⟩
    json% {
      "textWidth": $x.textWidth,
      "lineWidth": $x.lineWidth,
      "em": $x.em,
      "ex": $x.ex,
      "cm": $x.cm
    }

public instance : FromJson Length where
  fromJson? v := do
    return {
      textWidth := ← rat (← v.getObjVal? "textWidth")
      lineWidth := ← rat (← v.getObjVal? "lineWidth")
      em := ← rat (← v.getObjVal? "em")
      ex := ← rat (← v.getObjVal? "ex")
      cm := ← rat (← v.getObjVal? "cm")
    }
where
  rat : Json → Except String Rat
    | .arr #[num, den] => do
      let den : Nat ← fromJson? den
      if den = 0 then throw "Expected a nonzero denominator"
      return mkRat (← fromJson? num) den
    | other => throw s!"Expected a numerator and a denominator, got {other.compress}"

/--
The factor that {name}`base` is multiplied by to give {name}`x`, if there is one.

There is a factor when the two lengths are parallel, such as {lit}`2cm` and {lit}`5mm`, or
{lit}`0.3textwidth + 1cm` and {lit}`0.6textwidth + 2cm`. A zero base has no factor.
-/
public def ratio? (x base : Length) : Option Rat :=
  let pairs := [
    (x.textWidth, base.textWidth), (x.lineWidth, base.lineWidth), (x.em, base.em),
    (x.ex, base.ex), (x.cm, base.cm)
  ]
  match pairs.find? (·.2 != 0) with
  | none => none
  | some (a, b) =>
    let k := a / b
    if pairs.all fun (a, b) => a == k * b then some k else none

/-- Converts {name}`k` to a decimal string, rounded to five places without trailing zeros. -/
public def decimal (k : Rat) : String :=
  let scale : Nat := 100000
  let n := ((if k < 0 then -k else k) * scale + 1 / 2).floor.toNat
  let sign := if k < 0 && n != 0 then "-" else ""
  let frac := toString (n % scale)
  let frac := "".pushn '0' (5 - frac.length) ++ frac
  let frac := (frac.dropEndWhile '0').toString
  sign ++ toString (n / scale) ++ (if frac.isEmpty then "" else "." ++ frac)

/--
Joins terms into a sum, where each term is a coefficient and a function that writes a positive
coefficient together with its unit. Terms whose coefficients round to zero are omitted.
-/
def sum (terms : List (Rat × (String → String))) : Option String :=
  let terms := terms.filter fun (k, _) => decimal k != "0"
  match terms with
  | [] => none
  | (k, unit) :: more =>
    let first := (if k < 0 then "-" else "") ++ unit (decimal (if k < 0 then -k else k))
    some <| more.foldl (init := first) fun acc (k, unit) =>
      acc ++ (if k < 0 then " - " else " + ") ++ unit (decimal (if k < 0 then -k else k))

/--
The length in the syntax of {lit}`length%(...)`, such as {lit}`0.9textwidth - 1cm`, with its physical
part in centimeters. Coefficients are rounded to five decimal places.
-/
public def toSource (x : Length) : String :=
  sum [
      (x.textWidth, (· ++ "textwidth")),
      (x.lineWidth, (· ++ "linewidth")),
      (x.em, (· ++ "em")),
      (x.ex, (· ++ "ex")),
      (x.cm, (· ++ "cm"))
    ]
    |>.getD "0cm"

/--
The length as a TeX dimension, such as {lit}`\dimexpr 0.9\textwidth - 1cm\relax`.

The text width is {lit}`\textwidth` and the line width is {lit}`\linewidth`. Coefficients are
rounded to five decimal places.
-/
public def toTeX (x : Length) : String :=
  let terms :=
    sum [
      (x.textWidth, (· ++ "\\textwidth")),
      (x.lineWidth, (· ++ "\\linewidth")),
      (x.em, (· ++ "em")),
      (x.ex, (· ++ "ex")),
      (x.cm, (· ++ "cm"))
    ]
  "\\dimexpr " ++ terms.getD "0pt" ++ "\\relax"

/--
The length as a CSS width, such as {lit}`calc(0.9 * var(--verso-text-width) - 1cm)`.

The text width is saved in the custom property {lit}`--verso-text-width`. Each genre must make its
main text column an inline-size container and set this property to {lit}`100cqi` there. The property
is registered as a {lit}`<length>`, so it's computed on the column and inherits as a fixed length.
Container query units measure the nearest container, which can be a widget or extension inside the
column, but the inherited property always holds the column's width.

The line width is a percentage, so it means the line width only in widths.
{name}`lineWidthUnit` replaces the percentage with another unit, such as {lit}`cqi` in a container
whose width is the line width. CSS centimeters are fixed to 96 pixels per inch, rather than being a true physical
measurement of the screen. Coefficients are rounded to five decimal places.
-/
public def toCss (x : Length) (lineWidthUnit : String := "%") : String :=
  let textWidth (d : String) :=
    if d == "1" then "var(--verso-text-width)" else d ++ " * var(--verso-text-width)"
  match sum [
    (x.textWidth, textWidth),
    (x.lineWidth * 100, (· ++ lineWidthUnit)),
    (x.em, (· ++ "em")),
    (x.ex, (· ++ "ex")),
    (x.cm, (· ++ "cm"))
  ] with
  | none => "0px"
  | some s =>
    -- A leading minus sign followed by `var(` would read as a function.
    let s := if s.startsWith "-var" then "-1 * " ++ (s.drop 1).toString else s
    if s.contains ' ' then s!"calc({s})" else s
