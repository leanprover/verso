/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

set_option doc.verso true

/-!
Generates {lit}`src/verso-stem/VersoStem/Unicode/Case.lean` from the Unicode Character Database.

Run with {lit}`lake env lean --run scripts/unicode-case.lean DerivedCoreProperties.txt` from the
root of the repository. The input file is published at
{lit}`https://www.unicode.org/Public/<version>/ucd/DerivedCoreProperties.txt`.
-/

/-- The file that this script writes. -/
def outputFile : System.FilePath :=
  "src" / "verso-stem" / "VersoStem" / "Unicode" / "Case.lean"

/-- Reads a hexadecimal number. -/
def hex? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (init := 0) fun n c =>
    if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
    else if 'A' ≤ c ∧ c ≤ 'F' then some (n * 16 + (c.toNat - 'A'.toNat + 10))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
    else none

/--
Reads the code point range of one line that assigns {name}`property`.

A line has the form {lit}`0061..007A ; Lowercase # comment` or {lit}`00AA ; Lowercase # comment`.
-/
def rangeOf? (property : String) (line : String) : Option (Nat × Nat) := do
  let data := (line.splitOn "#").head!
  let [range, prop] := data.splitOn ";" | none
  guard (prop.trimAscii.toString == property)
  match range.trimAscii.toString.splitOn ".." with
  | [one] => let n ← hex? one; pure (n, n)
  | [lo, hi] => pure (← hex? lo, ← hex? hi)
  | _ => none

/-- Sorts the ranges and joins the ranges that touch. -/
def merge (ranges : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let sorted := ranges.qsort (·.1 < ·.1)
  let mut out : Array (Nat × Nat) := #[]
  for (lo, hi) in sorted do
    match out.back? with
    | some (lo', hi') =>
      if lo ≤ hi' + 1 then out := out.pop.push (lo', max hi hi')
      else out := out.push (lo, hi)
    | none => out := out.push (lo, hi)
  return out

/-- Writes a number as a hexadecimal literal. -/
def hexLit (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n) |>.toUpper |>.replace "0X" "0x"

/-- The definition of one range table. -/
def table (name : String) (doc : String) (ranges : Array (Nat × Nat)) : String := Id.run do
  let mut out := s!"/-- {doc} -/\npublic def {name} : Array (UInt32 × UInt32) := #["
  let mut first := true
  let mut col := 0
  for (lo, hi) in ranges do
    let item := s!"({hexLit lo}, {hexLit hi})"
    out := out ++ (if first then "\n  " else if col ≥ 4 then ",\n  " else ", ") ++ item
    col := if first || col ≥ 4 then 1 else col + 1
    first := false
  return out ++ "\n]\n"

def main (args : List String) : IO UInt32 := do
  let [input] := args
    | IO.eprintln "usage: lake env lean --run scripts/unicode-case.lean DerivedCoreProperties.txt"
      return 1
  let lines := (← IO.FS.readFile input).splitOn "\n"
  let version := (lines.head!.dropWhile (· == '#')).trimAscii.toString
  let lower := merge (lines.filterMap (rangeOf? "Lowercase")).toArray
  let upper := merge (lines.filterMap (rangeOf? "Uppercase")).toArray
  if lower.isEmpty || upper.isEmpty then
    IO.eprintln s!"{input} doesn't assign the Lowercase and Uppercase properties"
    return 1
  let header :=
    "/-\n\
     Copyright (c) 2026 Lean FRO LLC. All rights reserved.\n\
     Released under Apache 2.0 license as described in the file LICENSE.\n\
     Author: David Thrane Christiansen\n\
     -/\n\
     module\n\n\
     /-!\n\
     Unicode letter case.\n\n\
     `scripts/unicode-case.lean` generates this file from\n\
     `" ++ version ++ "`. Each table holds the inclusive code point ranges of one\n\
     derived core property, in ascending order.\n\
     -/\n\n\
     namespace Verso.Stem.Unicode\n\n"
  let body :=
    table "lowercaseRanges" "The code point ranges that have the Unicode `Lowercase` property." lower ++ "\n" ++
    table "uppercaseRanges" "The code point ranges that have the Unicode `Uppercase` property." upper ++ "\n"
  let footer :=
    "/-- Checks whether a code point is in one of the ranges of a sorted table. -/\n\
     public def inRanges (ranges : Array (UInt32 × UInt32)) (c : UInt32) : Bool := Id.run do\n  \
       let mut lo := 0\n  \
       let mut hi := ranges.size\n  \
       while lo < hi do\n    \
         let mid := (lo + hi) / 2\n    \
         let (start, stop) := ranges[mid]!\n    \
         if c < start then hi := mid\n    \
         else if c > stop then lo := mid + 1\n    \
         else return true\n  \
       return false\n\n\
     end Verso.Stem.Unicode\n\n\
     open Verso.Stem.Unicode in\n\
     /-- Checks whether a character has the Unicode `Lowercase` property. -/\n\
     public def Char.isUnicodeLower (c : Char) : Bool :=\n  \
       if c.val < 0x80 then c.isLower else inRanges lowercaseRanges c.val\n\n\
     open Verso.Stem.Unicode in\n\
     /-- Checks whether a character has the Unicode `Uppercase` property. -/\n\
     public def Char.isUnicodeUpper (c : Char) : Bool :=\n  \
       if c.val < 0x80 then c.isUpper else inRanges uppercaseRanges c.val\n"
  if let some dir := outputFile.parent then IO.FS.createDirAll dir
  IO.FS.writeFile outputFile (header ++ body ++ footer)
  IO.println s!"Wrote {outputFile}: {lower.size} lowercase ranges, {upper.size} uppercase ranges"
  return 0
