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
def hex? (s : String.Slice) : Option Nat := do
  guard !s.isEmpty
  let mut n := 0
  for c in s.chars do
    let d ←
      if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else none
    n := n * 16 + d
  return n

/--
Reads the code point range of one line that assigns {name}`property`.

A line has the form {lit}`0061..007A ; Lowercase # comment` or {lit}`00AA ; Lowercase # comment`.
-/
def rangeOf? (property : String) (line : String.Slice) : Option (Nat × Nat) := do
  let data ← (line.split '#').toArray[0]?
  let #[range, prop] := (data.split ';').toArray | none
  guard (prop.trimAscii == property.toSlice)
  match (range.trimAscii.split "..").toArray with
  | #[one] => let n ← hex? one; pure (n, n)
  | #[lo, hi] => pure (← hex? lo, ← hex? hi)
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

/-- Writes a number as at least four hexadecimal digits. -/
def hexName (n : Nat) : String := Id.run do
  let mut digits := #[]
  let mut n := n
  while n > 0 || digits.size < 4 do
    digits := digits.push (Nat.digitChar (n % 16)).toUpper
    n := n / 16
  return digits.foldr (init := "") fun c out => out.push c

/-- Writes a number as a hexadecimal literal with at least four digits. -/
def hexLit (n : Nat) : String := "0x" ++ hexName n

/-- Joins strings with a separator between them. -/
def joinWith (sep : String) (strings : Array String) : String :=
  strings.foldl (init := "") fun out s => if out.isEmpty then s else out ++ sep ++ s

/-- The test of one range on the code point {lit}`v`. -/
def rangeTest (range : Nat × Nat) : String :=
  let (lo, hi) := range
  if lo == hi then s!"v == {hexLit lo}" else s!"({hexLit lo} ≤ v && v ≤ {hexLit hi})"

/-- The most ranges that one leaf function tests. -/
def leafSize : Nat := 20

/--
The functions of a binary search tree over some ranges, with the root last.

Each leaf tests at most {name}`leafSize` ranges. Each inner function compares the code point with
the start of its right subtree's first range and calls one of its two subtrees. A function's name is
{name}`pfx` followed by the first and last code points that it covers.
-/
partial def tree (pfx : String) (ranges : Array (Nat × Nat)) : Array String × String :=
  match ranges[0]?, ranges.back? with
  | some (first, _), some (_, last) =>
    let name := s!"{pfx}_{hexName first}_{hexName last}"
    if h : ranges.size ≤ leafSize then
      let tests := joinWith " ||\n  " (ranges.map rangeTest)
      (#[s!"def {name} (v : UInt32) : Bool :=\n  " ++ tests ++ "\n"], name)
    else
      let mid := ranges.size / 2
      let split := hexLit (ranges[mid]'(by grind [leafSize])).1
      let (leftDefs, left) := tree pfx (ranges.extract 0 mid)
      let (rightDefs, right) := tree pfx (ranges.extract mid)
      (leftDefs ++ rightDefs ++
        #[s!"def {name} (v : UInt32) : Bool :=\n  if v < {split} then {left} v else {right} v\n"],
        name)
  | _, _ =>
    let name := s!"{pfx}_none"
    (#[s!"def {name} (_ : UInt32) : Bool := false\n"], name)

/-- Removes the ASCII code points from some ranges, which the public functions test directly. -/
def aboveAscii (ranges : Array (Nat × Nat)) : Array (Nat × Nat) :=
  ranges.filterMap fun (lo, hi) => if hi < 0x80 then none else some (max lo 0x80, hi)

/--
The tree of one property, followed by its public function.

{name}`asciiTest` is the name of the core function that tests ASCII characters.
-/
def predicate (property fnName asciiTest : String) (ranges : Array (Nat × Nat)) : String :=
  let (defs, root) := tree property.toLower (aboveAscii ranges)
  let comment :=
    s!"-- The functions below form a binary search tree over the {(aboveAscii ranges).size} \
      ranges of characters above U+007F\n-- that have the Unicode `{property}` property, in \
      increasing order.\n\n"
  comment ++ joinWith "\n" defs ++ "\n" ++
    s!"/-- Checks whether a character has the Unicode `{property}` property. -/\n" ++
    s!"public def {fnName} (c : Char) : Bool :=\n  " ++
    s!"if c.val < 0x80 then c.{asciiTest} else {root} c.val\n"

def main (args : List String) : IO UInt32 := do
  let [input] := args
    | IO.eprintln "usage: lake env lean --run scripts/unicode-case.lean DerivedCoreProperties.txt"
      return 1
  let contents ← IO.FS.readFile input
  let some firstLine := (contents.split '\n').toArray[0]?
    | IO.eprintln s!"{input} is empty"
      return 1
  let version := (firstLine.dropWhile (· == '#')).trimAscii.copy
  let mut lowerRanges := #[]
  let mut upperRanges := #[]
  for line in contents.split '\n' do
    if let some r := rangeOf? "Lowercase" line then lowerRanges := lowerRanges.push r
    if let some r := rangeOf? "Uppercase" line then upperRanges := upperRanges.push r
  let lower := merge lowerRanges
  let upper := merge upperRanges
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
     `scripts/unicode-case.lean` generates this file from `" ++ version ++ "`.\n\
     -/\n\n\
     namespace Verso.Stem.Unicode\n\n"
  let body :=
    predicate "Lowercase" "isUnicodeLower" "isLower" lower ++ "\n" ++
    predicate "Uppercase" "isUnicodeUpper" "isUpper" upper
  if let some dir := outputFile.parent then IO.FS.createDirAll dir
  IO.FS.writeFile outputFile (header ++ body)
  IO.println s!"Wrote {outputFile}: {lower.size} lowercase ranges, {upper.size} uppercase ranges"
  return 0
