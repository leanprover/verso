/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Std.Data.HashSet

set_option doc.verso true

/-!
Generates {lit}`src/verso-stem/VersoStem/Unicode/Compose.lean` from the Unicode Character Database.

Run with {lit}`lake env lean --run scripts/unicode-compose.lean` from the root of the repository,
with the paths of {lit}`UnicodeData.txt` and {lit}`DerivedNormalizationProps.txt` as arguments.
The input files are published at {lit}`https://www.unicode.org/Public/<version>/ucd/`.

The generated functions cover the canonical decompositions of a character into a starter and one
mark of the Combining Diacritical Marks block, U+0300 to U+036F.
-/

/-- The file that this script writes. -/
def outputFile : System.FilePath :=
  "src" / "verso-stem" / "VersoStem" / "Unicode" / "Compose.lean"

/-- Reads a hexadecimal number. -/
def hex? (s : String.Slice) : Option Nat := do
  guard !s.isEmpty
  let mut n := 0
  for c in s.chars do
    let d ←
      if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else none
    n := n * 16 + d
  return n

/-- Writes a code point as at least four hexadecimal digits. -/
def hex4 (n : Nat) : String := Id.run do
  let mut digits := #[]
  let mut n := n
  while n > 0 || digits.size < 4 do
    digits := digits.push (Nat.digitChar (n % 16)).toUpper
    n := n / 16
  return digits.foldr (init := "") fun c out => out.push c

/--
Writes a code point as a character literal.

Lean's escape {lit}`\u` takes four hexadecimal digits, so a character beyond U+FFFF is written as
itself.
-/
def charLit (n : Nat) : String :=
  if n ≤ 0xFFFF then "'\\u" ++ hex4 n ++ "'" else "'" ++ (Char.ofNat n).toString ++ "'"

/-- Checks whether a code point is in the Combining Diacritical Marks block. -/
def isMark (n : Nat) : Bool := 0x300 ≤ n && n ≤ 0x36F

/-- A canonical decomposition of a character into a starter and a mark. -/
structure Decomposition where
  composed : Nat
  base : Nat
  mark : Nat

/-- Reads the canonical decompositions into a starter and a mark from {lit}`UnicodeData.txt`. -/
def readDecompositions (contents : String) : Array Decomposition := Id.run do
  let mut nonStarters : Std.HashSet Nat := {}
  let mut pairs := #[]
  for line in contents.split '\n' do
    let fields := (line.split ';').toArray
    let some code := fields[0]? >>= hex? | continue
    -- The fourth field is the canonical combining class, which is 0 for a starter.
    if fields[3]?.any (· != "0".toSlice) then nonStarters := nonStarters.insert code
    -- The sixth field is the decomposition. A compatibility decomposition starts with its tag.
    let some decomposition := fields[5]? | continue
    if decomposition.startsWith "<" then continue
    let #[b, m] := (decomposition.split ' ').toArray | continue
    let some base := hex? b | continue
    let some mark := hex? m | continue
    if isMark mark then pairs := pairs.push { composed := code, base, mark }
  return pairs.filter (!nonStarters.contains ·.base)

/--
Reads the characters with the property {lit}`Full_Composition_Exclusion` from
{lit}`DerivedNormalizationProps.txt`.

A line has the form {lit}`0958..095F ; Full_Composition_Exclusion # comment`.
-/
def readExclusions (contents : String) : Std.HashSet Nat := Id.run do
  let mut out := {}
  for line in contents.split '\n' do
    let some data := (line.split '#').toArray[0]? | continue
    let #[range, property] := (data.split ';').toArray | continue
    unless property.trimAscii == "Full_Composition_Exclusion" do continue
    match (range.trimAscii.split "..").toArray with
    | #[one] => if let some n := hex? one then out := out.insert n
    | #[lo, hi] =>
      if let (some lo, some hi) := (hex? lo, hex? hi) then
        for n in lo...(hi + 1) do out := out.insert n
    | _ => pure ()
  return out

/-- The most entries that one leaf function tests. -/
def leafSize : Nat := 16

/--
The functions of a binary search tree over entries, with the root last.

The entries are sorted by their keys, which are code points. Each leaf compares the code point
{lit}`v` with the keys of at most {name}`leafSize` entries and returns the value of the entry that
it equals. Each inner function compares {lit}`v` with the first key of its right subtree and calls
one of its two subtrees. A function's name is {name}`pfx` followed by its first and last keys.
-/
partial def tree (pfx resultType : String) (entries : Array (Nat × String)) :
    Array String × String :=
  match entries[0]?, entries.back? with
  | some (first, _), some (last, _) =>
    let name := s!"{pfx}_{hex4 first}_{hex4 last}"
    let signature := s!"def {name} (v : UInt32) : Option {resultType} :="
    if h : entries.size ≤ leafSize then
      let tests := entries.foldl (init := "") fun out (key, value) =>
        out ++ s!"\n  if v == 0x{hex4 key} then some {value} else"
      (#[signature ++ tests ++ "\n  none\n"], name)
    else
      let mid := entries.size / 2
      let split := entries[mid]'(by grind [leafSize])
      let (leftDefs, left) := tree pfx resultType (entries.extract 0 mid)
      let (rightDefs, right) := tree pfx resultType (entries.extract mid)
      (leftDefs ++ rightDefs ++
        #[signature ++ s!"\n  if v < 0x{hex4 split.1} then {left} v else {right} v\n"], name)
  | _, _ =>
    let name := s!"{pfx}_none"
    (#[s!"def {name} (_ : UInt32) : Option {resultType} := none\n"], name)

/-- Joins the definitions of a tree with blank lines between them. -/
def joinDefs (defs : Array String) : String :=
  defs.foldl (init := "") fun out d => if out.isEmpty then d else out ++ "\n" ++ d

/-- The functions that compose a starter with the mark {name}`mark`, followed by the root's name. -/
def composeTree (mark : Nat) (pairs : Array Decomposition) : String × String :=
  let entries := pairs.filterMap fun d =>
    if d.mark == mark then some (d.base, charLit d.composed) else none
  let (defs, root) := tree s!"compose_{hex4 mark}" "Char" (entries.qsort (·.1 < ·.1))
  (joinDefs defs, root)

def main (args : List String) : IO UInt32 := do
  let [dataFile, propsFile] := args
    | IO.eprintln "usage: lake env lean --run scripts/unicode-compose.lean UnicodeData.txt \
        DerivedNormalizationProps.txt"
      return 1
  let props ← IO.FS.readFile propsFile
  let some firstLine := (props.split '\n').toArray[0]? | return 1
  let source := (firstLine.dropWhile (· == '#')).trimAscii.copy
  let decompositions := readDecompositions (← IO.FS.readFile dataFile)
  let exclusions := readExclusions props
  if decompositions.isEmpty || exclusions.isEmpty then
    IO.eprintln s!"{dataFile} or {propsFile} doesn't contain the expected data"
    return 1
  let composable := decompositions.filter (!exclusions.contains ·.composed)
  let marks := composable.foldl (init := #[]) fun (marks : Array Nat) d =>
    if marks.contains d.mark then marks else marks.push d.mark
  let marks := marks.qsort (· < ·)
  let mut composeDefs := ""
  let mut cases := ""
  for mark in marks do
    let (defs, root) := composeTree mark composable
    composeDefs := composeDefs ++ defs ++ "\n"
    cases := cases ++ s!"\n  | {charLit mark} => {root} base.val"
  let (decomposeDefs, decomposeRoot) :=
    tree "decompose" "(Char × Char)" <|
      (decompositions.map fun d => (d.composed, s!"({charLit d.base}, {charLit d.mark})")).qsort
        (·.1 < ·.1)
  let header :=
    "/-\n\
     Copyright (c) 2026 Lean FRO LLC. All rights reserved.\n\
     Released under Apache 2.0 license as described in the file LICENSE.\n\
     Author: David Thrane Christiansen\n\
     -/\n\
     module\n\n\
     /-!\n\
     The canonical compositions of a letter with one combining diacritical mark.\n\n\
     `scripts/unicode-compose.lean` generates this file from `UnicodeData.txt` and\n`" ++ source ++
    "`.\n\
     -/\n\n\
     namespace Verso.Stem.Unicode\n\n"
  let body :=
    s!"-- The functions below form binary search trees over the starters that compose with each \
      mark\n-- of the Combining Diacritical Marks block, U+0300 to U+036F.\n\n" ++
    composeDefs ++
    "/--\n\
     The character that a letter and a combining diacritical mark compose to.\n\n\
     The result is the character that Unicode normalization form C gives for the letter \
     followed by\nthe mark, when that is one character.\n\
     -/\n\
     public def compose? (base mark : Char) : Option Char :=\n  match mark with" ++ cases ++
    "\n  | _ => none\n\n" ++
    s!"-- The functions below form a binary search tree over the {decompositions.size} characters \
      that decompose\n-- canonically into a starter and a combining diacritical mark.\n\n" ++
    joinDefs decomposeDefs ++
    "\n/--\n\
     The letter and the combining diacritical mark that a character decomposes to canonically.\n\n\
     The letter can itself be a composed character.\n\
     -/\n\
     public def decompose? (c : Char) : Option (Char × Char) := " ++ decomposeRoot ++ " c.val\n"
  if let some dir := outputFile.parent then IO.FS.createDirAll dir
  IO.FS.writeFile outputFile (header ++ body)
  IO.println s!"Wrote {outputFile}: {composable.size} compositions with {marks.size} marks, \
    {decompositions.size} decompositions"
  return 0
