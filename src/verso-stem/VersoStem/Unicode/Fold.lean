/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoStem.Unicode.Accents

set_option doc.verso true

/-!
Folding text for sorting, so that letter case and accents don't change the order of words.
-/

namespace Verso.Stem.Unicode

/-- The spellings of letters that are sorted as other letters. -/
private def letterFolds : List (Char × String) := [
  ('ß', "ss"), ('ø', "o"), ('Ø', "o"), ('ł', "l"), ('Ł', "l"), ('æ', "ae"), ('Æ', "ae"),
  ('œ', "oe"), ('Œ', "oe"), ('ı', "i"), ('ȷ', "j"), ('ð', "d"), ('Ð', "d"), ('þ', "th"),
  ('Þ', "th"), ('đ', "d"), ('Đ', "d"), ('ŋ', "n"), ('Ŋ', "n")
]

/-- The lowercase letter of an uppercase letter in the Latin, Greek and Cyrillic alphabets. -/
private def toLowerChar (c : Char) : Char :=
  let n := c.val
  if c.isUpper then c.toLower
  -- Latin-1 capitals, except the multiplication sign
  else if 0xC0 ≤ n && n ≤ 0xDE && n != 0xD7 then Char.ofNat (n + 32).toNat
  -- Greek capitals
  else if 0x391 ≤ n && n ≤ 0x3A9 then Char.ofNat (n + 32).toNat
  -- Cyrillic capitals
  else if 0x410 ≤ n && n ≤ 0x42F then Char.ofNat (n + 32).toNat
  else if 0x400 ≤ n && n ≤ 0x40F then Char.ofNat (n + 80).toNat
  else c

/--
Folds text for sorting.

Letters with TeX's accents become their base letters, letters such as {lit}`ß` and {lit}`æ` become
their usual spellings, combining marks are removed, and the result is in lower case.
-/
public def foldForSort (s : String) : String :=
  s.foldl (init := "") fun out c =>
    if 0x300 ≤ c.val && c.val ≤ 0x36F then out
    else
      let c := match decompose? c with
        | some (_, base) => base
        | none => c
      match letterFolds.lookup c with
      | some spelled => out ++ spelled
      | none => out.push (toLowerChar c)

end Verso.Stem.Unicode
