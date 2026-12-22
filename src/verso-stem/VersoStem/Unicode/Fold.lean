/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import VersoStem.Unicode.Compose

set_option doc.verso true

/-! Folding text for sorting, so that letter case and accents don't change the order of words. -/

namespace Verso.Stem.Unicode

/-- The letters that a letter sorts as, such as {lit}`ss` for {lit}`ß`. -/
private def letterFold? : Char → Option String
  | 'ß' => some "ss"
  | 'ø' | 'Ø' => some "o"
  | 'ł' | 'Ł' => some "l"
  | 'æ' | 'Æ' => some "ae"
  | 'œ' | 'Œ' => some "oe"
  | 'ı' => some "i"
  | 'ȷ' => some "j"
  | 'ð' | 'Ð' | 'đ' | 'Đ' => some "d"
  | 'þ' | 'Þ' => some "th"
  | 'ŋ' | 'Ŋ' => some "n"
  | _ => none

/-- The letter that a character is composed from, without its combining marks. -/
private partial def baseLetter (c : Char) : Char :=
  match decompose? c with
  | some (base, _) => baseLetter base
  | none => c

/-- The lowercase letter of an uppercase letter in the Latin, Greek and Cyrillic alphabets. -/
private def toLowerChar (c : Char) : Char :=
  let n := c.val
  if c.isUpper then
    c.toLower
  -- Latin-1 capitals, except the multiplication sign
  else if 0xC0 ≤ n && n ≤ 0xDE && n != 0xD7 then
    Char.ofNat (n + 32).toNat
  -- Greek capitals
  else if 0x391 ≤ n && n ≤ 0x3A9 then
    Char.ofNat (n + 32).toNat
  -- Cyrillic capitals
  else if 0x410 ≤ n && n ≤ 0x42F then
    Char.ofNat (n + 32).toNat
  else if 0x400 ≤ n && n ≤ 0x40F then
    Char.ofNat (n + 80).toNat
  else
    c

/--
Folds text for sorting.

Accented letters become their base letters, and letters such as {lit}`ß` and {lit}`æ` become the
letters that they sort as. Combining marks are removed, and the result is in lower case.
-/
public def foldForSort (s : String) : String :=
  s.foldl (init := "") fun out c =>
    if 0x300 ≤ c.val && c.val ≤ 0x36F then
      out
    else
      let c := baseLetter c
      match letterFold? c with
      | some spelled => out ++ spelled
      | none => out.push (toLowerChar c)

end Verso.Stem.Unicode
