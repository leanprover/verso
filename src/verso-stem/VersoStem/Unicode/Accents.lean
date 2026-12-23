/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Unicode.Compose

set_option doc.verso true

/-! The accents and letters that TeX writes with commands, and their Unicode characters. -/

namespace Verso.Stem.Unicode

/-- The combining mark of a TeX accent command, such as U+0301 for {lit}`\'`. -/
public def accentMark? : String → Option Char
  | "'" => some '\u0301'
  | "`" => some '\u0300'
  | "^" => some '\u0302'
  | "\"" => some '\u0308'
  | "~" => some '\u0303'
  | "=" => some '\u0304'
  | "." => some '\u0307'
  | "u" => some '\u0306'
  | "v" => some '\u030C'
  | "H" => some '\u030B'
  | "c" => some '\u0327'
  | "d" => some '\u0323'
  | "b" => some '\u0331'
  | "r" => some '\u030A'
  | "k" => some '\u0328'
  | "t" => some '\u0361'
  | _ => none

/-- The TeX accent command of a combining mark, such as {lit}`'` for U+0301. -/
public def accentCommand? : Char → Option String
  | '\u0301' => some "'"
  | '\u0300' => some "`"
  | '\u0302' => some "^"
  | '\u0308' => some "\""
  | '\u0303' => some "~"
  | '\u0304' => some "="
  | '\u0307' => some "."
  | '\u0306' => some "u"
  | '\u030C' => some "v"
  | '\u030B' => some "H"
  | '\u0327' => some "c"
  | '\u0323' => some "d"
  | '\u0331' => some "b"
  | '\u030A' => some "r"
  | '\u0328' => some "k"
  | '\u0361' => some "t"
  | _ => none

/--
The accent that TeX prints for a combining mark without a letter, such as {lit}`~` for U+0303.

A mark without a spacing form of its own sits on a no-break space, as Unicode recommends.
-/
public def spacingAccent (mark : Char) : String :=
  match mark with
  | '\u0301' => "´"
  | '\u0300' => "`"
  | '\u0302' => "^"
  | '\u0308' => "¨"
  | '\u0303' => "~"
  | '\u0304' => "¯"
  | '\u0307' => "˙"
  | '\u0306' => "˘"
  | '\u030C' => "ˇ"
  | '\u030B' => "˝"
  | '\u0327' => "¸"
  | '\u030A' => "˚"
  | '\u0328' => "˛"
  | _ => ("\u00A0" : String).push mark

/-- Puts a combining mark on a letter, as one composed character when one exists. -/
public def accented (mark : Char) (base : Char) : String :=
  -- An accent replaces the dot of a dotless letter.
  let base :=
    if base == 'ı' then
      'i'
    else if base == 'ȷ' then
      'j'
    else
      base
  match compose? base mark with
  | some c => String.singleton c
  | none => (String.singleton base).push mark

/--
Splits a composed character into the accent command and the letter that write it in TeX.

The letter can itself be a composed character. Characters whose last mark has no accent command in
TeX have no result.
-/
public def accentOf? (c : Char) : Option (String × Char) := do
  let (base, mark) ← decompose? c
  return (← accentCommand? mark, base)

/-- The TeX letter command for a character, such as {lit}`ss` for {lit}`ß`. -/
public def letterCommand? : Char → Option String
  | 'ß' => some "ss"
  | 'ø' => some "o"
  | 'Ø' => some "O"
  | 'ł' => some "l"
  | 'Ł' => some "L"
  | 'æ' => some "ae"
  | 'Æ' => some "AE"
  | 'œ' => some "oe"
  | 'Œ' => some "OE"
  | 'å' => some "aa"
  | 'Å' => some "AA"
  | 'ı' => some "i"
  | 'ȷ' => some "j"
  | 'ð' => some "dh"
  | 'Ð' => some "DH"
  | 'þ' => some "th"
  | 'Þ' => some "TH"
  | 'đ' => some "dj"
  | 'Đ' => some "DJ"
  | 'ŋ' => some "ng"
  | 'Ŋ' => some "NG"
  | _ => none
