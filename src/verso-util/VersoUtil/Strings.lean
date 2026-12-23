/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

namespace Verso.Strings

/-- Joins an array of strings, with a separator between each two. -/
public def intercalate (sep : String) (strings : Array String) : String := Id.run do
  let mut out := ""
  for h : i in 0...strings.size do
    if i > 0 then out := out ++ sep
    out := out ++ strings[i]
  return out

/-- The position after the characters from {name}`p` that satisfy {name}`f`. -/
public def skipWhile {s : String} (p : s.Pos) (f : Char → Bool) : s.Pos := Id.run do
  let mut p := p
  while h : p ≠ s.endPos do
    if f (p.get h) then p := p.next h else break
  return p

/-- The position after the character at {name}`p`, when that character is {name}`c`. -/
public def skipChar? {s : String} (p : s.Pos) (c : Char) : Option s.Pos :=
  if h : p ≠ s.endPos then
    if p.get h == c then some (p.next h) else none
  else
    none

/-- The position after the text {name}`lit` at {name}`p`, when the string continues with it. -/
public def skipString? {s : String} (p : s.Pos) (lit : String) : Option s.Pos :=
  lit.foldl (fun p? c => p?.bind (skipChar? · c)) (some p)

/-- The string of a Latin-1 byte array, with each byte as the character with its value. -/
public def ofLatin1 (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => s.push (Char.ofNat b.toNat)) ""
