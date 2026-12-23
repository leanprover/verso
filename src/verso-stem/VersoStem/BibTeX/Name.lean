/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Json
public import VersoStem.BibTeX.Database
import VersoStem.Unicode.Case

set_option doc.verso true

/-!
Names in BibTeX fields such as {lit}`author` and {lit}`editor`.

The split of a field into names and of a name into its parts follows BibTeX 0.99. Letter case
decides which tokens belong to the von part, and that test covers all Unicode letters.
-/

namespace Verso.Stem.BibTeX

open Lean (ToJson FromJson ToExpr)
open Verso.Stem.Unicode (isUnicodeLower isUnicodeUpper)

public section

/--
A name, split into its parts.

Each part is TeX source. The tokens of a part are separated by the space, {lit}`~` or {lit}`-`
that separates them in the field.
-/
structure Name where
  /-- The given names. -/
  first : String := ""
  /-- The particle in front of the family name, such as {lit}`van der`. -/
  von : String := ""
  /-- The family name. -/
  last : String := ""
  /-- The suffix, such as {lit}`Jr.`. -/
  jr : String := ""
  /-- Whether the von part is joined to the family name by a hyphen, as in {lit}`al-Hassan`. -/
  vonHyphen : Bool := false
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

/-- The names of a field. -/
structure NameList where
  /-- The names, in order. -/
  names : Array Name
  /-- Whether the list ends with {lit}`and others`. -/
  others : Bool := false
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

end

/-- Checks whether a character joins the tokens of a name. -/
private def isSepChar (c : Char) : Bool := c == '~' || c == '-'

/-- The position after the brace group whose contents start at {name}`p`. -/
private def skipGroup {s : String.Slice} (p : s.Pos) : s.Pos := Id.run do
  let mut p := p
  let mut depth := 1
  while h : p ≠ s.endPos do
    if depth == 0 then break
    let c := p.get h
    if c == '}' then
      depth := depth - 1
    else if c == '{' then
      depth := depth + 1
    p := p.next h
  return p

/--
The end of the first name in the text of a field and the start of the next name, when the text has
more than one name.

A name ends in front of an {lit}`and` that has whitespace on both sides and is outside of braces.
The next name starts at the whitespace after the {lit}`and`, so that whitespace can also come
before another {lit}`and`. As in BibTeX, {lit}`A and and B` has three names, and the second is
empty.
-/
private def nextName? (s : String.Slice) : Option (s.Pos × s.Pos) := Id.run do
  let mut p := s.startPos
  -- The position of the whitespace in front of `p`, when the character there is whitespace.
  let mut white : Option s.Pos := none
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    if c == 'a' || c == 'A' then
      if let (some stop, some after) := (white, andEnd? p) then
        return some (stop, after)
      p := next
      white := none
    else if c == '{' then
      p := skipGroup next
      white := none
    else
      white := if isWhitespace c then some p else none
      p := next
  return none

/-- Splits the text of a field into the texts of its names. -/
private def splitNames (s : String.Slice) : Array String.Slice := Id.run do
  let mut names := #[]
  let mut rest := s
  repeat
    let some (stop, after) := nextName? rest
      | break
    names := names.push (rest.sliceTo stop)
    rest := rest.sliceFrom after
  if !rest.isEmpty then
    names := names.push rest
  return names

/-- A token of a name. -/
private structure Token where
  /-- The separator in front of the token: a space, {lit}`~` or {lit}`-`. -/
  sep : Char
  text : String

/-- The tokens of a name, in the sections that commas separate. -/
private inductive Sections where
  /-- A name without commas, as in {lit}`First von Last`. -/
  | one (all : Array Token)
  /-- A name with one comma, as in {lit}`von Last, First`. -/
  | two (vonLast first : Array Token)
  /-- A name with two commas, as in {lit}`von Last, Jr, First`. -/
  | three (vonLast jr first : Array Token)

/-- Adds a token to the last section. -/
private def Sections.push : Sections → Token → Sections
  | .one all, t => .one (all.push t)
  | .two vonLast first, t => .two vonLast (first.push t)
  | .three vonLast jr first, t => .three vonLast jr (first.push t)

/-- Starts a new section at a comma. After the second comma, a comma separates tokens. -/
private def Sections.comma : Sections → Sections
  | .one all => .two all #[]
  | .two vonLast first => .three vonLast first #[]
  | s@(.three ..) => s

/-- The tokens of all sections, in order. -/
private def Sections.all : Sections → Array Token
  | .one all => all
  | .two vonLast first => vonLast ++ first
  | .three vonLast jr first => vonLast ++ jr ++ first

/--
Splits a name into tokens.

Whitespace, {lit}`~`, {lit}`-` and commas separate tokens outside of braces.
-/
private def tokenize (s : String.Slice) : Sections := Id.run do
  let s := s.dropEndWhile fun c => isWhitespace c || isSepChar c || c == ','
  let mut out := Sections.one #[]
  -- The token that is being read.
  let mut current : Option Token := none
  let mut pendingSep := ' '
  -- The depth of the braces around the current character.
  let mut depth := 0
  for c in s.chars do
    if depth > 0 then
      if c == '}' then
        depth := depth - 1
      else if c == '{' then
        depth := depth + 1
      current := current.map fun t => { t with text := t.text.push c }
    else if c == ',' then
      if let some t := current then out := out.push t
      current := none
      out := out.comma
      pendingSep := ' '
    else if isWhitespace c || isSepChar c then
      if let some t := current then
        out := out.push t
        pendingSep := if isWhitespace c then ' ' else c
      current := none
    else
      let t := current.getD { sep := pendingSep, text := "" }
      -- An unbalanced closing brace starts a token and isn't part of it.
      current := some (if c == '}' then t else { t with text := t.text.push c })
      if c == '{' then depth := 1
  if let some t := current then out := out.push t
  return out

/-- Whether the letter of one of BibTeX's letter commands is in lower case. -/
private def letterCommandIsLower? : String → Option Bool
  | "i" | "j" | "oe" | "ae" | "aa" | "o" | "l" | "ss" => some true
  | "OE" | "AE" | "AA" | "O" | "L" => some false
  | _ => none

/--
The position after the backslash when the text at {name}`p` is a backslash followed by at least two
characters.
-/
private def afterBackslash? {s : String.Slice} (p : s.Pos) : Option s.Pos := do
  guard (p.get? == some '\\')
  let q ← p.next?
  let r ← q.next?
  guard (q != s.endPos && r != s.endPos)
  return q

/--
Checks whether a token belongs to the von part of a name.

A token belongs to the von part when its first letter is in lower case. Letters in braces don't
count, except in a group that starts with a control sequence.
-/
private def isVonToken (t : String) : Bool := Id.run do
  let t := t.toSlice
  let mut p := t.startPos
  while h : p ≠ t.endPos do
    let c := p.get h
    if isUnicodeUpper c then return false
    if isUnicodeLower c then return true
    p := p.next h
    if c == '{' then
      let some start := afterBackslash? p
        | p := skipGroup p; continue
      let mut stop := start
      while h : stop ≠ t.endPos do
        if !(stop.get h).isAlpha then break
        stop := stop.next h
      if let some lower := letterCommandIsLower? (t.extract start stop) then return lower
      let mut q := stop
      let mut depth := 1
      while h : q ≠ t.endPos do
        if depth == 0 then break
        let c := q.get h
        if isUnicodeUpper c then return false
        if isUnicodeLower c then return true
        if c == '}' then
          depth := depth - 1
        else if c == '{' then
          depth := depth + 1
        q := q.next h
      return false
  return false

/--
Finds where the von part that starts at {name}`vonStart` ends.

The family name has at least one token.
-/
private def vonEnd (toks : Array Token) (vonStart : Nat) : Nat := Id.run do
  let mut stop := vonStart
  for h : i in vonStart...(toks.size - 1) do
    if isVonToken toks[i].text then stop := i + 1
  return stop

/-- Checks whether a hyphen is in front of the token at {name}`i`. -/
private def hyphenBefore (toks : Array Token) (i : Nat) : Bool := toks[i]?.any (·.sep == '-')

/-- Joins tokens with their separators. -/
private def join (toks : Array Token) : String := Id.run do
  let mut out := ""
  for h : i in 0...toks.size do
    if i > 0 then out := out.push toks[i].sep
    out := out ++ toks[i].text
  return out

/--
Splits the tokens of a section into the von part and the family name, and checks whether they are
joined by a hyphen.
-/
private def vonLast (toks : Array Token) : String × String × Bool :=
  let stop := vonEnd toks 0
  (join (toks.extract 0 stop), join (toks.extract stop), hyphenBefore toks stop)

/-- Splits the text of one name into its parts. -/
private def parseName (s : String.Slice) : Name :=
  match tokenize s with
  | .one toks => Id.run do
    -- `First von Last`
    let n := toks.size
    for h : i in 0...(n - 1) do
      if isVonToken toks[i].text then
        let stop := vonEnd toks i
        return {
          first := join (toks.extract 0 i)
          von := join (toks.extract i stop)
          last := join (toks.extract stop)
          vonHyphen := hyphenBefore toks stop
        }
    -- Without a von part, the family name is the last token and the tokens that are joined to it
    -- by hyphens.
    let mut familyStart := 0
    for h : i in 1...n do
      if toks[i].sep != '-' then familyStart := i
    return { first := join (toks.extract 0 familyStart), last := join (toks.extract familyStart) }
  | .two vonLastToks first =>
    let (von, last, vonHyphen) := vonLast vonLastToks
    { first := join first, von, last, vonHyphen }
  | .three vonLastToks jr first =>
    let (von, last, vonHyphen) := vonLast vonLastToks
    { first := join first, von, last, jr := join jr, vonHyphen }

public section

/--
Splits the value of a field into names.

Names are separated by {lit}`and`. Each name has the form {lit}`First von Last`,
{lit}`von Last, First` or {lit}`von Last, Jr, First`.
-/
def NameList.parse (value : String) : NameList :=
  let names := splitNames value.toSlice |>.map parseName
  if names.back? == some { last := "others" } then {
    names := names.pop
    others := true
  }
  else {
    names
  }

/--
Splits a part of a name into its tokens.

Whitespace, {lit}`~` and {lit}`-` separate tokens outside of braces.
-/
def Name.tokens (part : String) : Array String := (tokenize part).all.map (·.text)

/--
Splits a particle that ends in an apostrophe off the front of a family name of one token.

The particle is the text up to and including the first apostrophe outside braces, and it must be a
token of the von part by BibTeX's rules. In {lit}`d'Alembert` it is {lit}`d'`, and in
{lit}`{\uppercase{d}}'Alembert` it is {lit}`{\uppercase{d}}'`. In {lit}`O'Brien` there is no such
particle.
-/
def Name.splitApostropheParticle? (last : String) : Option (String × String) := Id.run do
  if (tokenize last).all.size != 1 then return none
  let mut p := last.startPos
  let mut depth := 0
  while h : p ≠ last.endPos do
    let c := p.get h
    let next := p.next h
    if c == '\\' then
      -- An escaped character, such as the acute accent `\'`, isn't an apostrophe.
      p := if h' : next ≠ last.endPos then next.next h' else next
      continue
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
    else if depth == 0 && (c == '\'' || c == '’') then
      if next == last.endPos then return none
      let particle := last.extract last.startPos next
      return if isVonToken particle then some (particle, last.extract next last.endPos) else none
    p := next
  return none

/-- Returns the names of a field such as {lit}`author`. -/
def Entry.names? (entry : Entry) (field : String) : Option NameList :=
  NameList.parse <$> entry.field? field
