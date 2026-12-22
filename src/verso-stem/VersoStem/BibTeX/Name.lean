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

/--
Splits the text of a field into the texts of its names.

A name ends in front of an {lit}`and` that has whitespace on both sides and is outside of braces.
-/
private def splitNames (s : Array Char) : Array (Array Char) := Id.run do
  let mut names := #[]
  let mut ptr := 0
  while ptr < s.size do
    let start := ptr
    let mut precedingWhite := false
    let mut found := false
    while !found && ptr < s.size do
      let c := s[ptr]!
      if c == 'a' || c == 'A' then
        ptr := ptr + 1
        if precedingWhite && ptr + 3 ≤ s.size &&
            (s[ptr]! == 'n' || s[ptr]! == 'N') && (s[ptr + 1]! == 'd' || s[ptr + 1]! == 'D') &&
            isWhitespace s[ptr + 2]! then
          ptr := ptr + 2
          found := true
        precedingWhite := false
      else if c == '{' then
        ptr := ptr + 1
        let mut depth := 1
        while depth > 0 && ptr < s.size do
          if s[ptr]! == '}' then depth := depth - 1
          else if s[ptr]! == '{' then depth := depth + 1
          ptr := ptr + 1
        precedingWhite := false
      else
        ptr := ptr + 1
        precedingWhite := isWhitespace c
    -- When an `and` ends the name, the scanner is at the whitespace after it.
    let stop := if found then ptr - 4 else ptr
    names := names.push (s.extract start stop)
  return names

/-- The tokens of a name and the separator in front of each token. -/
private structure Tokens where
  tokens : Array (Array Char) := #[]
  /-- The separator in front of each token. -/
  seps : Array Char := #[]
  /-- The number of tokens in front of each comma. -/
  commas : Array Nat := #[]

/--
Splits a name into tokens.

Whitespace, {lit}`~`, {lit}`-` and commas separate tokens outside of braces.
-/
private def tokenize (s : Array Char) : Tokens := Id.run do
  let mut stop := s.size
  while stop > 0 && (isWhitespace s[stop - 1]! || isSepChar s[stop - 1]! || s[stop - 1]! == ',') do
    stop := stop - 1
  let mut out : Tokens := {}
  let mut tokenStarting := true
  let mut pendingSep := ' '
  let mut current : Array Char := #[]
  let mut i := 0
  while i < stop do
    let c := s[i]!
    if c == ',' then
      if out.commas.size < 2 then
        if !tokenStarting then
          out := { out with tokens := out.tokens.push current }
          current := #[]
        out := { out with commas := out.commas.push out.tokens.size }
        pendingSep := ','
      else if !tokenStarting then
        out := { out with tokens := out.tokens.push current }
        current := #[]
      i := i + 1
      tokenStarting := true
    else if c == '{' then
      if tokenStarting then
        out := { out with seps := out.seps.push pendingSep }
        pendingSep := ' '
      current := current.push c
      i := i + 1
      let mut depth := 1
      while depth > 0 && i < stop do
        if s[i]! == '}' then depth := depth - 1
        else if s[i]! == '{' then depth := depth + 1
        current := current.push s[i]!
        i := i + 1
      tokenStarting := false
    else if c == '}' then
      -- An unbalanced closing brace starts a token and isn't part of it.
      if tokenStarting then
        out := { out with seps := out.seps.push pendingSep }
        pendingSep := ' '
      i := i + 1
      tokenStarting := false
    else if isWhitespace c || isSepChar c then
      if !tokenStarting then
        out := { out with tokens := out.tokens.push current }
        current := #[]
        pendingSep := if isWhitespace c then ' ' else c
      i := i + 1
      tokenStarting := true
    else
      if tokenStarting then
        out := { out with seps := out.seps.push pendingSep }
        pendingSep := ' '
      current := current.push c
      i := i + 1
      tokenStarting := false
  if !tokenStarting then
    out := { out with tokens := out.tokens.push current }
  return out

/-- The control sequences that name a letter, with whether the letter is in lower case. -/
private def letterCommands : List (String × Bool) := [
  ("i", true), ("j", true), ("oe", true), ("ae", true), ("aa", true), ("o", true), ("l", true),
  ("ss", true), ("OE", false), ("AE", false), ("AA", false), ("O", false), ("L", false)
]

/--
Checks whether a token belongs to the von part of a name.

A token belongs to the von part when its first letter is in lower case. Letters in braces don't
count, except in a group that starts with a control sequence.
-/
private def isVonToken (t : Array Char) : Bool := Id.run do
  let mut i := 0
  while i < t.size do
    let c := t[i]!
    if isUnicodeUpper c then return false
    if isUnicodeLower c then return true
    if c == '{' then
      i := i + 1
      if i + 2 < t.size && t[i]! == '\\' then
        i := i + 1
        let start := i
        while i < t.size && t[i]!.isAlpha do
          i := i + 1
        let name := String.ofList (t.extract start i).toList
        if let some lower := letterCommands.lookup name then return lower
        let mut depth := 1
        while i < t.size && depth > 0 do
          let c := t[i]!
          if isUnicodeUpper c then return false
          if isUnicodeLower c then return true
          if c == '}' then depth := depth - 1
          else if c == '{' then depth := depth + 1
          i := i + 1
        return false
      else
        let mut depth := 1
        while depth > 0 && i < t.size do
          if t[i]! == '}' then depth := depth - 1
          else if t[i]! == '{' then depth := depth + 1
          i := i + 1
    else
      i := i + 1
  return false

/--
Finds where the von part ends in the tokens from {name}`vonStart` up to {name}`lastEnd`.

The family name has at least one token.
-/
private def vonEnd (toks : Tokens) (vonStart lastEnd : Nat) : Nat := Id.run do
  let mut stop := lastEnd - 1
  while stop > vonStart do
    if isVonToken toks.tokens[stop - 1]! then return stop
    stop := stop - 1
  return stop

/-- Joins the tokens from {name}`start` up to {name}`stop` with their separators. -/
private def join (toks : Tokens) (start stop : Nat) : String := Id.run do
  let mut out := ""
  for i in [start:min stop toks.tokens.size] do
    if i > start then
      let sep := toks.seps[i]?.getD ' '
      out := out.push (if sep == ',' then ' ' else sep)
    out := out ++ String.ofList toks.tokens[i]!.toList
  return out

/-- Splits the text of one name into its parts. -/
private def parseName (s : Array Char) : Name :=
  let toks := tokenize s
  let n := toks.tokens.size
  match toks.commas with
  | #[] => Id.run do
    -- `First von Last`
    let mut vonStart := 0
    while vonStart + 1 < n do
      if isVonToken toks.tokens[vonStart]! then
        let stop := vonEnd toks vonStart n
        return {
          first := join toks 0 vonStart, von := join toks vonStart stop, last := join toks stop n }
      vonStart := vonStart + 1
    -- Without a von part, the family name is the last token and the tokens that are joined to it
    -- by hyphens.
    vonStart := n - 1
    while vonStart > 0 do
      let sep := toks.seps[vonStart]?.getD ' '
      if sep != '-' then break
      vonStart := vonStart - 1
    return { first := join toks 0 vonStart, last := join toks vonStart n }
  | #[comma] =>
    -- `von Last, First`
    let stop := vonEnd toks 0 comma
    { first := join toks comma n, von := join toks 0 stop, last := join toks stop comma }
  | commas =>
    -- `von Last, Jr, First`
    let comma1 := commas[0]!
    let comma2 := commas[1]!
    let stop := vonEnd toks 0 comma1
    { first := join toks comma2 n, von := join toks 0 stop, last := join toks stop comma1
      jr := join toks comma1 comma2 }

public section

/--
Splits the value of a field into names.

Names are separated by {lit}`and`. Each name has the form {lit}`First von Last`,
{lit}`von Last, First` or {lit}`von Last, Jr, First`.
-/
def NameList.parse (value : String) : NameList :=
  let names := splitNames value.toList.toArray |>.map parseName
  if names.back? == some { last := "others" } then
    { names := names.pop, others := true }
  else
    { names }

/--
Splits a part of a name into its tokens.

Whitespace, {lit}`~` and {lit}`-` separate tokens outside of braces.
-/
def Name.tokens (part : String) : Array String :=
  (tokenize part.toList.toArray).tokens.map (String.ofList ·.toList)

/-- Returns the names of a field such as {lit}`author`. -/
def Entry.names? (entry : Entry) (field : String) : Option NameList :=
  NameList.parse <$> entry.field? field
