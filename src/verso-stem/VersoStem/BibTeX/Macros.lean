/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.Data.HashMap

set_option doc.verso true

/-!
The TeX macros that a database defines in its {lit}`@preamble`, and their expansion in field values.

Definitions with {lit}`\newcommand`, {lit}`\renewcommand`, {lit}`\providecommand`,
{lit}`\DeclareRobustCommand` and {lit}`\def` are understood when their parameters are numbered
arguments. Other definitions in the preamble are skipped.
-/

namespace Verso.Stem.BibTeX

open Std (HashMap)

/-- A macro: its number of arguments and its body. -/
public structure Macro where
  arity : Nat
  body : String
deriving Repr, BEq

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Skips whitespace from an index. -/
private def skipSpace (s : Array Char) (i : Nat) : Nat := Id.run do
  let mut i := i
  while h : i < s.size do
    if isSpace s[i] then i := i + 1 else break
  return i

/-- Reads a control sequence's name after its backslash, returning the name and the next index. -/
private def readName (s : Array Char) (i : Nat) : Option (String × Nat) := do
  let c ← s[i]?
  if c.isAlpha then
    let mut j := i
    let mut name := ""
    while h : j < s.size do
      if s[j].isAlpha then
        name := name.push s[j]
        j := j + 1
      else break
    return (name, j)
  else return (String.singleton c, i + 1)

/--
Reads a brace group that starts at an index, returning its contents without the outer braces and
the index after it.
-/
private def readGroup (s : Array Char) (i : Nat) : Option (String × Nat) := do
  guard (s[i]? == some '{')
  let mut depth := 0
  let mut j := i
  let mut out := ""
  while h : j < s.size do
    let c := s[j]
    if c == '{' then
      if depth > 0 then out := out.push c
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth == 0 then return (out, j + 1)
      out := out.push c
    else if c == '\\' && j + 1 < s.size then
      out := out.push c |>.push s[j + 1]!
      j := j + 1
    else out := out.push c
    j := j + 1
  none

/--
Reads the macro definitions in the text of a preamble.

Later definitions of a name replace earlier ones, except that {lit}`\providecommand` doesn't replace
a definition.
-/
public def parseDefinitions (preamble : String) : HashMap String Macro := Id.run do
  let s := preamble.toList.toArray
  let mut out : HashMap String Macro := {}
  let mut i := 0
  while i < s.size do
    if s[i]! != '\\' then
      i := i + 1
      continue
    let some (cmd, j) := readName s (i + 1)
      | i := i + 1; continue
    i := j
    if cmd == "newcommand" || cmd == "renewcommand" || cmd == "providecommand" ||
        cmd == "DeclareRobustCommand" then
      let star := skipSpace s j
      let start := if s[star]? == some '*' then skipSpace s (star + 1) else star
      -- The name, as `{\name}` or `\name`.
      let nameAt? : Option (String × Nat) :=
        if s[start]? == some '{' then do
          let k' := skipSpace s (start + 1)
          guard (s[k']? == some '\\')
          let (n, k'') ← readName s (k' + 1)
          let k'' := skipSpace s k''
          guard (s[k'']? == some '}')
          pure (n, k'' + 1)
        else if s[start]? == some '\\' then readName s (start + 1)
        else none
      let some (name, afterName) := nameAt? | continue
      let mut k := skipSpace s afterName
      let mut arity := 0
      if s[k]? == some '[' then
        let digits := (s.extract (k + 1) s.size).toList.takeWhile (·.isDigit)
        arity := (String.ofList digits).toNat!
        k := skipSpace s (k + 1 + digits.length + 1)
      -- A definition with a default for its first argument isn't understood.
      if s[k]? == some '[' then continue
      let some (body, after) := readGroup s k | continue
      i := after
      unless cmd == "providecommand" && out.contains name do
        out := out.insert name { arity, body }
    else if cmd == "def" then
      let start := skipSpace s j
      let some (name, afterName) := (if s[start]? == some '\\' then readName s (start + 1) else none)
        | continue
      let mut k := afterName
      let mut arity := 0
      while s[k]? == some '#' do
        arity := arity + 1
        k := k + 2
      let some (body, after) := readGroup s k | continue
      i := after
      out := out.insert name { arity, body }
  return out

/-- Replaces each {lit}`#n` in a macro's body with the {lit}`n`th argument. -/
private def substitute (body : String) (args : Array String) : String := Id.run do
  let s := body.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < s.size do
    if s[i]! == '#' then
      if let some d := s[i + 1]? then
        if d.isDigit then
          out := out ++ (args[d.toNat - '1'.toNat]?.getD "")
          i := i + 2
          continue
    out := out.push s[i]!
    i := i + 1
  return out

/--
Expands the macros in a field value.

A command that {name}`isBuiltin` recognizes isn't expanded. Expansion stops with an error when it
doesn't finish after many steps, which happens with a macro that expands to itself.
-/
public def expandMacros (macros : HashMap String Macro) (isBuiltin : String → Bool)
    (value : String) : Except String String := do
  if macros.isEmpty then return value
  let mut s := value.toList.toArray
  let mut out := ""
  let mut i := 0
  let mut steps := 0
  while h : i < s.size do
    let c := s[i]
    if c == '\\' then
      match readName s (i + 1) with
      | some (name, j) =>
        match macros[name]? with
        | some m =>
          if isBuiltin name then
            out := out ++ "\\" ++ name
            i := j
          else
            steps := steps + 1
            if steps > 10000 then
              throw s!"the expansion of the macro `\\{name}` doesn't finish"
            -- Reads the arguments.
            let mut args := #[]
            let mut k := if name.all Char.isAlpha then skipSpace s j else j
            for _ in [0:m.arity] do
              k := skipSpace s k
              match s[k]? with
              | some '{' =>
                let some (arg, k') := readGroup s k
                  | throw s!"the macro `\\{name}` is missing an argument"
                args := args.push arg
                k := k'
              | some '\\' =>
                let some (n, k') := readName s (k + 1)
                  | throw s!"the macro `\\{name}` is missing an argument"
                args := args.push ("\\" ++ n)
                k := k'
              | some c =>
                args := args.push (String.singleton c)
                k := k + 1
              | none => throw s!"the macro `\\{name}` is missing an argument"
            -- The expansion is read again, so that macros in it are expanded too.
            let expansion := (substitute m.body args).toList.toArray
            s := expansion ++ s.extract k s.size
            i := 0
        | none =>
          out := out ++ "\\" ++ name
          i := j
      | none =>
        out := out.push c
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return out
