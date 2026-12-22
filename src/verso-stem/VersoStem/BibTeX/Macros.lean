/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Std.Data.HashMap
import VersoUtil.Strings

set_option doc.verso true

/-!
The TeX macros that a database defines in its {lit}`@preamble`, and their expansion in field values.

Definitions with {lit}`\newcommand`, {lit}`\renewcommand`, {lit}`\providecommand`,
{lit}`\DeclareRobustCommand` and {lit}`\def` are understood when their parameters are numbered
arguments. Other definitions in the preamble are skipped.
-/

namespace Verso.Stem.BibTeX

open Std (HashMap)
open Verso.Strings (skipWhile skipChar?)

/-- A macro: its number of arguments and its body. -/
public structure Macro where
  arity : Nat
  body : String
deriving Repr, BEq

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The position after the whitespace from {name}`p`. -/
private def skipSpace {s : String} (p : s.Pos) : s.Pos := skipWhile p isSpace

/--
Reads a control sequence's name after its backslash, returning the name and the position after it.
-/
private def readName {s : String} (p : s.Pos) : Option (String × s.Pos) := do
  let c ← p.get?
  if c.isAlpha then
    let stop := skipWhile p Char.isAlpha
    return (s.extract p stop, stop)
  else
    return (String.singleton c, ← p.next?)

/--
Reads a brace group that starts at {name}`p`, returning its contents without the outer braces and
the position after it.
-/
private def readGroup {s : String} (p : s.Pos) : Option (String × s.Pos) := do
  let start ← skipChar? p '{'
  let mut depth := 1
  let mut q := start
  while h : q ≠ s.endPos do
    let c := q.get h
    let next := q.next h
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth == 0 then return (s.extract start q, next)
    else if h' : c = '\\' ∧ next ≠ s.endPos then
      q := next.next h'.2
      continue
    q := next
  none

/-- Reads the name of a macro being defined, written as {lit}`{\name}` or {lit}`\name`. -/
private def readDefinedName {s : String} (p : s.Pos) : Option (String × s.Pos) :=
  if p.get? == some '{' then do
    let (n, q) ← readName (← skipChar? (skipSpace (← p.next?)) '\\')
    let q ← skipChar? (skipSpace q) '}'
    pure (n, q)
  else do
    readName (← skipChar? p '\\')

/--
Reads the macro definitions in the text of a preamble.

Later definitions of a name replace earlier ones, except that {lit}`\providecommand` doesn't replace
a definition.
-/
public def parseDefinitions (preamble : String) : HashMap String Macro := Id.run do
  let s := preamble
  let mut out : HashMap String Macro := {}
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let next := p.next h
    if p.get h != '\\' then
      p := next
      continue
    let some (cmd, afterCmd) := readName next
      | p := next; continue
    p := afterCmd
    if cmd == "newcommand" || cmd == "renewcommand" || cmd == "providecommand"
        || cmd == "DeclareRobustCommand" then
      let star := skipSpace afterCmd
      let start := (skipChar? star '*').map skipSpace |>.getD star
      let some (name, afterName) := readDefinedName start
        | continue
      let mut q := skipSpace afterName
      let mut arity := 0
      if let some digits := skipChar? q '[' then
        let afterDigits := skipWhile digits Char.isDigit
        let some n := (s.extract digits afterDigits).toNat?
          | continue
        let some afterArity := skipChar? afterDigits ']'
          | continue
        arity := n
        q := skipSpace afterArity
      -- A definition with a default for its first argument isn't understood.
      if q.get? == some '[' then continue
      let some (body, after) := readGroup q
        | continue
      p := after
      unless cmd == "providecommand" && out.contains name do
        out := out.insert name { arity, body }
    else if cmd == "def" then
      let some (name, afterName) := readName =<< skipChar? (skipSpace afterCmd) '\\'
        | continue
      let mut q := afterName
      let mut arity := 0
      -- Each parameter is `#` and its number.
      while let some digit := skipChar? q '#' do
        if h : digit = s.endPos then
          break
        else
          arity := arity + 1
          q := digit.next h
      let some (body, after) := readGroup q
        | continue
      p := after
      out := out.insert name { arity, body }
  return out

/--
Checks whether TeX source ends in a command whose name consists of letters, such as {lit}`\TeX`.
-/
private def endsWithControlWord (s : String) : Bool :=
  let beforeName := s.toSlice.dropEndWhile Char.isAlpha
  let backslashes := beforeName.utf8ByteSize - (beforeName.dropEndWhile (· == '\\')).utf8ByteSize
  beforeName.utf8ByteSize < s.utf8ByteSize && backslashes % 2 == 1

/--
The text that separates two pieces of TeX source from different places, such as a macro's body and
its argument.

When the first piece ends in a command such as {lit}`\TeX` and the second starts with a letter, a
space separates them, so that the letters don't become part of the command's name. TeX skips the
space after a command's name, so a command such as {lit}`\v` still takes the letter as its argument.
-/
private def separator (first second : String) : String :=
  if endsWithControlWord first && second.toSlice.front?.any Char.isAlpha then " " else ""

/-- Joins two pieces of TeX source from different places, with {name}`separator` between them. -/
private def joinTeX (first second : String) : String := first ++ separator first second ++ second

/--
Replaces each {lit}`#n` in the body of the macro {name}`name` with the {lit}`n`th argument, and
returns the result and the number of bytes of arguments that it copied.
-/
private def substitute (name body : String) (args : Array String)
    : Except String (String × Nat) := do
  let mut out := ""
  let mut copied := 0
  -- The text of the body since the last argument, which is joined to the output as one piece.
  let mut text := ""
  let mut p := body.startPos
  while h : p ≠ body.endPos do
    let c := p.get h
    let next := p.next h
    if c == '#' then
      if h' : next ≠ body.endPos then
        let d := next.get h'
        if d.isDigit then
          let n := d.toNat - '0'.toNat
          let some arg := if n = 0 then none else args[n - 1]?
            | throw s!"the macro `\\{name}` uses argument {d}, but it takes {args.size}"
          out := joinTeX (joinTeX out text) arg
          copied := copied + arg.utf8ByteSize
          text := ""
          p := next.next h'
          continue
    text := text.push c
    p := next
  return (joinTeX out text, copied)

/-- Reads the arguments of a macro with the given name and arity that start at {name}`p`. -/
private def readArgs {s : String} (name : String) (arity : Nat) (p : s.Pos)
    : Except String (Array String × s.Pos) := do
  let missing := s!"the macro `\\{name}` is missing an argument"
  let mut args := #[]
  let mut p := if name.all Char.isAlpha then skipSpace p else p
  for _ in 0...arity do
    p := skipSpace p
    if h : p = s.endPos then
      throw missing
    else
      match p.get h with
      | '{' =>
        let some (arg, after) := readGroup p
          | throw missing
        args := args.push arg
        p := after
      | '\\' =>
        let some (n, after) := readName (p.next h)
          | throw missing
        args := args.push ("\\" ++ n)
        p := after
      | c =>
        args := args.push (String.singleton c)
        p := p.next h
  return (args, p)

/--
Copies the text of {name}`s` until the first macro that it can expand, returning the copied text
and, when there is such a macro, its name, the text that replaces the rest, which starts with the
macro's expansion, and the number of bytes of arguments that the expansion copied.
-/
private def expandFirst (macros : HashMap String Macro) (isBuiltin : String → Bool) (s : String)
    : Except String (String × Option (String × String × Nat)) := do
  let mut out := ""
  let mut p := s.startPos
  while h : p ≠ s.endPos do
    let c := p.get h
    let next := p.next h
    if c == '\\' then
      if let some (name, afterName) := readName next then
        match macros[name]? with
        | some m =>
          if isBuiltin name then
            out := out ++ "\\" ++ name
            p := afterName
          else
            let (args, after) ← readArgs name m.arity afterName
            let (expansion, copied) ← substitute name m.body args
            return (out, some (name, joinTeX expansion (s.extract after s.endPos), copied))
        | none =>
          out := out ++ "\\" ++ name
          p := afterName
        continue
    out := out.push c
    p := next
  return (out, none)

/--
Expands the macros in a field value.

A command that {name}`isBuiltin` recognizes isn't expanded. Expansion stops with an error when it
doesn't finish after many steps, which happens with a macro that expands to itself, or when it copies
more than 64 KiB of arguments, which happens with a macro that copies its argument into itself.
-/
public def expandMacros (macros : HashMap String Macro) (isBuiltin : String → Bool) (value : String)
    : Except String String := do
  if macros.isEmpty then return value
  let mut out := ""
  let mut pending := value
  let mut last := ""
  let mut copied := 0
  for _ in 0...10000 do
    match ← expandFirst macros isBuiltin pending with
    | (done, none) => return out ++ done
    | (done, some (name, rest, n)) =>
      copied := copied + n
      if copied > 65536 then
        throw s!"the expansion of the macro `\\{name}` copies too much text"
      out := out ++ done
      -- The text in front of the macro can also end in a command.
      pending := separator out rest ++ rest
      last := name
  throw s!"the expansion of the macro `\\{last}` doesn't finish"
