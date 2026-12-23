/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Position

set_option doc.verso true

/-!
The syntax of one BibTeX database file.

A file is a sequence of items in source order. Field values keep the text that the author wrote.
-/

namespace Verso.Stem.BibTeX

public section

/-- One part of a field value. The parts of a value are joined by {lit}`#` in the source. -/
inductive ValuePart where
  /-- Text between braces, without the outer braces. -/
  | braced (text : String)
  /-- Text between double quotes, without the quotes. -/
  | quoted (text : String)
  /-- A number. -/
  | number (digits : String)
  /-- The name of a macro, as written. -/
  | macro (name : String)
deriving Repr, BEq, Inhabited

/-- A field of an entry. -/
structure Field where
  /-- The field's name, as written. -/
  name : String
  /-- The parts of the field's value. -/
  value : Array ValuePart
  /-- The position of the field's name. -/
  pos : Lean.Position
deriving Repr, BEq, Inhabited

/-- One item of a database file. -/
inductive Item where
  /--
  An entry.

  An entry that ends in a syntax error has the fields that precede the error.
  -/
  | entry (pos : Lean.Position) (type key : String) (fields : Array Field)
  /--
  A {lit}`@string` definition.

  The value is {name}`none` when the definition has a syntax error after the macro's name.
  -/
  | string (pos : Lean.Position) (name : String) (value : Option (Array ValuePart))
  /-- A {lit}`@preamble`. -/
  | preamble (pos : Lean.Position) (value : Array ValuePart)
  /--
  The parts of a value that precede a syntax error.

  The value doesn't become part of a field, a {lit}`@string` or a {lit}`@preamble`. BibTeX
  reports the undefined macros of such a value. The macro {name}`defining?` is the one that the
  value would define.
  -/
  | incomplete (pos : Lean.Position) (value : Array ValuePart) (defining? : Option String)
deriving Repr, BEq, Inhabited

/-- The position of an item. -/
def Item.pos : Item → Lean.Position
  | .entry pos .. | .string pos .. | .preamble pos .. | .incomplete pos .. => pos

/-- How serious a message is. -/
inductive Severity where
  | error
  | warning
deriving Repr, BEq, Inhabited

/-- A message about a database file. -/
structure Message where
  severity : Severity
  /-- The name of the file. -/
  file : String
  /-- The position in the file. Lines start at 1 and columns at 0. -/
  pos : Lean.Position
  text : String
deriving Repr, BEq, Inhabited

/-- Formats a message with its file, line and column. -/
def Message.toString (msg : Message) : String :=
  let severity :=
    match msg.severity with
    | .error => "error"
    | .warning => "warning"
  s!"{msg.file}:{msg.pos.line}:{msg.pos.column}: {severity}: {msg.text}"

instance : ToString Message := ⟨Message.toString⟩

/--
Checks whether a character is whitespace in a database file.

BibTeX treats spaces, tabs and line ends alike.
-/
def isWhitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The position after the letter at {name}`p`, when it is {name}`c` in either case. -/
private def skipLetter? {s : String.Slice} (p : s.Pos) (c : Char) : Option s.Pos :=
  if h : p ≠ s.endPos then
    if (p.get h).toLower == c then some (p.next h) else none
  else
    none

/--
The position after the word {lit}`and` at {name}`p`, when a whitespace character follows it.

The word can be in either case. BibTeX separates the names in a field with such an {lit}`and`.
-/
def andEnd? {s : String.Slice} (p : s.Pos) : Option s.Pos := do
  let p ← skipLetter? (← skipLetter? (← skipLetter? p 'a') 'n') 'd'
  if h : p ≠ s.endPos then
    if isWhitespace (p.get h) then return p
  none

/--
The position after the word {lit}`and` at {name}`p` and the whitespace character after it.

The word can be in either case. BibTeX separates the names in a field with such an {lit}`and`.
-/
def andAfter? {s : String.Slice} (p : s.Pos) : Option s.Pos := do
  let p ← skipLetter? (← skipLetter? (← skipLetter? p 'a') 'n') 'd'
  if h : p ≠ s.endPos then
    if isWhitespace (p.get h) then return p.next h
  none

/--
Checks whether a character can be part of an identifier.

Entry types, field names and macro names are identifiers.
-/
def isIdChar (c : Char) : Bool :=
  c.val ≥ 32 && !(c == ' ' || c == '"' || c == '#' || c == '%' || c == '\'' || c == '(' || c == ')'
    || c == ',' || c == '=' || c == '{' || c == '}')
