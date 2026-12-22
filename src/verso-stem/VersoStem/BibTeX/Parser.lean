/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Std.Data.HashSet
public import VersoStem.BibTeX.Syntax

set_option doc.verso true

/-!
A scanner for BibTeX database files that follows the reader of BibTeX 0.99.

After a syntax error, the scanner continues at the next {lit}`@`, as BibTeX does.
-/

namespace Verso.Stem.BibTeX

open Lean (Position)

/-- The state of the scanner. -/
private structure Scanner where
  file : String
  input : Array Char
  /-- The index of the first character of each line. -/
  lineStarts : Array Nat
  pos : Nat := 0
  /-- The keys of the entries read so far, in lower case. -/
  keys : Std.HashSet String
  items : Array Item := #[]
  messages : Array Message := #[]
  /-- The entry that is being read. -/
  entry : Option (Position × String × String) := none
  /-- The fields of the entry that is being read. -/
  fields : Array Field := #[]
  /-- The value that is being read: its position, the macro that it defines, and its parts. -/
  value : Option (Position × Option String × Array ValuePart) := none

/-- The scanner's monad. An exception abandons the current item. -/
private abbrev ScanM := EStateM Unit Scanner

namespace Scanner

private def lineStartsOf (input : Array Char) : Array Nat := Id.run do
  let mut starts := #[0]
  for h : i in [0:input.size] do
    if input[i] == '\n' then starts := starts.push (i + 1)
  return starts

/-- The line and column of a character index. -/
private def position (s : Scanner) (idx : Nat) : Position := Id.run do
  -- Finds the last line that starts at or before `idx`.
  let mut lo := 0
  let mut hi := s.lineStarts.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if s.lineStarts[mid]! ≤ idx then lo := mid else hi := mid
  return ⟨lo + 1, idx - s.lineStarts[lo]!⟩

end Scanner

private def here : ScanM Position := do
  let s ← get
  return s.position s.pos

private def peek? : ScanM (Option Char) := do
  let s ← get
  return s.input[s.pos]?

private def advance : ScanM Unit :=
  modify fun s => { s with pos := s.pos + 1 }

private def logAt (severity : Severity) (pos : Position) (text : String) : ScanM Unit :=
  modify fun s => { s with messages := s.messages.push { severity, file := s.file, pos, text } }

/-- Reports a syntax error at the current position and abandons the current item. -/
private def fail (text : String) : ScanM α := do
  logAt .error (← here) text
  throw ()

/-- The text between two character indices. -/
private def slice (start stop : Nat) : ScanM String := do
  return String.ofList ((← get).input.extract start stop).toList

/-- Skips whitespace. Returns {name}`false` at the end of the file. -/
private def skipWhitespace : ScanM Bool :=
  modifyGet fun s => Id.run do
    let mut pos := s.pos
    while h : pos < s.input.size do
      if isWhitespace s.input[pos] then pos := pos + 1 else break
    return (pos < s.input.size, { s with pos })

/-- Skips whitespace. The file must continue after the whitespace. -/
private def skipWhitespaceInItem : ScanM Unit := do
  unless (← skipWhitespace) do fail "unexpected end of file"

/-- The current character. The scanner must be in front of a character. -/
private def current : ScanM Char := do
  let some c ← peek? | fail "unexpected end of file"
  return c

/--
Scans an identifier.

An identifier doesn't start with a digit, so the result is empty in front of a digit.
-/
private def scanIdentifier : ScanM String := do
  let start := (← get).pos
  if (← peek?).any (·.isDigit) then return ""
  modify fun s => Id.run do
    let mut pos := s.pos
    while h : pos < s.input.size do
      if isIdChar s.input[pos] then pos := pos + 1 else break
    return { s with pos }
  slice start (← get).pos

/--
Checks the identifier that was just scanned.

The identifier must be nonempty, and whitespace, the end of the file, or one of the
{name}`allowed` characters must follow it.
-/
private def checkIdentifier (id : String) (what : String) (allowed : List Char) : ScanM Unit := do
  if id.isEmpty then fail s!"missing {what}"
  match ← peek? with
  | none => pure ()
  | some c =>
    unless isWhitespace c || allowed.contains c do
      fail s!"unexpected `{c}` after {what}"

/-- The delimiter that closes an item that the current character opens. -/
private def scanOpenDelimiter : ScanM Char := do
  let close ← match ← current with
    | '{' => pure '}'
    | '(' => pure ')'
    | _ => fail "expected `{` or `(`"
  advance
  return close

/--
Scans a braced or quoted string and returns the text between the delimiters.

The closing delimiter ends the string only outside of nested braces.
-/
private def scanDelimited (close : Char) : ScanM String := do
  advance
  let start := (← get).pos
  let mut depth := 0
  repeat
    let c ← current
    if depth == 0 && c == close then break
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      if depth == 0 then fail "unbalanced braces"
      depth := depth - 1
    advance
  let text ← slice start (← get).pos
  advance
  return text

/-- Scans one part of a value and the whitespace after it. -/
private def scanValuePart (close : Char) : ScanM ValuePart := do
  let c ← current
  let part ←
    if c == '{' then
      .braced <$> scanDelimited '}'
    else if c == '"' then
      .quoted <$> scanDelimited '"'
    else if c.isDigit then
      let start := (← get).pos
      modify fun s => Id.run do
        let mut pos := s.pos
        while h : pos < s.input.size do
          if s.input[pos].isDigit then pos := pos + 1 else break
        return { s with pos }
      .number <$> slice start (← get).pos
    else
      let name ← scanIdentifier
      checkIdentifier name "a field part" [',', close, '#']
      pure (.macro name)
  skipWhitespaceInItem
  return part

/--
Scans the parts of a value and the whitespace after them.

The parts are kept in the scanner's state while the value is being read, so that the parts in
front of a syntax error aren't lost. The macro {name}`defining?` is the one that the value defines.
-/
private def scanValue (close : Char) (defining? : Option String := none) :
    ScanM (Array ValuePart) := do
  let pos ← here
  let push (part : ValuePart) : ScanM Unit :=
    modify fun s =>
      { s with value := s.value.map fun (pos, name?, parts) => (pos, name?, parts.push part) }
  modify fun s => { s with value := some (pos, defining?, #[]) }
  push (← scanValuePart close)
  while (← current) == '#' do
    advance
    skipWhitespaceInItem
    push (← scanValuePart close)
  let parts := (← get).value.map (·.2.2) |>.getD #[]
  modify fun s => { s with value := none }
  return parts

private def addItem (item : Item) : ScanM Unit :=
  modify fun s => { s with items := s.items.push item }

/-- Scans a {lit}`@preamble` after its name. -/
private def scanPreamble (pos : Position) : ScanM Unit := do
  skipWhitespaceInItem
  let close ← scanOpenDelimiter
  skipWhitespaceInItem
  let value ← scanValue close
  addItem (.preamble pos value)
  unless (← current) == close do fail s!"missing `{close}` in @preamble"
  advance

/-- Scans a {lit}`@string` after its name. -/
private def scanString (pos : Position) : ScanM Unit := do
  skipWhitespaceInItem
  let close ← scanOpenDelimiter
  skipWhitespaceInItem
  let name ← scanIdentifier
  checkIdentifier name "a string name" ['=']
  -- From here on the macro is defined, even when the rest of the definition is malformed.
  try
    skipWhitespaceInItem
    unless (← current) == '=' do fail "expected `=`"
    advance
    skipWhitespaceInItem
    let value ← scanValue close (defining? := some name)
    addItem (.string pos name (some value))
  catch _ =>
    addItem (.string pos name none)
    throw ()
  unless (← current) == close do fail s!"missing `{close}` in @string"
  advance

/-- Scans an entry after its type. -/
private def scanEntry (pos : Position) (type : String) : ScanM Unit := do
  skipWhitespaceInItem
  let close ← scanOpenDelimiter
  skipWhitespaceInItem
  -- A parenthesized entry can have `}` in its key.
  let keyStart := (← get).pos
  modify fun s => Id.run do
    let mut pos := s.pos
    while h : pos < s.input.size do
      let c := s.input[pos]
      if c == ',' || isWhitespace c || (close == '}' && c == '}') then break
      pos := pos + 1
    return { s with pos }
  let key ← slice keyStart (← get).pos
  if (← get).keys.contains key.toLower then
    logAt .error ((← get).position keyStart) s!"repeated entry `{key}`"
    throw ()
  modify fun s => { s with keys := s.keys.insert key.toLower, entry := some (pos, type, key) }
  skipWhitespaceInItem
  repeat
    if (← current) == close then break
    unless (← current) == ',' do fail s!"expected `,` or `{close}`"
    advance
    skipWhitespaceInItem
    if (← current) == close then break
    let fieldPos ← here
    let name ← scanIdentifier
    checkIdentifier name "a field name" ['=']
    skipWhitespaceInItem
    unless (← current) == '=' do fail "expected `=`"
    advance
    skipWhitespaceInItem
    let value ← scanValue close
    modify fun s => { s with fields := s.fields.push { name, value, pos := fieldPos } }
  advance

/-- Scans the item that starts at the current {lit}`@`. -/
private def scanItem : ScanM Unit := do
  let pos ← here
  advance
  skipWhitespaceInItem
  let type ← scanIdentifier
  checkIdentifier type "an entry type" ['{', '(']
  match type.toLower with
  | "comment" => pure ()
  | "preamble" => scanPreamble pos
  | "string" => scanString pos
  | _ => scanEntry pos type

/-- Moves the entry and the value that are being read to the items. -/
private def finishItem : ScanM Unit :=
  modify fun s =>
    let s := match s.entry with
      | none => s
      | some (pos, type, key) =>
        let items := s.items.push (.entry pos type key s.fields)
        { s with items, entry := none, fields := #[] }
    match s.value with
    | none => s
    | some (pos, defining?, parts) =>
      let items := if parts.isEmpty then s.items else s.items.push (.incomplete pos parts defining?)
      { s with items, value := none }

private def scanFile : ScanM Unit := do
  repeat
    -- Everything in front of the next `@` is a comment.
    modify fun s => Id.run do
      let mut pos := s.pos
      while h : pos < s.input.size do
        if s.input[pos] == '@' then break
        pos := pos + 1
      return { s with pos }
    if (← peek?).isNone then break
    try scanItem catch _ => pure ()
    finishItem

/-- The result of scanning one database file. -/
public structure ParseResult where
  /-- The items of the file, in source order. -/
  items : Array Item
  /-- The syntax errors of the file. -/
  messages : Array Message
  /-- The keys of all entries read so far, in lower case. -/
  keys : Std.HashSet String

/--
Scans one database file.

The {name}`file` name appears in messages. The {name}`keys` are the lower-case keys of the entries
of the files that were loaded before this one. An entry that repeats a key is an error, and the
scanner skips it without reading its fields.
-/
public def parse (file : String) (input : String) (keys : Std.HashSet String := {}) :
    ParseResult :=
  let chars := input.toList.toArray
  let init : Scanner := { file, input := chars, lineStarts := Scanner.lineStartsOf chars, keys }
  match scanFile.run init with
  | .ok _ s | .error _ s => { items := s.items, messages := s.messages, keys := s.keys }
