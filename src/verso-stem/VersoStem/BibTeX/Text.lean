/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json
public import Verso.Doc
public import VersoStem.BibTeX.Database
public import VersoStem.Unicode.Accents
public import VersoStem.Reference.RefText

set_option doc.verso true

/-!
Structured text for the values of BibTeX fields.

A field value is TeX source. {lit}`Text.parse` reads the
subset of TeX that bibliographies use: accent and symbol commands, text commands such as
{lit}`\emph`, brace groups and math.
-/

namespace Verso.Stem.BibTeX

open Lean (ToJson FromJson ToExpr)

public section

/-- A segment of structured text. -/
inductive Segment where
  /-- Characters. -/
  | text (string : String)
  /--
  A command with its arguments, such as {lit}`\"o`, {lit}`\ss` or {lit}`\emph{...}`.

  The name lacks the backslash.
  -/
  | command (name : String) (args : Array (Array Segment))
  /-- A brace group. -/
  | group (content : Array Segment)
  /-- Math, as the source between the delimiters. -/
  | math (source : String)
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

/-- Structured text. -/
structure Text where
  segments : Array Segment
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

end

open Verso.Stem.Unicode (accents)

/-- The commands that stand for a fixed string. -/
private def symbols : List (String × String) := [
  ("ss", "ß"), ("o", "ø"), ("O", "Ø"), ("l", "ł"), ("L", "Ł"), ("ae", "æ"), ("AE", "Æ"),
  ("oe", "œ"), ("OE", "Œ"), ("aa", "å"), ("AA", "Å"), ("i", "ı"), ("j", "ȷ"), ("dh", "ð"),
  ("DH", "Ð"), ("th", "þ"), ("TH", "Þ"), ("dj", "đ"), ("DJ", "Đ"), ("ng", "ŋ"), ("NG", "Ŋ"),
  ("&", "&"), ("%", "%"), ("$", "$"), ("#", "#"), ("_", "_"), ("{", "{"), ("}", "}"),
  (" ", " "), (",", " "), ("-", ""), ("/", ""), ("@", ""), ("\\", " "), ("relax", ""),
  ("textendash", "–"), ("textemdash", "—"), ("dots", "…"), ("ldots", "…"),
  ("textellipsis", "…"), ("TeX", "TeX"), ("LaTeX", "LaTeX"), ("BibTeX", "BibTeX"),
  ("copyright", "©"), ("S", "§"), ("P", "¶"), ("pounds", "£"), ("textbackslash", "\\"),
  ("textasciitilde", "~"), ("textasciicircum", "^"), ("textquoteleft", "‘"),
  ("textquoteright", "’"), ("textquotedblleft", "“"), ("textquotedblright", "”"),
  ("slash", "/"), ("textregistered", "®"), ("texttrademark", "™"), ("textdegree", "°")
]

/-- The commands that take arguments, with the number of arguments. -/
private def arities : List (String × Nat) := [
  ("emph", 1), ("textit", 1), ("textsl", 1), ("textbf", 1), ("texttt", 1), ("textsc", 1),
  ("textrm", 1), ("textsf", 1), ("textup", 1), ("textmd", 1), ("textnormal", 1), ("text", 1),
  ("mbox", 1), ("hbox", 1), ("underline", 1), ("uppercase", 1), ("lowercase", 1),
  ("MakeUppercase", 1), ("MakeLowercase", 1), ("textsuperscript", 1), ("textsubscript", 1),
  ("enquote", 1), ("mkbibquote", 1), ("mkbibemph", 1), ("mkbibbold", 1), ("url", 1), ("path", 1),
  ("nolinkurl", 1), ("href", 2), ("textcolor", 2), ("noopsort", 1)
]

private def arity (name : String) : Nat :=
  if accents.any (·.1 == name) then 1 else (arities.lookup name).getD 0

/-- The commands that emphasize their argument. -/
private def emphCommands : List String := ["emph", "textit", "textsl", "mkbibemph"]

/-- The commands that set their argument in bold. -/
private def boldCommands : List String := ["textbf", "mkbibbold"]

/-- The commands that set their argument in a monospace font. -/
private def codeCommands : List String := ["texttt"]

/-- The commands that have a URL as their argument. -/
private def urlCommands : List String := ["url", "path", "nolinkurl"]

/-- The commands that quote their argument. -/
private def quoteCommands : List String := ["enquote", "mkbibquote"]

/-- The declarations that emphasize the rest of their group. -/
private def emphDeclarations : List String := ["em", "it", "itshape", "sl", "slshape"]

/-- The declarations that set the rest of their group in bold. -/
private def boldDeclarations : List String := ["bf", "bfseries"]

/-- The declarations that don't have a counterpart in the output. -/
private def otherDeclarations : List String := [
  "rm", "sf", "tt", "sc", "rmfamily", "sffamily", "ttfamily", "scshape", "upshape", "mdseries",
  "normalfont", "tiny", "scriptsize", "footnotesize", "small", "normalsize", "large", "Large",
  "LARGE", "huge", "Huge", "protect", "noindent"
]

/-- A parser over the characters of a value. The state is the index of the next character. -/
private abbrev ParseM := ReaderT (Array Char) (StateM Nat)

private def peek? : ParseM (Option Char) := do
  return (← read)[← get]?

private def peekAt? (offset : Nat) : ParseM (Option Char) := do
  return (← read)[(← get) + offset]?

private def advance (n : Nat := 1) : ParseM Unit := modify (· + n)

/-- Reads the source of math up to the closing delimiter and skips the delimiter. -/
private def mathUntil (close : List Char) : ParseM String := do
  let mut out := ""
  repeat
    let some c ← peek? | break
    if c == '\\' && close.head? != some '\\' then
      -- An escaped character doesn't close the math.
      out := out.push c
      advance
      if let some c' ← peek? then
        out := out.push c'
        advance
      continue
    let mut isClose := true
    let mut offset := 0
    for expected in close do
      if (← peekAt? offset) != some expected then isClose := false
      offset := offset + 1
    if isClose then
      advance close.length
      break
    out := out.push c
    advance
  return out

mutual

/-- Parses segments up to the end of the input or of the enclosing group. -/
private partial def parseSegments : ParseM (Array Segment) := do
  let mut out : Array Segment := #[]
  let mut text := ""
  repeat
    let some c ← peek? | break
    if c == '}' then break
    if c == '{' || c == '$' || c == '\\' then
      unless text.isEmpty do
        out := out.push (.text text)
        text := ""
    if c == '{' then
      advance
      let content ← parseSegments
      if (← peek?) == some '}' then advance
      out := out.push (.group content)
    else if c == '$' then
      advance
      if (← peek?) == some '$' then
        advance
        out := out.push (.math (← mathUntil ['$', '$']))
      else
        out := out.push (.math (← mathUntil ['$']))
    else if c == '\\' then
      advance
      out := out.push (← parseCommand)
    else
      text := text.push c
      advance
  unless text.isEmpty do out := out.push (.text text)
  return out

/-- Parses a command after its backslash. -/
private partial def parseCommand : ParseM Segment := do
  let some c ← peek? | return .text "\\"
  let mut name := ""
  if c.isAlpha then
    repeat
      let some c ← peek? | break
      unless c.isAlpha do break
      name := name.push c
      advance
    -- TeX skips the whitespace after a control word.
    while (← peek?).any isWhitespace do advance
  else
    name := name.push c
    advance
  if name == "(" then return .math (← mathUntil ['\\', ')'])
  if name == "[" then return .math (← mathUntil ['\\', ']'])
  let mut args := #[]
  for _ in [0:arity name] do
    args := args.push (← parseArgument)
  return .command name args

/-- Parses one argument of a command: a group, a command, or one character. -/
private partial def parseArgument : ParseM (Array Segment) := do
  while (← peek?).any isWhitespace do advance
  match ← peek? with
  | none | some '}' => return #[]
  | some '{' =>
    advance
    let content ← parseSegments
    if (← peek?) == some '}' then advance
    return content
  | some '\\' =>
    advance
    return #[← parseCommand]
  | some c =>
    advance
    return #[.text (String.singleton c)]

end

/-- Parses everything, including closing braces that lack an opening brace. -/
private partial def parseAll : ParseM (Array Segment) := do
  let mut out ← parseSegments
  while (← peek?).isSome do
    -- A closing brace that lacks an opening brace is dropped.
    advance
    out := out ++ (← parseSegments)
  return out

/-- Replaces TeX's ligatures and the tie with their characters. -/
private def ligatures (s : String) : String :=
  s.replace "---" "—" |>.replace "--" "–" |>.replace "``" "“" |>.replace "''" "”"
    |>.replace "`" "‘" |>.replace "'" "’" |>.replace "~" " "

/-- Puts an accent on the first character of a string. -/
private def applyAccent (accent : String) (base : String) : String :=
  match base.toList with
  | [] => (accents.find? (·.1 == accent)).map (String.singleton ·.2.1) |>.getD ""
  | c :: rest => (Verso.Stem.Unicode.accented accent c).getD (String.singleton c) ++ String.ofList rest

mutual

private partial def plainSegments (segments : Array Segment) : String :=
  segments.foldl (init := "") fun out seg => out ++ plainSegment seg

private partial def plainSegment : Segment → String
  | .text s => ligatures s
  | .group content => plainSegments content
  | .math source => source
  | .command name args =>
    if accents.any (·.1 == name) then
      applyAccent name (plainSegments (args[0]?.getD #[]))
    else if let some s := symbols.lookup name then s
    else if name == "noopsort" then ""
    else if urlCommands.contains name then texSegments (args[0]?.getD #[])
    else if name == "href" || name == "textcolor" then plainSegments (args[1]?.getD #[])
    else if quoteCommands.contains name then "“" ++ plainSegments (args[0]?.getD #[]) ++ "”"
    else args.foldl (init := "") fun out arg => out ++ plainSegments arg

/-- Writes segments as TeX source. -/
private partial def texSegments (segments : Array Segment) : String := Id.run do
  let mut out := ""
  for h : i in [0:segments.size] do
    match segments[i] with
    | .text s => out := out ++ s
    | .group content => out := out ++ "{" ++ texSegments content ++ "}"
    | .math source => out := out ++ "$" ++ source ++ "$"
    | .command name args =>
      out := out ++ "\\" ++ name
      for arg in args do
        out := out ++ "{" ++ texSegments arg ++ "}"
      -- A control word without arguments must be separated from a letter or a space after it.
      if args.isEmpty && name.all Char.isAlpha && !name.isEmpty then
        if let some (.text next) := segments[i + 1]? then
          match next.front? with
          | some c =>
            if c.isAlpha then out := out ++ " "
            else if isWhitespace c then out := out ++ "{}"
          | none => pure ()
  return out

end

public section

/-- Parses the TeX source of a field value. -/
def Text.parse (source : String) : Text :=
  let (segments, _) := parseAll.run source.toList.toArray |>.run 0
  { segments }

/--
Converts structured text to plain Unicode text.

Accent commands become composed characters, and commands that mark up their argument are dropped.
Math is its source.
-/
def Text.toPlain (text : Text) : String := plainSegments text.segments

/-- Writes structured text as TeX source. -/
def Text.toTeX (text : Text) : String := texSegments text.segments

end

/-- Adds an inline to the end of an array, joining adjacent text. -/
private def pushInline {g : Doc.Genre} (out : Array (Doc.Inline g)) (inline : Doc.Inline g) :
    Array (Doc.Inline g) :=
  match out.back?, inline with
  | some (.text s), .text s' => out.pop.push (.text (s ++ s'))
  | _, .concat inlines => inlines.foldl (init := out) fun out i =>
    match out.back?, i with
    | some (.text s), .text s' => out.pop.push (.text (s ++ s'))
    | _, _ => out.push i
  | _, _ => out.push inline

mutual

/-- Converts the segments from index {name}`i` on. -/
private partial def inlineSegments (g : Doc.Genre) (segments : Array Segment) (i : Nat := 0) :
    Array (Doc.Inline g) := Id.run do
  let mut out : Array (Doc.Inline g) := #[]
  for h : j in [i:segments.size] do
    match segments[j] with
    | .command name #[] =>
      -- A declaration applies to the rest of its group.
      if emphDeclarations.contains name then
        return out.push (.emph (inlineSegments g segments (j + 1)))
      else if boldDeclarations.contains name then
        return out.push (.bold (inlineSegments g segments (j + 1)))
      else if otherDeclarations.contains name then
        continue
      else
        out := pushInline out (inlineSegment g segments[j])
    | seg => out := pushInline out (inlineSegment g seg)
  return out

private partial def inlineSegment (g : Doc.Genre) : Segment → Doc.Inline g
  | .text s => .text (ligatures s)
  | .group content => .concat (inlineSegments g content)
  | .math source => .math .inline source
  | seg@(.command name args) =>
    if emphCommands.contains name then .emph (inlineSegments g (args[0]?.getD #[]))
    else if boldCommands.contains name then .bold (inlineSegments g (args[0]?.getD #[]))
    else if codeCommands.contains name then .code (plainSegments (args[0]?.getD #[]))
    else if urlCommands.contains name then
      let url := texSegments (args[0]?.getD #[])
      .link #[.code url] url
    else if name == "href" then
      .link (inlineSegments g (args[1]?.getD #[])) (texSegments (args[0]?.getD #[]))
    else if name == "textcolor" then .concat (inlineSegments g (args[1]?.getD #[]))
    else if accents.any (·.1 == name) || (symbols.lookup name).isSome || name == "noopsort" then
      .text (plainSegment seg)
    else if quoteCommands.contains name then
      .concat (#[.text "“"] ++ inlineSegments g (args[0]?.getD #[]) ++ #[.text "”"])
    else .concat (args.flatMap (inlineSegments g))

end

public section

/--
Converts structured text to inline elements of a genre.

Emphasis, bold, monospace text, links and math become the corresponding inline elements. The rest
is text, as in {name}`Text.toPlain`.
-/
def Text.toInlines (g : Doc.Genre) (text : Text) : Array (Doc.Inline g) :=
  inlineSegments g text.segments

/-- Converts structured text to one inline element of a genre. -/
def Text.toInline (g : Doc.Genre) (text : Text) : Doc.Inline g :=
  match text.toInlines g with
  | #[one] => one
  | inlines => .concat inlines

/-- Returns the value of a field as structured text. -/
def Entry.text? (entry : Entry) (field : String) : Option Text :=
  Text.parse <$> entry.field? field

end

/-- The declarations that set the rest of their group in small capitals. -/
private def smallCapsDeclarations : List String := ["sc", "scshape"]

/-- Checks whether TeX source can contain a command, so that macros don't replace it. -/
public def isKnownCommand (name : String) : Bool :=
  accents.any (·.1 == name) || (symbols.lookup name).isSome || (arities.lookup name).isSome ||
    emphDeclarations.contains name || boldDeclarations.contains name ||
    smallCapsDeclarations.contains name || otherDeclarations.contains name ||
    name == "(" || name == "["

/-- Removes the TeX escapes of the special characters in an address. -/
private def unescapeUrl (url : String) : String :=
  ["_", "%", "#", "&", "~", "$"].foldl (init := url) fun v c => v.replace ("\\" ++ c) c

/-- Applies a function to the characters of rich text, leaving math and code unchanged. -/
private partial def mapText (f : String → String) : RefText.Text → RefText.Text
  | .text s => .text (f s)
  | .emph xs => .emph (xs.map (mapText f))
  | .bold xs => .bold (xs.map (mapText f))
  | .concat xs => .concat (xs.map (mapText f))
  | .link xs url => .link (xs.map (mapText f)) url
  | .other i xs => .other i (xs.map (mapText f))
  | t => t

mutual

/-- Converts the segments from index {name}`i` on to rich text. -/
private partial def refSegments (segments : Array Segment) (i : Nat := 0) :
    Except String (Array RefText.Text) := do
  let mut out := #[]
  for h : j in [i:segments.size] do
    match segments[j] with
    | .command name #[] =>
      -- A declaration applies to the rest of its group.
      if emphDeclarations.contains name then
        return out.push (.emph (← refSegments segments (j + 1)))
      else if boldDeclarations.contains name then
        return out.push (.bold (← refSegments segments (j + 1)))
      else if smallCapsDeclarations.contains name then
        return out.push (.other .smallCaps (← refSegments segments (j + 1)))
      else if otherDeclarations.contains name then
        continue
      else
        out := out.push (← refSegment segments[j])
    | seg => out := out.push (← refSegment seg)
  return out

/-- Converts one segment to rich text. -/
private partial def refSegment : Segment → Except String RefText.Text
  | .text s => pure (.text (ligatures (s.replace "~" "\u00A0")))
  | .math source => pure (.math .inline source)
  | .group content => do
    let inner ← refSegments content
    -- A group that starts with a command is one of BibTeX's special characters, and styles may
    -- change its letter case. Any other group keeps its letter case.
    match content[0]? with
    | some (.command ..) => pure (.concat inner)
    | _ => pure (.other .nocase inner)
  | .command name args => do
    let arg (n : Nat) : Array Segment := args[n]?.getD #[]
    let content (n : Nat) : Except String RefText.Text := (.concat ·) <$> refSegments (arg n)
    let plain (n : Nat) : Except String String := (RefText.plain ∘ .concat) <$> refSegments (arg n)
    if accents.any (·.1 == name) then return .text (applyAccent name (← plain 0))
    -- Styles don't change the letter case of a logo such as `\LaTeX`, as BibTeX keeps the letter
    -- case of command names.
    if let some s := symbols.lookup name then
      return if s.length > 1 && s.any Char.isAlpha then .other .nocase #[.text s] else .text s
    if name == "noopsort" then return .concat #[]
    if emphCommands.contains name then return .emph #[← content 0]
    if boldCommands.contains name then return .bold #[← content 0]
    if codeCommands.contains name then return .code (← plain 0)
    if urlCommands.contains name then
      let url := unescapeUrl (texSegments (arg 0))
      return .link #[.code url] url
    if name == "href" then return .link #[← content 1] (unescapeUrl (texSegments (arg 0)))
    if name == "textsc" then return .other .smallCaps #[← content 0]
    if name == "textsuperscript" then return .other .superscript #[← content 0]
    if name == "textsubscript" then return .other .subscript #[← content 0]
    if name == "textcolor" then return ← content 1
    if quoteCommands.contains name then return .concat #[.text "“", ← content 0, .text "”"]
    if name == "uppercase" || name == "MakeUppercase" then return mapText String.toUpper (← content 0)
    if name == "lowercase" || name == "MakeLowercase" then return mapText String.toLower (← content 0)
    if (arities.lookup name).isSome then return ← content 0
    if isKnownCommand name then return .concat #[]
    throw s!"the TeX command `\\{name}` isn't known"

end

/-- Checks that every unescaped {lit}`$` in TeX source has a partner. -/
private def balancedMath (source : String) : Bool := Id.run do
  let mut count := 0
  let mut escaped := false
  for c in source.toList do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if c == '$' then count := count + 1
  return count % 2 == 0

/--
Converts the TeX source of a field value to rich text.

The conversion fails on a command that it doesn't know and on math that isn't closed.
-/
public def toRefText (source : String) : Except String RefText.Text := do
  unless balancedMath source do throw "a `$` doesn't have a partner"
  let segments ← refSegments (Text.parse source).segments
  return RefText.normalize (.concat segments)

/-- Converts the TeX source of a field value to plain text, failing as {name}`toRefText` does. -/
public def toPlainText (source : String) : Except String String :=
  RefText.plain <$> toRefText source
