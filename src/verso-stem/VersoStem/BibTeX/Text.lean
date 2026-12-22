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
import VersoUtil.Strings

set_option doc.verso true

/-!
Structured text for the values of BibTeX fields.

A field value is TeX source. {lit}`Text.parse` reads the
subset of TeX that bibliographies use: accent and symbol commands, text commands such as
{lit}`\emph`, brace groups and math.
-/

namespace Verso.Stem.BibTeX

open Lean (ToJson FromJson ToExpr)
open Verso.Strings (skipWhile skipString?)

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
  /-- Math, as the source between the delimiters. Displayed math is set apart from the text. -/
  | math (display : Bool) (source : String)
  /-- Math that starts with the delimiter {name}`opening` and isn't closed. -/
  | unclosedMath (opening : String) (source : String)
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

/-- Structured text. -/
structure Text where
  segments : Array Segment
deriving Repr, BEq, Hashable, Inhabited, ToJson, FromJson, ToExpr

end

open Verso.Stem.Unicode (accentMark? accented spacingAccent)

/-- The commands that stand for a fixed string. -/
private def symbols : Array (String × String) := #[
  ("ss", "ß"), ("o", "ø"), ("O", "Ø"), ("l", "ł"), ("L", "Ł"), ("ae", "æ"), ("AE", "Æ"),
  ("oe", "œ"), ("OE", "Œ"), ("aa", "å"), ("AA", "Å"), ("i", "ı"), ("j", "ȷ"), ("dh", "ð"),
  ("DH", "Ð"), ("th", "þ"), ("TH", "Þ"), ("dj", "đ"), ("DJ", "Đ"), ("ng", "ŋ"), ("NG", "Ŋ"),
  ("&", "&"), ("%", "%"), ("$", "$"), ("#", "#"), ("_", "_"), ("{", "{"), ("}", "}"),
  (" ", " "), (",", " "), ("-", ""), ("/", ""), ("@", ""), ("\\", " "), ("relax", ""),
  ("textendash", "–"), ("textemdash", "—"), ("dots", "…"), ("ldots", "…"),
  ("textellipsis", "…"), ("TeX", "TeX"), ("LaTeX", "LaTeX"), ("BibTeX", "BibTeX"),
  ("copyright", "©"), ("S", "§"), ("P", "¶"), ("pounds", "£"), ("textbackslash", "\\"),
  ("textbraceleft", "{"), ("textbraceright", "}"),
  ("textasciitilde", "~"), ("textasciicircum", "^"), ("textquoteleft", "‘"),
  ("textquoteright", "’"), ("textquotedblleft", "“"), ("textquotedblright", "”"),
  ("slash", "/"), ("textregistered", "®"), ("texttrademark", "™"), ("textdegree", "°")
]

/-- The commands that take arguments, with the number of arguments. -/
private def arities : Array (String × Nat) := #[
  ("emph", 1), ("textit", 1), ("textsl", 1), ("textbf", 1), ("texttt", 1), ("textsc", 1),
  ("textrm", 1), ("textsf", 1), ("textup", 1), ("textmd", 1), ("textnormal", 1), ("text", 1),
  ("mbox", 1), ("hbox", 1), ("underline", 1), ("uppercase", 1), ("lowercase", 1),
  ("MakeUppercase", 1), ("MakeLowercase", 1), ("textsuperscript", 1), ("textsubscript", 1),
  ("enquote", 1), ("mkbibquote", 1), ("mkbibemph", 1), ("mkbibbold", 1), ("url", 1), ("path", 1),
  ("nolinkurl", 1), ("href", 2), ("textcolor", 2), ("noopsort", 1)
]

/-- The string that a command stands for, if it stands for a fixed string. -/
private def symbol? (name : String) : Option String := (symbols.find? (·.1 == name)).map (·.2)

/-- The number of arguments of a command. Other commands don't take arguments. -/
private def arity? (name : String) : Option Nat :=
  if (accentMark? name).isSome then some 1 else (arities.find? (·.1 == name)).map (·.2)

private def arity (name : String) : Nat := (arity? name).getD 0

/-- The commands that emphasize their argument. -/
private def emphCommands : Array String := #["emph", "textit", "textsl", "mkbibemph"]

/-- The commands that set their argument in bold. -/
private def boldCommands : Array String := #["textbf", "mkbibbold"]

/-- The commands that set their argument in a monospace font. -/
private def codeCommands : Array String := #["texttt"]

/-- The commands that have a URL as their argument. -/
private def urlCommands : Array String := #["url", "path", "nolinkurl"]

/-- The commands that quote their argument. -/
private def quoteCommands : Array String := #["enquote", "mkbibquote"]

/-- The declarations that emphasize the rest of their group. -/
private def emphDeclarations : Array String := #["em", "it", "itshape", "sl", "slshape"]

/-- The declarations that set the rest of their group in bold. -/
private def boldDeclarations : Array String := #["bf", "bfseries"]

/-- The declarations that don't have a counterpart in the output. -/
private def otherDeclarations : Array String := #[
  "rm", "sf", "tt", "sc", "rmfamily", "sffamily", "ttfamily", "scshape", "upshape", "mdseries",
  "normalfont", "tiny", "scriptsize", "footnotesize", "small", "normalsize", "large", "Large",
  "LARGE", "huge", "Huge", "protect", "noindent"
]

/-- A parser over the text {name}`input`. The state is the position of the next character. -/
private abbrev ParseM (input : String) := StateM input.Pos

variable {input : String}

/-- The next character and the position after it. -/
private def peek? : ParseM input (Option (Char × input.Pos)) := do
  let p ← get
  if h : p ≠ input.endPos then return some (p.get h, p.next h) else return none

/-- Moves past the characters that satisfy {name}`f`. -/
private def skip (f : Char → Bool) : ParseM input Unit := modify (skipWhile · f)

/--
Reads one argument of a command as literal text: the source of a group, without its braces, or one
character.
-/
private def literalArgument : ParseM input (Array Segment) := do
  skip isWhitespace
  let some (c, next) ← peek?
    | return #[]
  set next
  if c != '{' then return #[.text (String.singleton c)]
  let mut out := ""
  let mut depth := 1
  repeat
    let some (c, next) ← peek?
      | break
    set next
    if c == '{' then
      depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth == 0 then break
    out := out.push c
  return #[.text out]

/-- Moves past a closing brace, if there is one. -/
private def skipClose : ParseM input Unit := do if let some ('}', next) ← peek? then set next

/--
Reads math up to its closing delimiter and skips the delimiter.

The math starts with the delimiter {name}`opening` and is displayed when {name}`display` is true.
Math that is still open at the end of the input is unclosed.
-/
private def mathUntil (opening close : String) (display : Bool) : ParseM input Segment := do
  let mut out := ""
  repeat
    let some (c, next) ← peek?
      | return .unclosedMath opening out
    if c == '\\' && ! close.startsWith "\\" then
      -- An escaped character doesn't close the math.
      out := out.push c
      set next
      if let some (c', next') ← peek? then
        out := out.push c'
        set next'
      continue
    if let some after := skipString? (← get) close then
      set after
      return .math display out
    out := out.push c
    set next
  return .unclosedMath opening out

mutual

/-- Parses segments up to the end of the input or of the enclosing group. -/
private partial def parseSegments : ParseM input (Array Segment) := do
  let mut out : Array Segment := #[]
  let mut text := ""
  repeat
    let some (c, next) ← peek?
      | break
    if c == '}' then break
    if c == '{' || c == '$' || c == '\\' then
      unless text.isEmpty do
        out := out.push (.text text)
        text := ""
    set next
    if c == '{' then
      let content ← parseSegments
      skipClose
      out := out.push (.group content)
    else if c == '$' then
      if let some ('$', next') ← peek? then
        set next'
        out := out.push (← mathUntil "$$" "$$" true)
      else
        out := out.push (← mathUntil "$" "$" false)
    else if c == '\\' then
      out := out.push (← parseCommand)
    else
      text := text.push c
  unless text.isEmpty do
    out := out.push (.text text)
  return out

/-- Parses a command after its backslash. -/
private partial def parseCommand : ParseM input Segment := do
  let some (c, next) ← peek?
    | return .text "\\"
  let name ←
    if c.isAlpha then do
      let start ← get
      skip Char.isAlpha
      let name := input.extract start (← get)
      -- TeX skips the whitespace after a control word.
      skip isWhitespace
      pure name
    else do
      set next
      pure (String.singleton c)
  if name == "(" then return ← mathUntil "\\(" "\\)" false
  if name == "[" then return ← mathUntil "\\[" "\\]" true
  let mut args := #[]
  for i in 0...arity name do
    -- An address is literal text, in which characters such as `$` have no special meaning.
    let isAddress := urlCommands.contains name || (name == "href" && i == 0)
    args := args.push (← if isAddress then literalArgument else parseArgument)
  return .command name args

/-- Parses one argument of a command: a group, a command, or one character. -/
private partial def parseArgument : ParseM input (Array Segment) := do
  skip isWhitespace
  match ← peek? with
  | none | some ('}', _) => return #[]
  | some ('{', next) =>
    set next
    let content ← parseSegments
    skipClose
    return content
  | some ('\\', next) =>
    set next
    return #[← parseCommand]
  | some (c, next) =>
    set next
    return #[.text (String.singleton c)]

end

/-- Parses everything, including closing braces that lack an opening brace. -/
private partial def parseAll : ParseM input (Array Segment) := do
  let mut out ← parseSegments
  -- A closing brace that lacks an opening brace is dropped.
  while let some (_, next) ← peek? do
    set next
    out := out ++ (← parseSegments)
  return out

/-- Replaces TeX's ligatures and the tie with their characters. -/
private def ligatures (s : String) : String :=
  s.replace "---" "—"
    |>.replace "--" "–"
    |>.replace "``" "“"
    |>.replace "''" "”"
    |>.replace "`" "‘"
    |>.replace "'" "’"
    |>.replace "~" " "

/--
Puts a combining mark on the first character of a string. Without a character, the result is the
accent that TeX prints by itself.
-/
private def applyAccent (mark : Char) (base : String) : String :=
  match base.front? with
  | some c => accented mark c ++ (base.drop 1).copy
  | none => spacingAccent mark

mutual

private partial def plainSegments (segments : Array Segment) : String :=
  segments.foldl (init := "") fun out seg => out ++ plainSegment seg

private partial def plainSegment : Segment → String
  | .text s => ligatures s
  | .group content => plainSegments content
  | .math _ source => source
  | .unclosedMath opening source => opening ++ source
  | .command name #[arg] =>
    if let some mark := accentMark? name then
      applyAccent mark (plainSegments arg)
    else if name == "noopsort" then
      ""
    else if urlCommands.contains name then
      texSegments arg
    else if quoteCommands.contains name then
      "“" ++ plainSegments arg ++ "”"
    else if name == "uppercase" || name == "MakeUppercase" then
      (plainSegments arg).toUpper
    else if name == "lowercase" || name == "MakeLowercase" then
      (plainSegments arg).toLower
    else
      plainSegments arg
  | .command name #[first, second] =>
    if name == "href" || name == "textcolor" then
      plainSegments second
    else
      plainSegments first ++ plainSegments second
  | .command name args =>
    if let some s := symbol? name then
      s
    else
      args.foldl (init := "") fun out arg => out ++ plainSegments arg

/-- Writes segments as TeX source. -/
private partial def texSegments (segments : Array Segment) : String := Id.run do
  let mut out := ""
  for h : i in 0...segments.size do
    match segments[i] with
    | .text s => out := out ++ s
    | .group content => out := out ++ "{" ++ texSegments content ++ "}"
    | .math false source => out := out ++ "$" ++ source ++ "$"
    | .math true source => out := out ++ "\\[" ++ source ++ "\\]"
    | .unclosedMath opening source => out := out ++ opening ++ source
    | .command name args =>
      out := out ++ "\\" ++ name
      for arg in args do
        out := out ++ "{" ++ texSegments arg ++ "}"
      -- A control word without arguments must be separated from a letter or a space after it.
      if args.isEmpty && name.all Char.isAlpha && !name.isEmpty then
        if let some (.text next) := segments[i + 1]? then
          match next.front? with
          | some c =>
            if c.isAlpha then
              out := out ++ " "
            else if isWhitespace c then
              out := out ++ "{}"
          | none => pure ()
  return out

end

public section

/-- Parses the TeX source of a field value. -/
def Text.parse (source : String) : Text :=
  let (segments, _) := (parseAll (input := source)).run source.startPos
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
private def pushInline {g : Doc.Genre} (out : Array (Doc.Inline g)) (inline : Doc.Inline g)
    : Array (Doc.Inline g) :=
  match out.back?, inline with
  | some (.text s), .text s' => out.pop.push (.text (s ++ s'))
  | _, .concat inlines =>
    inlines.foldl (init := out) fun out i =>
      match out.back?, i with
      | some (.text s), .text s' => out.pop.push (.text (s ++ s'))
      | _, _ => out.push i
  | _, _ => out.push inline

mutual

/-- Converts the segments from index {name}`i` on. -/
private partial def inlineSegments (g : Doc.Genre) (segments : Array Segment) (i : Nat := 0)
    : Array (Doc.Inline g) := Id.run do
  let mut out : Array (Doc.Inline g) := #[]
  for h : j in i...segments.size do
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
  | .math display source => .math (if display then .display else .inline) source
  | .unclosedMath opening source => .text (opening ++ source)
  | seg@(.command name #[arg]) =>
    if emphCommands.contains name then
      .emph (inlineSegments g arg)
    else if boldCommands.contains name then
      .bold (inlineSegments g arg)
    else if codeCommands.contains name then
      .code (plainSegments arg)
    else if urlCommands.contains name then
      let url := texSegments arg
      .link #[.code url] url
    else if (accentMark? name).isSome || name == "noopsort" then
      .text (plainSegment seg)
    else if quoteCommands.contains name then
      .concat (#[.text "“"] ++ inlineSegments g arg ++ #[.text "”"])
    else
      .concat (inlineSegments g arg)
  | .command name #[first, second] =>
    if name == "href" then
      .link (inlineSegments g second) (texSegments first)
    else if name == "textcolor" then
      .concat (inlineSegments g second)
    else
      .concat (inlineSegments g first ++ inlineSegments g second)
  | seg@(.command name args) =>
    if (symbol? name).isSome then
      .text (plainSegment seg)
    else
      .concat (args.flatMap (inlineSegments g))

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
def Entry.text? (entry : Entry) (field : String) : Option Text := Text.parse <$> entry.field? field

end

/-- The declarations that set the rest of their group in small capitals. -/
private def smallCapsDeclarations : Array String := #["sc", "scshape"]

/-- Checks whether TeX source can contain a command, so that macros don't replace it. -/
public def isKnownCommand (name : String) : Bool :=
  (symbol? name).isSome || (arity? name).isSome || emphDeclarations.contains name
    || boldDeclarations.contains name || smallCapsDeclarations.contains name
    || otherDeclarations.contains name || name == "(" || name == "["

/-- Removes the TeX escapes of the special characters in an address. -/
private def unescapeUrl (url : String) : String :=
  #["_", "%", "#", "&", "~", "$"].foldl (init := url) fun v c => v.replace ("\\" ++ c) c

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
private partial def refSegments (segments : Array Segment) (i : Nat := 0)
    : Except String (Array RefText.Text) := do
  let mut out := #[]
  for h : j in i...segments.size do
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
  | .math display source => pure (.math (if display then .display else .inline) source)
  | .unclosedMath opening _ => throw s!"the math that starts with `{opening}` isn't closed"
  | .group content => do
    let inner ← refSegments content
    -- A group that starts with a command is one of BibTeX's special characters, and styles may
    -- change its letter case. Any other group keeps its letter case.
    match content[0]? with
    | some (.command ..) => pure (.concat inner)
    | _ => pure (.other .nocase inner)
  | .command name args => do
    let content (arg : Array Segment) : Except String RefText.Text :=
      (.concat ·) <$> refSegments arg
    let plain (arg : Array Segment) : Except String String :=
      (RefText.plain ∘ .concat) <$> refSegments arg
    match args with
    | #[arg] =>
      if let some mark := accentMark? name then return .text (applyAccent mark (← plain arg))
      if name == "noopsort" then return .concat #[]
      if emphCommands.contains name then return .emph #[← content arg]
      if boldCommands.contains name then return .bold #[← content arg]
      if codeCommands.contains name then return .code (← plain arg)
      if urlCommands.contains name then
        let url := unescapeUrl (texSegments arg)
        return .link #[.code url] url
      if name == "textsc" then return .other .smallCaps #[← content arg]
      if name == "textsuperscript" then return .other .superscript #[← content arg]
      if name == "textsubscript" then return .other .subscript #[← content arg]
      if quoteCommands.contains name then return .concat #[.text "“", ← content arg, .text "”"]
      if name == "uppercase" || name == "MakeUppercase" then
        return mapText String.toUpper (← content arg)
      if name == "lowercase" || name == "MakeLowercase" then
        return mapText String.toLower (← content arg)
      content arg
    | #[first, second] =>
      if name == "href" then return .link #[← content second] (unescapeUrl (texSegments first))
      if name == "textcolor" then return ← content second
      return .concat #[← content first, ← content second]
    | _ =>
      -- Styles don't change the letter case of a logo such as `\LaTeX`, as BibTeX keeps the
      -- letter case of command names.
      if let some s := symbol? name then
        return if s.length > 1 && s.any Char.isAlpha then .other .nocase #[.text s] else .text s
      if isKnownCommand name then return .concat #[]
      throw s!"the TeX command `\\{name}` isn't known"

end

/--
Converts the TeX source of a field value to rich text.

The conversion fails on a command that it doesn't know and on math that isn't closed.
-/
public def toRefText (source : String) : Except String RefText.Text := do
  let segments ← refSegments (Text.parse source).segments
  return RefText.normalize (.concat segments)

/-- Converts the TeX source of a field value to plain text, failing as {name}`toRefText` does. -/
public def toPlainText (source : String) : Except String String :=
  RefText.plain <$> toRefText source
