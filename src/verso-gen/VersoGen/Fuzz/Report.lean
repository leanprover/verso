/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Difference

set_option doc.verso true

/-!
Renders the semantic oracle's differences as annotated file content in the style of the Rust
compiler's messages. Positions are given as in {name}`Lean.Position`, with lines counted from 1 and
columns counted in code points from 0.
-/

namespace VersoGen.Fuzz

open Lean Lean.Lsp

open Verso.Doc.Concrete (BlockOutline)

/-- A position as {lit}`line:character`, with lines counted from 1 and characters as in LSP. -/
public def showPos (p : Lsp.Position) : String := s!"{p.line + 1}:{p.character}"

/-- A range as {lit}`line:character-line:character`, with lines counted from 1. -/
public def showRange (r : Lsp.Range) : String := s!"{showPos r.start}-{showPos r.end}"

def showLeanPos (p : Lean.Position) : String := s!"{p.line}:{p.column}"

def spaces (n : Nat) : String := "".pushn ' ' n

def expandTabs (s : String) : String := s.replace "\t" "    "

def displayWidth (s : String) : Nat := (expandTabs s).length

/-- The number of characters shown on each side of a differing span. -/
def excerptContext : Nat := 24

/-- The largest number of characters shown of a differing span or a JSON value. -/
def excerptLimit : Nat := 80

/-- A text on one line, with each line break shown as {lit}`↵` and each tab as four spaces. -/
def oneLine (s : String) : String := expandTabs (s.replace "\n" "↵")

/-- Shortens a text to {name}`n` characters followed by {lit}`…` when it is longer. -/
def abbreviate (s : String) (n : Nat := excerptLimit) : String :=
  if s.length ≤ n then s else (s.take n).copy ++ "…"

/--
Shortens printed JSON like {name}`abbreviate`, without cutting inside an escape sequence.
-/
def abbreviateJson (s : String) (n : Nat := excerptLimit) : String :=
  if s.length ≤ n then s
  else
    -- The kept text, the escape sequence being read, the characters it still needs, the number of
    -- kept characters, and whether the limit is reached.
    let step (state : String × String × Nat × Nat × Bool) (c : Char) :=
      let (kept, escape, pending, count, full) := state
      if full then state
      else if pending > 0 then
        let escape := escape.push c
        let pending := if escape == "\\u" then 4 else pending - 1
        if pending > 0 then (kept, escape, pending, count, full)
        else if count + escape.length ≤ n then (kept ++ escape, "", 0, count + escape.length, false)
        else (kept, "", 0, count, true)
      else if c == '\\' then (kept, "\\", 1, count, full)
      else if count + 1 ≤ n then (kept.push c, "", 0, count + 1, false)
      else (kept, "", 0, count, true)
    (s.foldl step ("", "", 0, 0, false)).1 ++ "…"

/--
A one-line excerpt of {name}`text` around the span from {name}`start` to {name}`stop`, with the
span's column in the excerpt and its width, which is at least 1.
-/
def excerpt (text : String) (start stop : text.Pos) : String × Nat × Nat :=
  let before := (text.sliceTo start).copy
  let after := (text.sliceFrom stop).copy
  let before := if before.length ≤ excerptContext then before
    else "…" ++ (before.takeEnd excerptContext).copy
  let after := if after.length ≤ excerptContext then after
    else (after.take excerptContext).copy ++ "…"
  let span := oneLine (abbreviate (text.extract start stop))
  let before := oneLine before
  (before ++ span ++ oneLine after, before.length, max 1 span.length)

/-- An excerpt of a server's text with carets under the span from {name}`start` to {name}`stop`. -/
def excerptLines (server : ServerRole) (text : String) (start stop : text.Pos) : Array String :=
  let lead := s!"  {server.describe} server: "
  let (shown, column, width) := excerpt text start stop
  #[lead ++ shown, spaces (lead.length + column) ++ "".pushn '^' width]

/-- The annotation lines that show where the two servers' texts differ. -/
def textLines (inc cold : String) : Array String :=
  let { incStart, incStop, coldStart, coldStop } := DifferingSpans.of inc cold
  excerptLines .reElaborating inc incStart incStop ++ excerptLines .cold cold coldStart coldStop

/-- The annotation lines that show each server's value at a {name}`JsonDifference`'s path. -/
def valueLines (d : JsonDifference) : Array String :=
  let value (v? : Option Json) := (v?.map (oneLine <| abbreviateJson ·.compress)).getD "no value"
  #[s!"  re-elaborating server: {value d.inc?}", s!"  cold server: {value d.cold?}"]

/--
A path into a JSON value as {lit}`[0].children[2].range`, or {lit}`the top level` for the empty
path.
-/
def showPath (path : Array JsonStep) : String :=
  if path.isEmpty then "the top level"
  else path.foldl (init := "") fun s step =>
    match step with
    | .index i => s ++ s!"[{i}]"
    | .key k => if s.isEmpty then k else s ++ "." ++ k

def SemanticToken.describe (pos : Lsp.Position → String) (t : SemanticToken) : String :=
  let modifiers := if t.modifiers.isEmpty then "" else s!", modifiers {t.modifiers.toList}"
  s!"{pos ⟨t.line, t.character⟩}, length {t.length}, type {t.tokenType}{modifiers}"

/-- The lines of a diagnostic's message, indented, with tabs as four spaces. -/
def messageLines (d : Server.TextDiagnostic) : Array String :=
  (d.text.split '\n').toArray.map ("  " ++ expandTabs ·.copy)

/--
A change's label, which stands beside the carets, and the annotation lines that show each server's
value.
-/
def Change.annotation (pos : Lsp.Position → String) : Change → String × Array String
  | .diagnostic inc cold _ =>
    let firstLine := abbreviate (inc.text.takeWhile (· != '\n')).copy
    let label := if inc.kind == cold.kind then
        if firstLine.isEmpty then s!"the {inc.kind} messages differ"
        else s!"the {inc.kind} messages differ: {firstLine}"
      else if inc.severity == cold.severity then
        s!"the diagnostics are {inc.kind} in the re-elaborating server, {cold.kind} in the cold \
          server"
      else s!"the severities differ: {inc.kind} in the re-elaborating server, {cold.kind} in the \
        cold server"
    (label, if inc.text == cold.text then #[] else textLines inc.text cold.text)
  | .onlyDiagnostic server d =>
    (s!"{d.kind} only in the {server.describe} server:", messageLines d)
  | .shown server mismatch d =>
    let label := match mismatch with
      | .otherServer => s!"{d.kind} shown only by the editor of the {server.describe} server:"
      | .notInteractive => s!"{d.kind} published by the {server.describe} server, but not \
          among its interactive diagnostics:"
      | .notShown => s!"{d.kind} among the interactive diagnostics of the {server.describe} \
          server, but not shown by its editor:"
    (label, messageLines d)
  | .symbols d => (s!"the document symbols differ at {showPath d.path}", valueLines d)
  | .folding d => (s!"the folding ranges differ at {showPath d.path}", valueLines d)
  | .hover _ d _ =>
    let side (hover : Json) :=
      if hover == .null then "no hover" else oneLine (abbreviate (hoverText hover))
    let inc := hoverText d.incResponse
    let cold := hoverText d.coldResponse
    if d.incResponse == .null || d.coldResponse == .null then
      let server := if d.coldResponse == .null then "re-elaborating" else "cold"
      (s!"the hover is only in the {server} server", #[
        s!"  re-elaborating server: {side d.incResponse}",
        s!"  cold server: {side d.coldResponse}"])
    else if inc == cold then (s!"the hovers differ at {showPath d.path}", valueLines d)
    else ("the hovers' contents differ", textLines inc cold)
  | .proofState _ d _ =>
    let side (response : Json) :=
      if response == .null then "no proof state"
      else oneLine (abbreviate (proofStateText response))
    let inc := proofStateText d.incResponse
    let cold := proofStateText d.coldResponse
    if d.incResponse == .null || d.coldResponse == .null then
      let server := if d.coldResponse == .null then "re-elaborating" else "cold"
      (s!"the proof state is only in the {server} server", #[
        s!"  re-elaborating server: {side d.incResponse}",
        s!"  cold server: {side d.coldResponse}"])
    else if inc == cold then (s!"the proof states differ at {showPath d.path}", valueLines d)
    else ("the proof states differ", textLines inc cold)
  | .definition _ d => (s!"go to definition differs at {showPath d.path}", valueLines d)
  | .highlight _ d => (s!"the highlights differ at {showPath d.path}", valueLines d)
  | .tokens d index inc? cold? =>
    let token (t? : Option SemanticToken) := (t?.map (·.describe pos)).getD "no token"
    (s!"semantic token {index} differs, and the responses first differ at {showPath d.path}",
      #[s!"  re-elaborating server: {token inc?}", s!"  cold server: {token cold?}"])

/-- The line of a block outline's first character, counted from 0. -/
def firstLine (b : BlockOutline) : Nat :=
  (b.range?.map (·.startPosition.line - 1)).getD 0

/-- The line of a block outline's last character, counted from 0. -/
def lastLine (b : BlockOutline) : Nat :=
  (b.range?.map (·.stopPosition.line - 1)).getD 0

def describeBlock : Option BlockOutline → String
  | some { kind, range? := some r, .. } =>
    s!"{kind} at {showLeanPos r.startPosition}-{showLeanPos r.stopPosition}"
  | some b => s!"{b.kind}"
  | none => "none"

def BlockContext.notes : BlockContext → Array String
  | .inBlock before? block after? => #[s!"top-level block: {describeBlock (some block)}",
      s!"block before: {describeBlock before?}", s!"block after: {describeBlock after?}"]
  | .outside before? after? => #["top-level block: none, the range isn't in a top-level block",
      s!"block before: {describeBlock before?}", s!"block after: {describeBlock after?}"]

/--
The first and last lines, counted from 0, shown for a range on the lines from {name}`first` to
{name}`last`: the range's top-level block with its neighbors, or two lines on each side outside a
block.
-/
def shownLines (context? : Option BlockContext) (first last : Nat) : Nat × Nat :=
  match context? with
  | some (.inBlock before? block after?) =>
    (min (firstLine (before?.getD block)) first, max (lastLine (after?.getD block)) last)
  | _ => (first - 2, last + 2)

/-- Renders a difference in {name}`text`, naming {name}`file` as the text's file. -/
public def Difference.render (d : Difference) (text : String) (file : String) : String := Id.run do
  let fileMap := FileMap.ofString text
  let leanPos (p : Lsp.Position) := fileMap.toPosition (fileMap.lspPosToUtf8Pos p)
  let (label, annotation) := d.change.annotation (showLeanPos ∘ leanPos)
  let some r := d.range?
    | return "\n".intercalate ([s!" --> {file}", "  |", s!"  | {label}"] ++
        (annotation.map ("  | " ++ ·)).toList)
  let lines := (text.split '\n').toArray.map (·.copy)
  let (rangeStart, rangeEnd) := (leanPos r.start, leanPos r.end)
  let (startLine, endLine) := (rangeStart.line - 1, rangeEnd.line - 1)
  let multiline := endLine > startLine
  -- A range that ends at the start of a line doesn't underline that line.
  let lastLine := if multiline && rangeEnd.column == 0 then endLine - 1 else endLine
  let (first, last) := shownLines d.context? startLine lastLine
  let last := min last (lines.size - 1)
  let first := min first last
  let labelLine := min lastLine last
  let width := (toString (last + 1)).length
  let gutter := spaces (width + 1) ++ "|"
  let annotated (s : String) := if s.isEmpty then gutter else gutter ++ " " ++ s
  let mut out := #[s!"{spaces width}--> {file}:{showLeanPos rangeStart}", gutter]
  for l in first...(last + 1) do
    let source := lines[l]?.getD ""
    let number := toString (l + 1)
    out := out.push (spaces (width - number.length) ++ number ++ " |" ++
      (if source.isEmpty then "" else " " ++ expandTabs source))
    let underlined := startLine ≤ l && l ≤ lastLine && !(multiline && source.isEmpty)
    let column (c : Nat) := displayWidth (source.take c).copy
    let mut carets := ""
    if underlined then
      let from_ := if l == startLine then column rangeStart.column else 0
      let to := if l == endLine then column rangeEnd.column else displayWidth source
      carets := spaces from_ ++ "".pushn '^' (max 1 (to - from_))
    if l == labelLine then
      out := out.push (annotated (if carets.isEmpty then label else carets ++ " " ++ label))
      out := out ++ annotation.map annotated
    else if underlined then
      out := out.push (annotated carets)
  out := out.push gutter
  if let some context := d.context? then
    out := out ++ context.notes.map (spaces (width + 1) ++ "= " ++ ·)
  return "\n".intercalate out.toList
