/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Server.FileWorker.SemanticHighlighting

set_option doc.verso true

/-!
Verso's semantic tokens are added to the response of Lean's semantic token handler. Where two tokens
overlap, the one whose kind has the higher level is shown: identifiers outrank other syntax, such
as keywords, which outranks code markup. At equal levels, the token that starts later is shown, then
the shorter one, then Lean's. Where the shown token covers only part of the other, the rest of the
other token is still shown.
-/

namespace Verso.Doc.SemanticTokens

open Lean Lsp Server FileWorker

/-- The precedence of a semantic token's kind where tokens overlap. -/
inductive TokenLevel where
  | codeMarkup
  | syntaxBased
  | infoBased
deriving DecidableEq, Repr

def TokenLevel.toNat : TokenLevel → Nat
  | .codeMarkup => 0
  | .syntaxBased => 1
  | .infoBased => 2

def TokenLevel.ofKind (kind : SemanticTokenType) : TokenLevel :=
  match kind with
  | .markupInlineCode | .markupCodeBlock => .codeMarkup
  | .keyword | .modifier | .comment | .string | .number | .regexp | .operator | .leanSorryLike
  | .markupText | .markupHeading | .markupQuote | .markupList | .markupUrl
  | .markupCrossReference => .syntaxBased
  | .variable | .property | .function | .namespace | .type | .class | .enum | .interface | .struct
  | .typeParameter | .parameter | .enumMember | .event | .method | .macro | .decorator => .infoBased

def levelsByNumber : Array TokenLevel :=
  SemanticTokenType.names.filterMap fun name =>
    (fromJson? (α := SemanticTokenType) (toJson name)).toOption.map TokenLevel.ofKind

/-- The level of the token kind numbered {name}`type` in LSP, or the highest level if it's unknown. -/
def TokenLevel.ofNumber (type : Nat) : TokenLevel :=
  match levelsByNumber[type]? with
  | some level => level
  | none => .infoBased

/-- A semantic token on one line, encoded as in LSP. -/
structure Token where
  line : Nat
  start : Nat
  stop : Nat
  type : Nat
  modifiers : Nat
  level : TokenLevel
deriving BEq, Repr

def decode (data : Array Nat) : Array Token :=
  go 0 0 0 (Array.mkEmpty (data.size / 5))
where
  go (i line char : Nat) (out : Array Token) : Array Token :=
    if h : i + 4 < data.size then
      let line' := line + data[i]
      let char := if data[i] == 0 then char + data[i + 1] else data[i + 1]
      let type := data[i + 3]
      let tok := {
        line := line', start := char, stop := char + data[i + 2], type,
        modifiers := data[i + 4], level := .ofNumber type
      }
      go (i + 5) line' char (out.push tok)
    else out
  termination_by data.size - i

def encode (toks : Array Token) : Array Nat := Id.run do
  let mut data := Array.mkEmpty (5 * toks.size)
  let mut line := 0
  let mut char := 0
  for tok in toks do
    let deltaStart := if tok.line == line then tok.start - char else tok.start
    data := data.push (tok.line - line) |>.push deltaStart |>.push (tok.stop - tok.start)
      |>.push tok.type |>.push tok.modifiers
    line := tok.line
    char := tok.start
  return data

def Token.before (t1 t2 : Token) : Bool :=
  t1.line < t2.line || (t1.line == t2.line && t1.stop ≤ t2.start)

def Token.outranks (t1 t2 : Token) : Bool :=
  t1.level.toNat > t2.level.toNat ||
    (t1.level == t2.level && (t1.start > t2.start || (t1.start == t2.start && t1.stop < t2.stop)))

/-- The part of {name}`t` after the column {name}`col`. -/
private def Token.after (t : Token) (col : Nat) : Token := { t with start := max t.start col }

/--
Adds to {name}`out` what can be emitted now of two overlapping tokens where {name}`shown` is shown,
and says whether {name}`shown` ends first.
-/
@[inline] private def overlap (out : Array Token) (shown hidden : Token) : Array Token × Bool :=
  let out :=
    if hidden.start < shown.start then out.push { hidden with stop := shown.start } else out
  if shown.stop < hidden.stop then (out.push shown, true) else (out, false)

/--
Merges two arrays of tokens, each sorted and without overlaps, into one sorted array without
overlaps.
-/
def merge (leanToks versoToks : Array Token) : Array Token :=
  go 0 0 0 0 (Array.mkEmpty (leanToks.size + versoToks.size))
where
  -- `i` and `j` index the current tokens, which are emitted up to the columns `lDone` and `vDone`.
  go (i j lDone vDone : Nat) (out : Array Token) : Array Token :=
    if hi : i < leanToks.size then
      let l := leanToks[i].after lDone
      if hj : j < versoToks.size then
        let v := versoToks[j].after vDone
        if l.before v then
          go (i + 1) j 0 vDone (out.push l)
        else if v.before l then
          go i (j + 1) lDone 0 (out.push v)
        else if versoToks[j].outranks leanToks[i] then
          let (out, versoEndsFirst) := overlap out v l
          if versoEndsFirst then
            go i (j + 1) v.stop 0 out
          else
            go (i + 1) j 0 vDone out
        else
          let (out, leanEndsFirst) := overlap out l v
          if leanEndsFirst then
            go (i + 1) j 0 l.stop out
          else
            go i (j + 1) lDone 0 out
      else
        go (i + 1) j 0 vDone (out.push l)
    else if hj : j < versoToks.size then
      go i (j + 1) lDone 0 (out.push (versoToks[j].after vDone))
    else
      out
  termination_by (leanToks.size - i) + (versoToks.size - j)

/-- The token for {name}`tok`, if it is on one line. -/
def Token.ofAbsolute? (tok : AbsoluteLspSemanticToken) : Option Token := do
  guard <| tok.pos.line == tok.tailPos.line
  return {
    line := tok.pos.line, start := tok.pos.character, stop := tok.tailPos.character,
    type := tok.type.toNat, modifiers := tok.modifiers.toBits, level := .ofKind tok.type
  }

end SemanticTokens

open Lean Lsp Server FileWorker SemanticTokens in
/--
Adds {name}`toks` to {name}`response`, the response of Lean's semantic token handler for the range
from {name}`beginPos` to {name}`endPos?`.

Only the tokens that start in the range and fit on one line are added.
-/
public def addSemanticTokens (text : FileMap) (beginPos : String.Pos.Raw)
    (endPos? : Option String.Pos.Raw) (toks : Array LeanSemanticToken)
    (response : SemanticTokens) : SemanticTokens :=
  let toks := toks.map fun tok => { tok with priority := (TokenLevel.ofKind tok.type).toNat }
  let toks := computeAbsoluteLspSemanticTokens text beginPos endPos? toks
  -- Resolves the overlaps among `toks` by the priorities set above and sorts them.
  let toks := (handleOverlappingSemanticTokens toks).filterMap Token.ofAbsolute?
  if toks.isEmpty then response
  else { response with data := encode (merge (decode response.data) toks) }
