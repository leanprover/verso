/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Plausible
import all Verso.Doc.SemanticTokens

/-!
Tests the merge of Verso's semantic tokens into Lean's response.
-/

namespace Verso.Tests.SemanticTokens

open Verso.Doc.SemanticTokens
open Lean Lsp
open Errata
open Plausible Gen

private def tok (line start stop : Nat) (kind : SemanticTokenType) : Token :=
  { line, start, stop, type := kind.toNat, modifiers := 0, level := .ofKind kind }

/-! # Levels of Token Kinds -/

-- Each kind's number has the kind's level.
#test_guard TokenLevel.ofNumber SemanticTokenType.markupCodeBlock.toNat == .codeMarkup
#test_guard TokenLevel.ofNumber SemanticTokenType.markupInlineCode.toNat == .codeMarkup
#test_guard TokenLevel.ofNumber SemanticTokenType.keyword.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.leanSorryLike.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupText.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupHeading.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupQuote.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupList.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupUrl.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.markupCrossReference.toNat == .syntaxBased
#test_guard TokenLevel.ofNumber SemanticTokenType.variable.toNat == .infoBased
#test_guard TokenLevel.ofNumber SemanticTokenType.property.toNat == .infoBased
#test_guard TokenLevel.ofNumber SemanticTokenType.function.toNat == .infoBased

-- Every kind in Lean's legend has a level.
#test_guard levelsByNumber.size == SemanticTokenType.names.size

-- A number outside Lean's legend has the highest level.
#test_guard TokenLevel.ofNumber SemanticTokenType.names.size == .infoBased

/-! # Decoding and Encoding -/

-- A response's data decodes to tokens with absolute positions and encodes back to the same data.
#test_guard
  let code := SemanticTokenType.markupCodeBlock.toNat
  let kw := SemanticTokenType.keyword.toNat
  let var := SemanticTokenType.variable.toNat
  let data := #[0, 0, 4, code, 0, 0, 4, 3, kw, 0, 0, 3, 5, code, 0, 1, 2, 1, var, 0]
  decode data == #[
    tok 0 0 4 .markupCodeBlock, tok 0 4 7 .keyword, tok 0 7 12 .markupCodeBlock,
    tok 1 2 3 .variable] &&
  encode (decode data) == data

/-! # Merging -/

-- A keyword inside a code line splits the line around it.
#test_guard merge #[tok 0 0 20 .markupCodeBlock] #[tok 0 5 8 .keyword] ==
  #[tok 0 0 5 .markupCodeBlock, tok 0 5 8 .keyword, tok 0 8 20 .markupCodeBlock]

-- An info token wins over a syntax token on the same span, whichever side each one is on.
#test_guard merge #[tok 0 4 5 .variable] #[tok 0 4 5 .keyword] == #[tok 0 4 5 .variable]
#test_guard merge #[tok 0 4 5 .keyword] #[tok 0 4 5 .property] == #[tok 0 4 5 .property]

-- At equal levels, the token that starts later wins: inline code in a code line splits the line.
#test_guard merge #[tok 0 0 10 .markupCodeBlock] #[tok 0 4 6 .markupInlineCode] ==
  #[tok 0 0 4 .markupCodeBlock, tok 0 4 6 .markupInlineCode, tok 0 6 10 .markupCodeBlock]

-- At equal levels and starts, the shorter token wins, whichever side each one is on.
#test_guard merge #[tok 0 0 10 .markupCodeBlock] #[tok 0 0 4 .markupInlineCode] ==
  #[tok 0 0 4 .markupInlineCode, tok 0 4 10 .markupCodeBlock]
#test_guard merge #[tok 0 0 4 .markupInlineCode] #[tok 0 0 10 .markupCodeBlock] ==
  #[tok 0 0 4 .markupInlineCode, tok 0 4 10 .markupCodeBlock]

-- Of two tokens with the same span and level, Lean's token is shown.
#test_guard merge #[tok 0 2 6 .markupText] #[tok 0 2 6 .keyword] == #[tok 0 2 6 .markupText]

/-! # The Merge Agrees with Its Specification -/

private def covering (toks : Array Token) (line char : Nat) : Option Token :=
  toks.find? fun t => t.line == line && t.start ≤ char && char < t.stop

/-- A token with the level that the specification gives its kind. -/
private structure SpecifiedToken where
  tok : Token
  level : Nat
deriving Repr

private def coveringSpecified (toks : Array SpecifiedToken) (line char : Nat) :
    Option SpecifiedToken :=
  toks.find? fun t => t.tok.line == line && t.tok.start ≤ char && char < t.tok.stop

/-- Whether the specification shows Verso's token `v` where it overlaps Lean's token `l`. -/
private def versoShown (l v : SpecifiedToken) : Bool :=
  v.level > l.level ||
    (v.level == l.level &&
      (v.tok.start > l.tok.start || (v.tok.start == l.tok.start && v.tok.stop < l.tok.stop)))

/-- The kind that the specification shows at the character `char` of the line `line`. -/
private def specifiedAt (leanToks versoToks : Array SpecifiedToken) (line char : Nat) :
    Option Nat :=
  match coveringSpecified leanToks line char, coveringSpecified versoToks line char with
  | some l, some v => some (if versoShown l v then v.tok.type else l.tok.type)
  | some l, none => some l.tok.type
  | none, some v => some v.tok.type
  | none, none => none

private def sortedApart (toks : Array Token) : Bool :=
  toks.all (fun t => t.start < t.stop) &&
    (toks.zip (toks.extract 1)).all fun (t1, t2) => t1.before t2

private def lineCount : Nat := 3

private def lineWidth : Nat := 16

/-- Two arrays of tokens, each sorted and free of overlaps. -/
private structure MergeCase where
  leanToks : Array SpecifiedToken
  versoToks : Array SpecifiedToken
deriving Repr

private def kindLevels : List (SemanticTokenType × Nat) :=
  [(.markupCodeBlock, 0), (.markupInlineCode, 0), (.keyword, 1), (.markupText, 1),
    (.variable, 2), (.property, 2)]

private def sortedTokens : Gen (Array SpecifiedToken) := do
  let mut out := #[]
  for line in 0...lineCount do
    let mut char := 0
    for _ in 0...5 do
      let ⟨gap, _⟩ ← choose Nat 0 3 (by decide)
      let ⟨length, _⟩ ← choose Nat 1 5 (by decide)
      let (kind, level) ← elements kindLevels (by decide)
      if char + gap + length ≤ lineWidth then
        out := out.push { tok := tok line (char + gap) (char + gap + length) kind, level }
        char := char + gap + length
  return out

private instance : Arbitrary MergeCase where
  arbitrary := return ⟨← sortedTokens, ← sortedTokens⟩

private instance : Shrinkable MergeCase where
  shrink _ := []

/-- The merge is sorted, free of overlaps, and shows the specified kind at every character. -/
@[test]
private def mergeMatchesSpecification : Test := property <| ∀ c : MergeCase,
  let out := merge (c.leanToks.map (·.tok)) (c.versoToks.map (·.tok))
  sortedApart out &&
    (List.range lineCount).all fun line => (List.range lineWidth).all fun char =>
      (covering out line char).map (·.type) == specifiedAt c.leanToks c.versoToks line char
