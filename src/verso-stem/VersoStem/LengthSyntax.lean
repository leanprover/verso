/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Term
public import Verso.Doc.ArgParse
public import VersoStem.Length
public meta import VersoStem.Length
public meta import Verso.Parser
public meta import Verso.Doc.ArgParse
public meta import Verso.SyntaxUtils
public meta import Verso.Doc.SemanticTokens.EmbeddedSyntax

set_option doc.verso true

namespace Verso.Stem.LengthSyntax

open Lean Parser Elab Term

/--
The width of the text block.

In a two-column layout, the text block spans both columns.
-/
meta def textwidth : Parser := leading_parser nonReservedSymbol "textwidth"

/--
The width of the current line.

In a two-column layout, line widths match column widths rather than page widths. Indented material,
such as lists, has narrower lines than the text around it.
-/
meta def linewidth : Parser := leading_parser nonReservedSymbol "linewidth"

/-- The current font's em unit. -/
meta def em : Parser := leading_parser nonReservedSymbol "em"

/-- The height of a lowercase ‘x’ in the current font. -/
meta def ex : Parser := leading_parser nonReservedSymbol "ex"

/-- One centimeter. -/
meta def cm : Parser := leading_parser nonReservedSymbol "cm"

/-- One millimeter. -/
meta def mm : Parser := leading_parser nonReservedSymbol "mm"

/-- One American typographical point (1/72.27 of an inch). -/
meta def pt : Parser := leading_parser nonReservedSymbol "pt"

/--
Parses a decimal number without an exponent, such as {lit}`2` or {lit}`0.9`.

Lean's own number syntax reads {lit}`1em` as a number with a malformed exponent, so lengths use
this one instead.
-/
meta def numberFn : ParserFn := fun c s =>
  let startPos := s.pos
  if !(c.get startPos).isDigit then
    s.mkError "number"
  else
    let s := takeWhileFn (·.isDigit) c s
    let s :=
      if c.get s.pos == '.' && (c.get (c.next s.pos)).isDigit then
        takeWhileFn (·.isDigit) c (s.next c s.pos)
      else
        s
    mkNodeToken `Verso.Stem.LengthSyntax.number startPos true c s

/-- Parses a unit of length. An error that occurs before the unit lists the units. -/
meta def unitFn : ParserFn := fun c s =>
  let startPos := s.pos
  let size := s.stackSize
  let s' := (textwidth <|> linewidth <|> em <|> ex <|> cm <|> mm <|> pt).fn c s
  if s'.hasError && s'.pos == startPos then
    (s'.restore size startPos).mkError "a unit (textwidth, linewidth, em, ex, cm, mm or pt)"
  else
    s'

mutual
/-- Parses a term of a length: a number with a unit, a number times a factor, or a factor. -/
meta partial def termFn : ParserFn :=
  orelseFn (atomicFn <|
      nodeFn `Verso.Stem.LengthSyntax.scaled (numberFn >> symbolFn "*" >> factorFn)) <|
    orelseFn (nodeFn `Verso.Stem.LengthSyntax.withUnit (numberFn >> unitFn)) <| factorFn

/-- Parses a negated term or a parenthesized length. -/
meta partial def factorFn : ParserFn :=
  orelseFn (nodeFn `Verso.Stem.LengthSyntax.neg (symbolFn "-" >> termFn)) <|
    nodeFn `Verso.Stem.LengthSyntax.paren (symbolFn "(" >> lengthFn >> symbolFn ")")

/-- Parses a length: terms that are added or subtracted. -/
meta partial def lengthFn : ParserFn :=
  nodeFn `Verso.Stem.LengthSyntax.length <|
    termFn >> manyFn (nodeFn `Verso.Stem.LengthSyntax.op
      (orelseFn (symbolFn "+") (symbolFn "-") >> termFn))
end

/--
A length, such as {lit}`0.9textwidth - 1cm`.

The units are {lit}`textwidth`, {lit}`linewidth`, {lit}`em`, {lit}`ex`, {lit}`cm`, {lit}`mm` and
{lit}`pt`. Each unit follows a number, either directly or after a space. Lengths can be added and
subtracted, negated, multiplied by a number with {lit}`*`, and grouped with parentheses.
-/
public meta def length : Parser where
  fn := lengthFn

@[combinator_parenthesizer length]
public meta def length.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter length]
public meta def length.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- The exact value of a number that {name}`numberFn` parsed. -/
meta def numberValue (text : String) : Rat :=
  match text.splitOn "." with
  | [whole, frac] => mkRat (whole ++ frac).toNat! (10 ^ frac.length)
  | _ => text.toNat!

/-- The length that a unit stands for. -/
meta def unitValue (stx : Syntax) : Except (Syntax × String) Length :=
  match stx.getKind with
  | ``textwidth => pure { textWidth := 1 }
  | ``linewidth => pure { lineWidth := 1 }
  | ``em => pure { em := 1 }
  | ``ex => pure { ex := 1 }
  | ``cm => pure { cm := 1 }
  | ``mm => pure { cm := 1 / 10 }
  | ``pt => pure { cm := 254 / 7227 }
  | other => throw (stx, s!"Unknown unit `{other}`")

/--
The length that syntax from {name}`length` stands for, or the syntax that isn't a length with an
error message.
-/
public meta partial def value (stx : Syntax) : Except (Syntax × String) Length := do
  match stx with
  | .node _ `Verso.Stem.LengthSyntax.length #[first, rest] =>
    rest.getArgs.foldlM (init := ← value first) fun acc op => do
      let y ← value op[1]
      return if op[0].getAtomVal == "+" then acc + y else acc - y
  | .node _ `Verso.Stem.LengthSyntax.withUnit #[n, u] =>
    return numberValue n[0].getAtomVal * (← unitValue u)
  | .node _ `Verso.Stem.LengthSyntax.scaled #[n, _, x] =>
    return numberValue n[0].getAtomVal * (← value x)
  | .node _ `Verso.Stem.LengthSyntax.neg #[_, x] => return -(← value x)
  | .node _ `Verso.Stem.LengthSyntax.paren #[_, x, _] => value x
  | other => throw (other, s!"Expected a length, got {other}")

/-- The length that syntax from {name}`length` stands for. -/
public meta def elabLength [Monad m] [MonadError m] (stx : Syntax) : m Length :=
  match value stx with
  | .ok x => pure x
  | .error (blame, msg) => throwErrorAt blame msg

/-- Rational numbers in syntax, as an application of {name}`mkRat`. -/
public meta instance : Quote Rat where
  quote k :=
    let num :=
      if k.num ≥ 0 then
        Syntax.mkCApp ``Int.ofNat #[quote k.num.toNat]
      else
        Syntax.mkCApp ``Int.negSucc #[quote (k.num.natAbs - 1)]
    Syntax.mkCApp ``mkRat #[num, quote k.den]

/-- Lengths in syntax, as an application of {name}`Length.mk`. -/
public meta instance : Quote Length where
  quote x :=
    Syntax.mkCApp ``Length.mk
      #[quote x.textWidth, quote x.lineWidth, quote x.em, quote x.ex, quote x.cm]

end Verso.Stem.LengthSyntax

namespace Verso.Stem

open Lean Elab Term

/-- A length, such as {lit}`length%(0.9textwidth - 1cm)`. -/
syntax (name := lengthTerm) "length%(" LengthSyntax.length ")" : term

/-- Elaborates {lit}`length%(...)` to the length that it describes. -/
@[term_elab lengthTerm]
public meta def elabLengthTerm : TermElab := fun stx _ => do
  return toExpr (← LengthSyntax.elabLength stx[1])

end Verso.Stem

namespace Verso.ArgParse

open Lean Lean.Elab Lean.Parser Verso.SyntaxUtils Verso.Stem

variable
  [Monad m] [MonadError m] [MonadInfoTree m] [MonadEnv m] [MonadLog m] [MonadOptions m]
  [AddMessageContext m] [MonadFileMap m]

/--
Parses the contents of a string literal as a length, with source positions in the enclosing file.

Parse errors are logged, while the function returns {name}`none`.
-/
public meta def parseLengthStrLit (s : StrLit) : m (Option Syntax) := do
  let text ← getFileMap
  let (input, mapPos, remap) :=
    match s.raw.getPos?, s.raw.getTailPos? with
    | some startPos, some stopPos =>
      let (input, posMap) := decodeStrLitWithMap text.source startPos stopPos
      if input == s.getString then
        let mapPos := mapDecodedPos posMap
        (input, some mapPos, remapSyntaxPos text.source mapPos)
      else
        (s.getString, none, id)
    | _, _ => (s.getString, none, id)
  let env ← getEnv
  let ictx := mkInputContext input "<string literal>"
  let st :=
    (andthenFn whitespace LengthSyntax.lengthFn).run ictx { env, options := ← getOptions }
      (getTokenTable env) (mkParserState input)
  let blame (pos : String.Pos.Raw) : Syntax :=
    match mapPos with
    | some f => .atom (.synthetic (f pos) (f pos)) ""
    | none => s
  if let some err := st.errorMsg then
    logErrorAt (blame st.pos) (toString err)
    return none
  if ! ictx.atEnd st.pos then
    logErrorAt (blame st.pos) "Expected '+', '-' or the end of the length"
    return none
  return some (remap st.stxStack.back)

/--
A length in a string literal, such as {lit}`"0.9textwidth - 1cm"`, with the same syntax as
{lit}`length%(...)`.
-/
public meta def ValDesc.length : ValDesc m Length where
  description := "a length, such as \"0.9textwidth - 1cm\""
  signature := .String
  get
    | .str s => do
      match ← parseLengthStrLit s with
      | some stx =>
        Verso.Doc.EmbeddedLeanSyntax.save stx
        LengthSyntax.elabLength stx
      | none => return 0
    | other => throwError "Expected a length as a string, got {repr other}"

public meta instance : FromArgVal Length m where
  fromArgVal := .length
