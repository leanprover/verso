/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Parser.Types
public meta import Verso.Parser
public import Lean.Elab.Command
public meta import SubVerso.Highlighting.Export
import Verso.Doc
public import Verso.Doc.Elab
public meta import Verso.Doc.Elab.Monad
public meta import Verso.Doc.Elab.Chunks
import Verso.Doc.Concrete.InlineString
public import Verso.Doc.Concrete.Environment
public meta import Verso.Doc.Concrete.BlockOutline
public meta import Verso.Doc.Elab.Incremental
import Verso.Doc.Lsp

namespace Verso.Doc.Concrete

open Lean Verso Parser Doc Elab

/--
Ends the trailing whitespace of the token at the top of the stack before the first character that
isn't a space or a line break.

Callers apply it to the token that opens Verso text. The function moves the position back to the
token's end before it reads spaces and line breaks, so that a Lean comment right after the token is
parsed as Verso text, as it is anywhere else in Verso text.
-/
private meta def versoWhitespaceFn : ParserFn := fun c s =>
  match s.stxStack.back with
  | token@(.atom (.original _ _ trailing endPos) _) =>
    let s := Lean.Doc.Parser.lineTailWsFn c (s.setPos endPos)
    s.popSyntax.pushSyntax (token.updateTrailing { trailing with stopPos := s.pos })
  | _ => s

/--
Parses the `=>` that opens the document of a `#doc` command or term. A Lean comment right after it
is part of the document.
-/
public meta def docArrow : Parser where
  info := (symbol " =>").info
  fn := (symbol " =>").fn >> versoWhitespaceFn

@[combinator_parenthesizer docArrow]
def docArrow.parenthesizer :=
  PrettyPrinter.Parenthesizer.tokenWithAntiquot.parenthesizer
    (PrettyPrinter.Parenthesizer.symbolNoAntiquot.parenthesizer " =>")

@[combinator_formatter docArrow]
def docArrow.formatter :=
  PrettyPrinter.Formatter.tokenWithAntiquot.formatter
    (PrettyPrinter.Formatter.symbolNoAntiquot.formatter " =>")

/--
Traces the block outline of each top-level block of a `#doc` command, as a JSON value. The value
gives the local time at which the block is elaborated, in UTC when the local time zone is unknown,
and whether the block's syntax contains `Syntax.missing`. It also gives each block syntax node's
kind, source range, block size, a digest of its source text, and whether the node's syntax contains
`Syntax.missing`. The block size of a block syntax node is the number of block syntax nodes in its
syntax, including itself. List items and description list items count as blocks.

In the language server, the class also traces each child of a list, a description list, a block
quote, or an item of a list or a description list that is elaborated, and the JSON value of such a
child has its field `nested` set.
-/
initialize registerTraceClass `Elab.Verso.blocks

/-- The text of the delimiter that opened a document. -/
private meta def openerText : Syntax → String
  | .node _ _ #[stx] => openerText stx
  | .atom _ v => v
  | _ => ""

/-- The position just after the next newline at or after `pos`. -/
private meta partial def afterNextLine (c : ParserContext) (pos : String.Pos.Raw) :
    Option String.Pos.Raw :=
  if c.atEnd pos then none
  else if c.get pos == '\n' then some (c.next pos)
  else afterNextLine c (c.next pos)

/-- The position of the first character at or after `pos` that is not a space. -/
private meta partial def afterSpaces (c : ParserContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  if !c.atEnd pos && c.get pos == ' ' then afterSpaces c (c.next pos) else pos

/-- The length of the run of colons that begins at `pos`. -/
private meta partial def colonRun (c : ParserContext) (pos : String.Pos.Raw) : Nat :=
  if !c.atEnd pos && c.get pos == ':' then colonRun c (c.next pos) + 1 else 0

/--
The end of a document's contents, which is `closePos` without the spaces and newlines that separate
them from the closing delimiter. They belong to the last block's token, as the whitespace before a
doc comment's closing delimiter does, so the contents end with their final character.
-/
private meta partial def contentEnd (c : ParserContext) (startPos closePos : String.Pos.Raw) :
    String.Pos.Raw :=
  if closePos.byteIdx ≤ startPos.byteIdx then closePos
  else
    let prev := c.prev closePos
    if c.get prev == ' ' || c.get prev == '\n' then contentEnd c startPos prev else closePos

/--
The start of the line that closes a document opened by `colons` colons, paired with the number of
colons that line begins with.

A line that begins with at least as many colons as the opener closes the document, so an author
keeps a delimiter out of a document's contents by opening it with a longer run.
-/
private meta partial def closingLine (colons : Nat) (c : ParserContext) (pos : String.Pos.Raw) :
    Option (String.Pos.Raw × Nat) :=
  -- The opening delimiter's trailing whitespace may already have reached the line after it, so the
  -- line `pos` is on counts when `pos` starts it.
  let here :=
    if pos.byteIdx == 0 || c.get (c.prev pos) == '\n' then
      let found := colonRun c (afterSpaces c pos)
      if found ≥ colons then some (pos, found) else none
    else none
  match here with
  | some found => some found
  | none =>
    match afterNextLine c pos with
    | none => none
    | some lineStart => closingLine colons c lineStart

/-- Extends the trailing whitespace of the last token in `stx` to `stopPos`. -/
private meta partial def extendLastTrailing (stopPos : String.Pos.Raw) (stx : Syntax) : Syntax :=
  (go stx).run' false
where
  /-- The traversal sets the state to `true` when it extends a token, and stops there. -/
  go : Syntax → StateM Bool Syntax
    | .node info k args => do
      let mut args := args
      let mut i := args.size
      while i > 0 do
        i := i - 1
        args ← args.modifyM i go
        if ← get then break
      return .node info k args
    | .atom (.original lead pos trail stop) val => do
      set true
      return .atom (.original lead pos { trail with stopPos } stop) val
    | .ident (.original lead pos trail stop) raw x pre => do
      set true
      return .ident (.original lead pos { trail with stopPos } stop) raw x pre
    | stx => return stx

/--
Parses a document that a run of colons closes.

The contents reach to the closing delimiter, which is found before they are read, so the document
ends where its input does and a stray character in it is reported where it occurs.
-/
public meta def document : Parser where
  fn :=
    atomicFn <| andthenFn versoWhitespaceFn fun c s =>
      let openerStx := s.stxStack.back
      let opener := openerText openerStx
      if opener.isEmpty || opener.any (· ≠ ':') then
        s.mkError s!"document opened by colons (got {opener.quote})"
      else
        let colons := opener.length
        match closingLine colons c s.pos with
        | none =>
          s.mkErrorAt s!"a line of {colons} colons to close the document"
            (openerStx.getHeadInfo.getPos!)
        | some (closePos, found) =>
          if found != colons then
            s.mkErrorAt s!"{colons} colons to close the document, not {found}" closePos
          else
            let contentsEnd := contentEnd c s.pos closePos
            let endPos :=
              if contentsEnd ≤ c.inputString.rawEndPos then contentsEnd else c.inputString.rawEndPos
            let s :=
              Verso.Parser.document (blockContext := { maxDirective := some colons })
                (c.setEndPos endPos (by unfold endPos; split <;> simp [*])) s
            if s.hasError then
              s
            else
              -- The contents stop at their last character, so the delimiter is where the parser
              -- resumes. The whitespace before the delimiter belongs to the contents' last token. An
              -- empty document's whitespace already belongs to the opener.
              let resume := afterSpaces c closePos
              let contents := extendLastTrailing resume s.stxStack.back
              (s.popSyntax.pushSyntax contents).setPos resume

@[combinator_parenthesizer document] def document.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter document] def document.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- The top-level blocks of a document that `document` parsed. -/
private meta def document.blocks (text : TSyntax ``document) : Array VersoBlock :=
  text.raw.getArgs.map (⟨·⟩)

public meta def termDocument : Parser where
  fn := atomicFn (versoWhitespaceFn >> doc) >> whitespace
where
  doc : ParserFn := fun c s =>
    let opener := s.stxStack.back
    let indent := opener.getHeadInfo.getPos!

    let opener := openerText opener
    if opener.isEmpty || opener.any (· ≠ ':') || opener.length < 3 then
      s.mkError s!"document after at least three colons (got {opener.quote})"
    else
      -- The blocks start at or right of the colons' column, which a saved position enforces.
      let startPos := s.pos
      let blockContext := {maxDirective := some opener.length}
      let s := adaptCacheableContextFn ({ · with savedPos? := indent })
        (ignoreFn Lean.Doc.Parser.lineTailWsFn >> blocksFn blockContext) c s
      if s.hasError then s
      else s.popSyntax.pushSyntax (Lean.Doc.Parser.setStartLeading startPos s.stxStack.back)

@[combinator_parenthesizer termDocument] def termDocument.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter termDocument] def termDocument.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- Advance the parser to EOF on failure so Lean doesn't try to parse further commands -/
public meta def completeDocument : Parser where
  fn := (Lean.Parser.recoverFn Verso.Parser.document fun _ => skipFn) >> untilEoi
where
  untilEoi : ParserFn := fun c s =>
    s.setPos c.endPos

@[combinator_parenthesizer completeDocument] def completeDocument.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter completeDocument] def completeDocument.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- The top-level blocks of a document that `completeDocument` parsed. -/
private meta def completeDocument.blocks (text : TSyntax ``completeDocument) : Array VersoBlock :=
  text.raw.getArgs.map (⟨·⟩)

meta partial def findGenreTm : Syntax → TermElabM Unit
  | `($g:ident) => discard <| realizeGlobalConstNoOverloadWithInfo g -- Don't allow it to become an auto-argument
  | `(($e)) => findGenreTm e
  | _ => pure ()

meta partial def findGenreCmd (genre : Syntax) : Command.CommandElabM Unit :=
  Command.runTermElabM fun _ => findGenreTm genre

/--
Elaborates the genre `genre` and creates the context for elaborating the document that the current
command declares as `x`.
-/
public meta def _root_.Verso.Doc.Elab.DocElabContext.forDeclaration (genre : Term) (x : Ident) :
    Command.CommandElabM DocElabContext := do
  let (docConstName, _) ← mkDeclName (← getCurrNamespace) {} x.getId
  Command.runTermElabM fun _ => DocElabContext.fromGenreTerm genre docConstName

open PartElabM in
/--
All-at-once elaboration of verso document syntax to syntax denoting a verso `VersoDoc`. Implements
elaboration of the `#doc` term and the `verso` term. The `#doc` and `#docs` commands elaborate their
documents one top-level block at a time, with the same steps in `startDoc`, `runVersoBlock` and
`finishDoc`.
-/
private meta def elabDoc (ctx : DocElabContext) (title: StrLit) (topLevelBlocks : Array VersoBlock)
    (endPos: String.Pos.Raw) : TermElabM Term := do
  let rootRangeStx ← getRef
  let env ← getEnv
  let titleParts ← stringToInlines title
  let titleString := inlinesToString env titleParts
  let initDocState : DocElabM.State := { highlightDeduplicationTable := .some {} }
  -- Use the complete document syntax for the range, and the title syntax for the selection.
  -- This means that the outline contains all sub-parts, and clicking the root goes to the title.
  let initPartState : PartElabM.State := .init rootRangeStx title.raw

  let ((), docElabState, partElabState) ←
    PartElabM.run ctx initDocState initPartState <| do
      let mut errors := #[]
      PartElabM.setTitle titleString (← PartElabM.liftDocElabM <| titleParts.mapM (elabInline ⟨·⟩))
      for b in topLevelBlocks do
        let name ← nextBlockDefinitionName
        try
          elabTopLevelBlock name b
        catch e =>
          errors := errors.push e
      closePartsUntil 0 endPos
      for e in errors do
        match e with
        | .error stx msg => logErrorAt stx msg
        | oops@(.internal _ _) => throw oops
      pure ()

  let finished := partElabState.partContext.toPartFrame.close endPos

  pushInfoLeaf <| .ofCustomInfo {stx := (← getRef) , value := Dynamic.mk finished.toTOC}
  finished.toVersoDoc ⟨ctx.genreSyntax⟩ ctx docElabState partElabState

syntax (name := docsCmd)
  "#docs" "(" term ")" ident str ":=" ":::::::" document ":::::::" : command

/--
Elaborates a document that's not the canonical document for some module, returning an {name}`Expr`
that denotes it. Such a document can be used in any term position.
-/
private meta def elabAuxDoc (genre : Term) (title : StrLit) (blocks : Array VersoBlock)
    (endPos : String.Pos.Raw) : TermElabM Expr := do
  let docConstName ← Term.mkAuxName `doc
  let ctx ← DocElabContext.fromGenreTerm genre docConstName
  let doc ← elabDoc ctx title blocks endPos
  let type ← Meta.mkAppM ``VersoDoc #[ctx.genre]
  let value ← Term.elabTermEnsuringType doc type
  Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  if ← Term.logUnassignedUsingErrorInfos (← Meta.getMVarsNoDelayed value) then throwAbortTerm
  let fvars := (collectFVars {} value).fvarIds
  unless fvars.isEmpty do
    let refs := MessageData.joinSep (fvars.map (m!"`{mkFVar ·}`")).toList ", "
    throwError m!"Can't refer to a local variable here (reference to {refs})."
  -- Adding the definition asynchronously makes child name generators. Under the document's own
  -- prefix, they leave the enclosing declaration's generator as it was.
  withDeclNameForAuxNaming docConstName <|
    Meta.mkAuxDefinition docConstName (← instantiateMVars type) value

public syntax docTermBody :=
  atomic(":::" termDocument ":::") <|>
  atomic("::::" termDocument "::::") <|>
  atomic(":::::" termDocument ":::::") <|>
  atomic("::::::" termDocument "::::::") <|>
  atomic(":::::::" termDocument ":::::::") <|>
  atomic("::::::::" termDocument "::::::::") <|>
  atomic(":::::::::" termDocument ":::::::::") <|>
  atomic("::::::::::" termDocument "::::::::::") <|>
  atomic(":::::::::::" termDocument ":::::::::::")

/--
The top-level blocks of a document term's body.

Each delimiter alternative of `docTermBody` is a group of the opening delimiter, the blocks that
`termDocument` parsed, and the closing delimiter.
-/
private meta def docTermBody.blocks (body : TSyntax ``docTermBody) : TermElabM (Array VersoBlock) :=
  match body.raw with
  | .node _ ``docTermBody #[.node _ `group #[.atom _ _, .node _ `null blocks, .atom _ _]] =>
    pure (blocks.map (⟨·⟩))
  | _ => do
    -- The parser has already reported the error in partial syntax.
    if body.raw.hasMissing then throwAbortTerm
    throwErrorAt body "Expected a document between delimiters"

/--
A Verso document as a term of type `VersoDoc genre`.

There are two forms:

* `verso (genre) "Title" :::: ... ::::` specifies the genre `genre` directly.
* `verso "Title" :::: ... ::::` infers the genre from the expected type.

The matching colon delimiters may have from three to eleven colons. Directives within the document
must have at most one fewer colon.
-/
scoped syntax (name := docTerm) "verso " ("(" term ")")? str docTermBody : term

open Elab Term in
/--
Elaborates a `verso` term. `verso` terms without a genre get their genre from the expected type.
-/
@[term_elab docTerm]
public meta def elabDocTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(verso ($genre) $title:str $body:docTermBody) =>
    findGenreTm genre
    let endPos := body.raw.getTailPos? |>.getD (← getFileMap).source.rawEndPos
    elabAuxDoc genre title (← docTermBody.blocks body) endPos
  | `(verso $title:str $body:docTermBody) =>
    withExpectedType expectedType? fun expectedType => do
      let genre ← Meta.mkFreshExprMVar (some (.const ``Genre []))
      unless ← Meta.isDefEq expectedType (← Meta.mkAppM ``VersoDoc #[genre]) do
        throwError m!"A `verso` term without a genre expects the type `VersoDoc g` for some genre \
          `g`, but the expected type is{indentExpr expectedType}\n\
          Give the genre in parentheses after `verso`."
      let genre ← instantiateMVars genre
      if genre.hasMVar then
        tryPostpone
        throwError m!"The genre of the `verso` term can't be determined from the expected \
          type{indentExpr expectedType}\n\
          Give the genre in parentheses after `verso`."
      let endPos := body.raw.getTailPos? |>.getD (← getFileMap).source.rawEndPos
      elabAuxDoc (← exprToSyntax genre) title (← docTermBody.blocks body) endPos
  | _ => throwUnsupportedSyntax

section
open Lean.Doc.Parser

-- `Lean.Doc.Parser.block` is an imported parser, so a formatter and parenthesizer cannot be
-- generated for it here. Verso never pretty-prints document syntax, so stubs suffice.
@[combinator_parenthesizer block]
def versoBlock.parenthesizer := PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter block]
def versoBlock.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

scoped syntax (name := addBlockCmd) block+ : command
scoped syntax (name := addLastBlockCmd) block+ : command
end

/-!
The `#doc` term and the `verso` term elaborate their documents all at once. The `#doc` and `#docs`
commands elaborate theirs one top-level block at a time. A `#doc` command makes each top-level block
of its document a Lean command of its own, together with the blocks after it that begin with a Lean
comment, by replacing the parser for the `command` category:
-/

/-- Replaces the stored parsing behavior for the category `cat` with the behavior defined by `p`. -/
private meta def replaceCategoryParser (cat : Name) (p : ParserFn) : Command.CommandElabM Unit :=
  modifyEnv (categoryParserFnExtension.modifyState · fun st =>
    fun n => if n == cat then p else st n)

/--
Parses top-level blocks for as long as the next one begins with a Lean comment.

Because Verso replaces Lean's command parser with its own block parser, it is subject to the way
that Lean's parser skips whitespace after a command. This would cause blocks that begin with
something that could be a Lean comment to lose some of their content. Continuing to parse blocks
that begin this way means that Lean never gets to skip these supposed comments.
-/
private meta partial def commentLedBlocksFn : ParserFn := fun c s =>
  let skipped := Lean.Parser.whitespace c s
  if c.atEnd s.pos || skipped.hasError || skipped.pos == s.pos then s
  else
    let s := blockCommandRecovery c s
    if s.hasError then s else commentLedBlocksFn c s

/--
Parses a top-level block, along with any following blocks that begin with a Lean comment, as an
`addBlockCmd` or an `addLastBlockCmd`. (This is what Verso uses to replace the command parser.)
-/
private meta def versoBlockCommandFn : ParserFn := fun c s =>
  let iniSz  := s.stackSize
  let s := (blockCommandRecovery >> commentLedBlocksFn) c s
  if s.hasError then s
  else
    let s := s.mkNode nullKind iniSz
    if c.atEnd s.pos then s.mkNode ``addLastBlockCmd iniSz
    else s.mkNode ``addBlockCmd iniSz

elab (name := docTerm') "#doc" "(" genre:term ")" title:str docArrow text:completeDocument eoi : term => do
  findGenreTm genre
  let endPos := (← getFileMap).source.rawEndPos
  let blocks := completeDocument.blocks text
  let blocks := blocks.modify (blocks.size - 1) (⟨dropFinalLinebreak ·.raw⟩)
  elabAuxDoc genre title blocks endPos

/--
The original parser for the `command` category, which is restored while elaborating a Verso block so
that nested Lean code has the correct syntax.
-/
meta initialize originalCatParserExt : EnvExtension CategoryParserFn ← registerEnvExtension (pure <| fun _ => whitespace)

/--
Performs `PartElabM.run` with state gathered from `docStateExt` and `partStateExt`, and then updates
the state in those environment extensions with any modifications. Also replaces the default command
parser in case `act` wants to parse commands (such as within an embedded code block).

`act` runs with the snapshot bundle `snap?` in its context.
-/
private meta def runPartElabInEnv (act : PartElabM a)
    (snap? : Option (Language.SnapshotBundle Language.DynamicSnapshot) := none) :
    Command.CommandElabM a := do
  let env ← getEnv
  let versoCmdFn := categoryParserFnExtension.getState env
  let versoEnv := docEnvironmentExt.getState env

  try
    modifyEnv (fun env => categoryParserFnExtension.setState env <| originalCatParserExt.getState env)
    let (result, docState', partState') ← Command.runTermElabM fun _ => do
      PartElabM.run { versoEnv.ctx with snap? } versoEnv.docState versoEnv.partState act
    modifyEnv (docEnvironmentExt.setState · {versoEnv with docState := docState', partState := partState'})
    return result
  finally
    modifyEnv (categoryParserFnExtension.setState · versoCmdFn)

/-!
For the block-by-block elaboration of `#doc` and `#docs` commands, the behaviors that are done all
at once in `elabDoc` are split across three functions: the prelude in `startDoc`, the loop body in
`runVersoBlock`, and the postlude in `finishDoc`.
-/

/--
Starts a document that is elaborated in the context {name}`ctx`: stores the document's initial state
in {name}`docEnvironmentExt` and elaborates its title.

The document's initial state is stored also when the title doesn't parse. In that case, the parse
error is logged and the document's title is empty.
-/
private meta def startDoc (ctx : DocElabContext) (title: StrLit) : Command.CommandElabM Unit := do
  let rootRangeStx ← getRef
  let initDocState : DocElabM.State := { highlightDeduplicationTable := .some {} }
  -- See `elabDoc`: the current command anchors the root range; the title literal is the selection.
  let initPartState : PartElabM.State := .init rootRangeStx title.raw
  modifyEnv (docEnvironmentExt.setState · ⟨⟨ctx.genreSyntax⟩, ctx, initDocState, initPartState⟩)

  let titleParts ←
    try stringToInlines title
    catch ex =>
      logException ex
      pure #[]
  let titleString := inlinesToString (← getEnv) titleParts
  runPartElabInEnv <| do
    PartElabM.setTitle titleString (← titleParts.mapM (elabInline ⟨·⟩))

/--
Runs {name}`children` in order without snapshots.

A child runs on its syntax without trailing whitespace, which is also the reference for its
messages, and its elaboration errors are suppressed only when the command's are and the child's
syntax contains {name}`Syntax.missing`. An exception in a child is logged and the next child runs,
while an interrupt stops the sequence and is rethrown.
-/
private meta def runChildrenInOrder (children : Array Incremental.CommandChild) :
    Command.CommandElabM Unit :=
  for c in children do
    let key := c.stx.unsetTrailing
    withReader (fun ctx => { ctx with
        ref := key, suppressElabErrors := ctx.suppressElabErrors && key.hasMissing }) do
      withLogging <| c.act key none

/--
Elaborates a top-level block, and reports the block's children through the snapshot bundle
{name}`snap?` when there is one.

The pieces of a block's recovered syntax ({name}`recoveredBlockSyntax?`) are the block's children,
and a piece's elaboration errors are suppressed only when the block's are and the piece contains
{name}`Syntax.missing` or is the last piece, which ends at the parse error. After an edit that turns
a block into a null node with one piece of recovered syntax, or the reverse, the children of the old
block or piece are matched with those of the new piece or block.
-/
private meta def runVersoBlock (block : VersoBlock)
    (snap? : Option (Language.SnapshotBundle Language.DynamicSnapshot) := none) :
    Command.CommandElabM Unit := do
  let recovered? := recoveredBlockSyntax? block
  if ← isTracingEnabledFor `Elab.Verso.blocks then
    -- The time in the message distinguishes a newly elaborated block's message from the unchanged
    -- copy that the language server reports again for a reused command. The message is reported at
    -- the range of the block's text, and at the block's syntax when that text has no range.
    let msg ← BlockOutline.describeElaborated (← getFileMap) block (recovered := recovered?.isSome)
    let ref := match BlockOutline.blockTextRange? block with
      | some r => Syntax.atom (.synthetic r.start r.stop) ""
      | none => block.raw
    withRef ref do trace[Elab.Verso.blocks] msg
  let name ← runPartElabInEnv PartElabM.nextBlockDefinitionName
  let some recovered := recovered?
    | runPartElabInEnv (snap? := snap?) <| elabTopLevelBlock name block
  let saved ← runPartElabInEnv <| startTopLevelBlock block
  let suppress := (← read).suppressElabErrors
  let children := recovered.mapIdx fun i b =>
    -- The last piece ends at the parse error.
    let inParseErrorRecovery := i + 1 == recovered.size
    let child : Incremental.CommandChild := {
      stx := b.raw, desc := "recovered block"
      -- Every piece is elaborated again, since the suppression of its errors depends on the number
      -- of pieces.
      reusable := false
      act stx snap? :=
        withReader ({ · with
          suppressElabErrors := suppress && (stx.hasMissing || inParseErrorRecovery) }) <|
        runPartElabInEnv (snap? := snap?) <|
        withTheReader DocElabContext ({ · with declName := name, inParseErrorRecovery }) <|
        elabTopLevelBlockSyntax ⟨stx⟩
    }
    child
  -- The block index counter is restored also when a piece is interrupted, so that the blocks after
  -- this one get the definition names of a fresh elaboration.
  try
    match snap? with
    | some snap =>
      Incremental.runChildren snap "recovered syntax" children (wrapOld := recovered.size == 1)
    | none => runChildrenInOrder children
  finally
    runPartElabInEnv <| endTopLevelBlock saved

/--
{lit}`chunked_document% e` elaborates {lit}`e` and moves the large arrays in the result into
auxiliary definitions. The result must be an application of {name}`VersoDoc.mk`; otherwise, an
error is thrown. The {lit}`#doc` command uses this term as the body of the definition of the
document.
-/
scoped syntax (name := chunkedDocument) "chunked_document% " term : term

open Term in
/--
Elaborates {lit}`chunked_document% e` and chunks the large arrays in the result.

The chunked arrays are those in the result's argument for {name}`VersoDoc.construct` whose element
type satisfies {name}`Chunks.isDocumentElementType`. A result with unassigned metavariables is
returned without chunks.
-/
@[term_elab chunkedDocument]
public meta def elabChunkedDocument : TermElab := fun stx expectedType? => do
  let `(chunked_document% $e) := stx | throwUnsupportedSyntax
  let value ← instantiateMVars (← withSynthesize <| elabTermEnsuringType e expectedType?)
  if value.hasMVar then return value
  let .app (.app (.app (.const ``VersoDoc.mk us) genre) construct) data := value
    | throwError "Expected an application of `VersoDoc.mk`, but got{indentExpr value}"
  let some name ← getDeclName?
    | throwError "`chunked_document%` is used outside the value of a definition"
  let construct ← Chunks.chunkLargeArrays Chunks.isDocumentElementType Chunks.chunkThreshold name
    construct
  return mkApp3 (.const ``VersoDoc.mk us) genre construct data

open PartElabM in
/--
Finishes the document: closes its parts at {name}`endPos`, checks its links and footnotes, and
defines the document's constant with the command that {name}`defineDoc` gives for the constant's
type and value.
-/
private meta def finishDoc (endPos : String.Pos.Raw)
    (defineDoc : Term → Term → Command.CommandElabM Command) : Command.CommandElabM Unit := do
  runPartElabInEnv <| do closePartsUntil 0 endPos

  let versoEnv := docEnvironmentExt.getState (← getEnv)
  let finished := versoEnv.partState.partContext.toPartFrame.close endPos
  pushInfoLeaf <| .ofCustomInfo {stx := (← getRef), value := Dynamic.mk finished.toTOC}

  let doc ← Command.runTermElabM fun _ => finished.toVersoDoc versoEnv.genreSyntax versoEnv.ctx versoEnv.docState versoEnv.partState

  let ty ← ``(VersoDoc $versoEnv.genreSyntax)
  Command.elabCommand (← defineDoc ty doc)

/--
Finishes the document of a {lit}`#doc` command at the end of the file.

The name of the document's constant comes from the module's name, as {name}`currentDocName` gives
it.
-/
private meta def finishModuleDoc : Command.CommandElabM Unit := do
  finishDoc (← getFileMap).source.rawEndPos fun type value => do
    -- The `_root_` prefix ensures that the installed identifier will ignore any ambient namespaces
    let n := mkIdent (`_root_ ++ (← currentDocName))
    `(public def $n : $type := chunked_document% $value)

end Verso.Doc.Concrete

namespace Verso.Parser

open Lean Parser

/--
Succeeds with a node without children at the end of the input, and fails elsewhere. It doesn't
consume input.

The `#doc` command's syntax ends with this node exactly when the document has no blocks.
-/
public meta def emptyDocument : Parser :=
  withAntiquot (mkAntiquot "emptyDocument" `Verso.Parser.emptyDocument) {
    fn := fun c s =>
      if c.atEnd s.pos then s.mkNode `Verso.Parser.emptyDocument s.stackSize
      else s.mkError "end of input"
  }

@[combinator_parenthesizer emptyDocument]
def emptyDocument.parenthesizer := PrettyPrinter.Parenthesizer.visitArgs (pure ())

@[combinator_formatter emptyDocument]
def emptyDocument.formatter := PrettyPrinter.Formatter.visitArgs (pure ())

/--
Parses the top-level blocks right after the `=>` of a `#doc` command that begin with a Lean comment.
-/
public meta def commentLedBlocks : Parser :=
  withAntiquot (mkAntiquot "commentLedBlocks" `Verso.Parser.commentLedBlocks) {
    fn := fun c s =>
      let iniSz := s.stackSize
      let s := Verso.Doc.Concrete.commentLedBlocksFn c s
      if s.hasError then s else s.mkNode `Verso.Parser.commentLedBlocks iniSz
  }

@[combinator_parenthesizer commentLedBlocks]
def commentLedBlocks.parenthesizer := PrettyPrinter.Parenthesizer.visitArgs (pure ())

@[combinator_formatter commentLedBlocks]
def commentLedBlocks.formatter := PrettyPrinter.Formatter.visitArgs (pure ())

end Verso.Parser

namespace Verso.Doc.Concrete

open Lean Verso Parser Doc Elab

syntax (name := replaceDoc) "#doc " "(" term ") " str docArrow commentLedBlocks (emptyDocument)? : command

/--
A top-level block as a child of its command, elaborated or reused by
{name}`Incremental.runChildren`.

A reused block isn't elaborated again: the command state saved after it is restored. Reuse is
therefore correct only if what part commands ({lit}`@[part_command]`) and block expanders
({lit}`@[block_expander]`) produce for the block depends only on its syntax and the command state
before it.
-/
private meta def topLevelBlockChild (b : VersoBlock) : Incremental.CommandChild where
  stx := b.raw
  desc := "block"
  act stx snap? := runVersoBlock ⟨stx⟩ snap?
  -- A null node given by error recovery receives a bundle, through which the pieces of its
  -- recovered syntax are reported as children.
  nonIncremental := do
    if (recoveredBlockSyntax? b).isSome then return false
    return !(← hasIncrementalExpander b) && !(← hasIncrementalPartCommand b)

/--
The syntax of a {lit}`#doc` command up to and including its arrow.

The command's first child, which starts the document, has this syntax.
-/
private meta def docHeader (stx : Syntax) : Syntax :=
  mkNullNode (stx.getArgs.extract 0 6)

/-
Elaborates a `#doc` command, which starts the document, elaborates the top-level blocks right after
its arrow that begin with a Lean comment, and finishes the document when it has no other blocks.
Like `elabVersoBlock`, the elaborator doesn't have a docstring.

With a snapshot bundle, the child that starts the document, each block and the child that finishes
the document are reported through snapshots of their own. A block can be reused only when the
command's syntax up to its arrow and every block before it are unchanged.
-/
@[command_elab replaceDoc, incremental]
public meta def elabDocCommand : Command.CommandElab
  | stx@`(command|#doc ( $genreSyntax:term ) $title:str => $leading:commentLedBlocks $[$empty]?) => do
    let ctx ← try
        Command.runTermElabM fun _ => do
          DocElabContext.fromGenreTerm genreSyntax (← currentDocName)
      catch ex =>
        -- The document can't be started, so the snapshots of the old command's children are
        -- cancelled.
        if let some old := (← read).snap?.bind (·.old?) then old.val.cancelRec
        throw ex

    -- Sets up basic incremental evaluation of documents by replacing Lean's command-by-command
    -- parser with a top-level-block parser.
    modifyEnv fun env => originalCatParserExt.setState env (categoryParserFnExtension.getState env)
    replaceCategoryParser `command versoBlockCommandFn

    -- The document's root part has the whole command as its range, as in a fresh elaboration. As in
    -- a `#docs` command, the info tree of the child that starts the document is reported only as
    -- part of the command's info tree.
    let start : Incremental.CommandChild := {
      stx := docHeader stx, desc := "start", act _ _ := withRef stx <| startDoc ctx title,
      nonIncremental := pure true, reportsInfo := false }
    let children := #[start] ++ leading.raw.getArgs.map (topLevelBlockChild ⟨·⟩)
    -- The replacement command parser isn't called when there are no blocks after this command's
    -- blocks, so this command finishes the document. Its syntax ends with `emptyDocument` exactly in
    -- this case.
    let children := if empty.isNone then children else children.push {
      stx, reusable := false, desc := "finish", act _ _ := finishModuleDoc
      nonIncremental := pure true
      -- This is the command's last child, so the command's info tree is reported as soon as this
      -- child's would be. This child's info tree is reported only as part of the command's.
      reportsInfo := false
      -- While the document is finished, the editor marks only the end of the command as in
      -- progress, since a mark on the whole command would cover the marks of the blocks' children.
      progressRange? := stx.getTailPos?.map fun pos => ⟨pos, pos⟩ }
    if let some snap := (← read).snap? then
      Incremental.runChildren snap "document" children
    else
      runChildrenInOrder children
  | _ => throwUnsupportedSyntax

/-
Elaborates the top-level blocks of a command that doesn't end the document: a block and the blocks
after it that begin with a Lean comment. The elaborator doesn't have a docstring, because the
language server shows an elaborator's docstring in a hover over the text of the document.

With a snapshot bundle, each block is reported through a snapshot of its own. The last block's info
tree is reported only as part of the command's info tree, since the command finishes with the block.
The blocks can be reused from an old `addLastBlockCmd` command too.
-/
@[command_elab addBlockCmd, incremental]
public meta def elabVersoBlock : Command.CommandElab
  | `(addBlockCmd| $bs:block*) => do
    let children := bs.map topLevelBlockChild
    if let some snap := (← read).snap? then
      let children := children.modify (children.size - 1) ({ · with reportsInfo := false })
      Incremental.runChildren snap "top-level block" children
    else
      runChildrenInOrder children
  | _ => throwUnsupportedSyntax

/-
Elaborates the top-level blocks of the document's last command and then finishes the document. Like
`elabVersoBlock`, the elaborator doesn't have a docstring.

With a snapshot bundle, each block and the child that finishes the document are reported through
snapshots of their own, and the blocks are reused as in `elabVersoBlock`. The messages given when the
document is finished, such as the errors for undefined link references, belong to the snapshot of
the child that finishes the document, since a change in any block can change them.
-/
@[command_elab addLastBlockCmd, incremental]
public meta def elabVersoLastBlock : Command.CommandElab
  | `(addLastBlockCmd| $bs:block*) => do
    let some last := bs.back? | throwUnsupportedSyntax
    let blocks := bs.map topLevelBlockChild
    if let some snap := (← read).snap? then
      let finish : Incremental.CommandChild := {
        stx := last.raw, reusable := false, desc := "finish", act _ _ := finishModuleDoc
        nonIncremental := pure true
        -- This is the command's last child, so the command's info tree is reported as soon as this
        -- child's would be. This child's info tree is reported only as part of the command's.
        reportsInfo := false
        -- While the document is finished, the editor marks only the end of the last block as in
        -- progress. The syntax of the child that finishes the document is the whole block, and a
        -- mark on all of it would cover the marks of the block's children.
        progressRange? := last.raw.getTailPos?.map fun pos => ⟨pos, pos⟩
      }
      Incremental.runChildren snap "last top-level block" (blocks.push finish)
    else
      -- Verso finishes the document even when a block fails. An interrupt is rethrown, and then
      -- Verso does not finish the document.
      runChildrenInOrder blocks
      finishModuleDoc
  | _ => throwUnsupportedSyntax

/--
The syntax of a {lit}`#docs` command up to and including its opening delimiter.

The command's first child, which starts the document, has this syntax.
-/
private meta def docsHeader (stx : Syntax) : Syntax :=
  mkNullNode (stx.getArgs.extract 0 8)

/-
Elaborates a `#docs` command, which defines a constant whose value is the document between the
delimiters. Like `elabVersoBlock`, the elaborator doesn't have a docstring, because the language
server shows an elaborator's docstring in a hover over the text of the document.

The document is started, each top-level block is elaborated, and then the document is finished, as
in a `#doc` command. With a snapshot bundle, which the language server provides and the command line
doesn't, the child that starts the document, each block and the child that finishes it are reported
through snapshots of their own. A block can be reused only when the command's syntax up to its
opening delimiter and every block before it are unchanged.
-/
@[command_elab docsCmd, incremental]
public meta def elabDocs : Command.CommandElab
  | stx@(.node _ ``docsCmd #[_, _, genre, _, n, title, _, _, text, close]) => do
    let genre : Term := ⟨genre⟩
    let n : Ident := ⟨n⟩
    let title : StrLit := ⟨title⟩
    let text : TSyntax ``document := ⟨text⟩
    let endPos := close.getTailPos?.getD close.getPos!
    let ctx ← try
        findGenreCmd genre
        DocElabContext.forDeclaration genre n
      catch ex =>
        -- The document can't be started, so the snapshots of the old command's children are
        -- cancelled.
        if let some old := (← read).snap?.bind (·.old?) then old.val.cancelRec
        throw ex
    let blocks := document.blocks text
    let defineDoc type value := `(def $n : $type := $value)
    -- While a block is elaborated, `runPartElabInEnv` installs the parser saved here, so that Lean
    -- code in the block is parsed as Lean. The current parser is Lean's, also when this command is
    -- in Lean code in a block of a `#doc` document, since that block is elaborated with Lean's
    -- parser installed.
    modifyEnv fun env => originalCatParserExt.setState env (categoryParserFnExtension.getState env)
    let finish : Incremental.CommandChild := {
      stx := close, reusable := false, desc := "finish", act _ _ := finishDoc endPos defineDoc
      -- This is the command's last child, so the command's info tree is reported as soon as this
      -- child's would be. This child's info tree is reported only as part of the command's.
      nonIncremental := pure true, reportsInfo := false }
    -- A reused block restores the document's elaboration state as it was after the block. That
    -- state depends on the genre, the name and the title, which are in the syntax of the command's
    -- first child, the child that starts the document. A block is reused only when every child
    -- before it was reused, so only when the genre, the name and the title are unchanged.
    -- The genre is elaborated before the children run, and the name's info node comes from the
    -- child that finishes the document. The first child's info tree therefore lacks their term
    -- info, and it is reported only as part of the command's info tree, which has that term info.
    let start : Incremental.CommandChild :=
      { stx := docsHeader stx, desc := "start", act _ _ := startDoc ctx title,
        nonIncremental := pure true, reportsInfo := false }
    let children := #[start] ++ blocks.map topLevelBlockChild |>.push finish
    if let some snap := (← read).snap? then
      Incremental.runChildren snap "document" children
    else
      runChildrenInOrder children
  | _ => throwUnsupportedSyntax
