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
              Verso.Parser.document (blockContext := { maxDirective := some (colons - 1) })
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
      let blockContext := {maxDirective := some (opener.length - 1)}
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
elaboration of the `#docs` command, the `#doc` term and the `verso` term. The `#doc` command is
incremental, and thus splits the logic in this function across multiple functions.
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

elab "#docs" "(" genre:term ")" n:ident title:str ":=" ":::::::" text:document close:":::::::" :
    command => do
  findGenreCmd genre
  let endPos := close.getTailPos?.getD close.getPos!
  let ctx ← DocElabContext.forDeclaration genre n
  let doc ← Command.runTermElabM fun _ => elabDoc ctx title (document.blocks text) endPos
  Command.elabCommand (← `(def $n : VersoDoc $genre := $doc))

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
Unlike `#doc` expressions and `#docs` commands, which are elaborated all at once, `#doc` commands
are elaborated top-level-block by top-level-block in the manner of Lean's commands. This is done by
replacing the parser for the `command` category:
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
-/
private meta def runPartElabInEnv (act : PartElabM a) : Command.CommandElabM a := do
  let env ← getEnv
  let versoCmdFn := categoryParserFnExtension.getState env
  let versoEnv := docEnvironmentExt.getState env

  try
    modifyEnv (fun env => categoryParserFnExtension.setState env <| originalCatParserExt.getState env)
    let (result, docState', partState') ← Command.runTermElabM fun _ => do
      PartElabM.run versoEnv.ctx versoEnv.docState versoEnv.partState act
    modifyEnv (docEnvironmentExt.setState · {versoEnv with docState := docState', partState := partState'})
    return result
  finally
    modifyEnv (categoryParserFnExtension.setState · versoCmdFn)

/-!
When we do incremental parsing of `#doc` commands, we split the behaviors that are done all at once
in `elabDoc` across three functions: the prelude in `startDoc`, the loop body in `runVersoBlock`,
and the postlude in `finishDoc`.
-/

private meta def startDoc (genreSyntax : Term) (title: StrLit) : Command.CommandElabM Unit := do
  let rootRangeStx ← getRef
  let env ← getEnv
  let titleParts ← stringToInlines title
  let titleString := inlinesToString env titleParts
  let docName ← currentDocName
  let ctx ← Command.runTermElabM fun _ => DocElabContext.fromGenreTerm genreSyntax docName
  let initDocState : DocElabM.State := { highlightDeduplicationTable := .some {} }
  -- See `elabDoc`: the current command anchors the root range; the title literal is the selection.
  let initPartState : PartElabM.State := .init rootRangeStx title.raw

  modifyEnv (docEnvironmentExt.setState · ⟨genreSyntax, ctx, initDocState, initPartState⟩)
  runPartElabInEnv <| do
    PartElabM.setTitle titleString (← titleParts.mapM (elabInline ⟨·⟩))

private meta def runVersoBlock (block : VersoBlock) : Command.CommandElabM Unit := do
  if ← isTracingEnabledFor `Elab.Verso.blocks then
    -- The time in the message distinguishes a newly elaborated block's message from the unchanged
    -- copy that the language server reports again for a reused command. The message is reported at
    -- the range of the block's text, and at the block's syntax when that text has no range.
    let msg ← BlockOutline.describeElaborated (← getFileMap) block
    let ref := match BlockOutline.blockTextRange? block with
      | some r => Syntax.atom (.synthetic r.start r.stop) ""
      | none => block.raw
    withRef ref do trace[Elab.Verso.blocks] msg
  let name ← runPartElabInEnv PartElabM.nextBlockDefinitionName
  runPartElabInEnv <| elabTopLevelBlock name block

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
Finishes the document: closes its parts, checks its links and footnotes, and defines the document
constant.
-/
private meta def finishDoc : Command.CommandElabM Unit:= do
  let endPos := (← getFileMap).source.rawEndPos
  runPartElabInEnv <| do closePartsUntil 0 endPos

  let versoEnv := docEnvironmentExt.getState (← getEnv)
  let finished := versoEnv.partState.partContext.toPartFrame.close endPos
  pushInfoLeaf <| .ofCustomInfo {stx := (← getRef), value := Dynamic.mk finished.toTOC}

  -- The `_root_` prefix ensures that the installed identifier will ignore any ambient namespaces
  let n := mkIdent (`_root_ ++ (← currentDocName))
  let doc ← Command.runTermElabM fun _ => finished.toVersoDoc versoEnv.genreSyntax versoEnv.ctx versoEnv.docState versoEnv.partState

  let ty ← ``(VersoDoc $versoEnv.genreSyntax)
  Command.elabCommand (← `(public def $n : $ty := chunked_document% $doc))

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
Elaborates `blocks` as the document's next top-level blocks.

An error in one block is logged and the remaining blocks still run. An interrupt is rethrown.
-/
private meta def runVersoBlocks (blocks : Array VersoBlock) : Command.CommandElabM Unit :=
  for b in blocks do
    withLogging <| runVersoBlock b

elab_rules : command
  | `(command|#doc ( $genreSyntax:term ) $title:str => $leading:commentLedBlocks $[$empty]?) => open Lean Parser Elab Command in do
  startDoc genreSyntax title

  -- Sets up basic incremental evaluation of documents by replacing Lean's command-by-command parser
  -- with a top-level-block parser.
  modifyEnv fun env => originalCatParserExt.setState env (categoryParserFnExtension.getState env)
  replaceCategoryParser `command versoBlockCommandFn

  runVersoBlocks <| leading.raw.getArgs.map (⟨·⟩)

  -- The replacement command parser isn't called when there are no blocks after this command's
  -- blocks, so this command finishes the document. Its syntax ends with `emptyDocument` exactly in
  -- this case.
  if empty.isSome then
    finishDoc

@[command_elab addBlockCmd]
public meta def elabVersoBlock : Command.CommandElab
  | `(addBlockCmd| $bs:block*) => runVersoBlocks bs
  | _ => throwUnsupportedSyntax

@[command_elab addLastBlockCmd]
public meta def elabVersoLastBlock : Command.CommandElab
  | `(addLastBlockCmd| $bs:block*) => do
    -- Verso finishes the document even when a block fails. An interrupt is rethrown, and then Verso
    -- does not finish the document.
    runVersoBlocks bs
    finishDoc
  | _ => throwUnsupportedSyntax
