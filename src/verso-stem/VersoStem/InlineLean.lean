/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Command
public import Lean.Elab.InfoTree
public import Lean.Linter.UnusedVariables

public import SubVerso.Highlighting
public import SubVerso.Examples
public meta import SubVerso.Examples.Messages
public meta import SubVerso.Examples.Messages.NormalizeMetavars

public import Verso

public import VersoStem.Extension
public import VersoStem.HighlightedCode
public import VersoStem.ExampleDefs
public import VersoStem.InlineLean.Block
public import VersoStem.InlineLean.IO
public import VersoStem.InlineLean.LongLines
public meta import VersoStem.InlineLean.LongLines
public import VersoStem.InlineLean.Option
public import VersoStem.InlineLean.Outputs
public import VersoStem.InlineLean.Scopes
public meta import VersoStem.InlineLean.Scopes
public import VersoStem.InlineLean.Signature
public import VersoStem.InlineLean.SyntaxError

public section

open Verso ArgParse Doc Elab Html Code Highlighted.WebAssets ExpectString
open Lean Elab
open SubVerso.Highlighting

open Verso.SyntaxUtils (runParserCategory' SyntaxError parseStrLitAsCategory strLitInputContext)

open Lean.Doc (CodeView RoleView)
open Lean.Elab.Tactic.GuardMsgs

open Verso.Genre (AnyStem)

namespace Verso.Stem.InlineLean

inline_extension Inline.lean (hls : Highlighted) via withHighlighting where
  data :=
    let defined := definedNames hls
    Json.arr #[ToJson.toJson hls, ToJson.toJson defined]

  traverse id data _ := do
    let .arr #[_, defined] := data
      | reportError "Expected two-element JSON for Lean code" *> pure none
    match FromJson.fromJson? defined with
    | .error err =>
      reportError <| "Couldn't deserialize Lean code while traversing inline example: " ++ err
      pure none
    | .ok (defs : Array (Name × String)) =>
      saveExampleDefs id defs
      pure none
  toTeX :=
    some <| fun _ _ data _ => do
      let .arr #[hlJson, _] := data
        | reportError "Expected two-element JSON for Lean code" *> pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering inline HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        hl.toTeX (g := AnyStem) (m := BuildLogT IO)
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let .arr #[hlJson, _] := data
        | reportError "Expected two-element JSON for Lean code" *> pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering inline HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        hl.inlineHtml (g := AnyStem) "examples"


section Config

variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

structure LeanBlockConfig where
  «show» : Bool
  keep : Bool
  name : Option Name
  error : Bool
  fresh : Bool

meta def LeanBlockConfig.parse : ArgParse m LeanBlockConfig :=
  LeanBlockConfig.mk <$> .flag `show true <*> .flag `keep true <*> .named `name .name true <*> .flag `error false <*> .flag `fresh false

meta instance : FromArgs LeanBlockConfig m := ⟨LeanBlockConfig.parse⟩

structure LeanInlineConfig extends LeanBlockConfig where
  /-- The expected type of the term -/
  type : Option StrLit
  /-- Universe variables allowed in the term -/
  universes : Option StrLit

meta def LeanInlineConfig.parse : ArgParse m LeanInlineConfig :=
  LeanInlineConfig.mk <$> LeanBlockConfig.parse <*> .named `type strLit true <*> .named `universes strLit true
where
  strLit : ValDesc m StrLit := {
    description := "string literal containing an expected type",
    signature := .String
    get
      | .str s => pure s
      | other => throwError "Expected string, got {repr other}"
  }

meta instance : FromArgs LeanInlineConfig m := ⟨LeanInlineConfig.parse⟩

end Config


open Verso.Stem.InlineLean.Scopes
  (getScopes setScopes getBinderIds setBinderIds runWithOpenDecls runWithVariables
    runWithVariablesAndBinders)

private meta def abbrevFirstLine (width : Nat) (str : String) : String :=
  let str := str.trimAsciiStart
  let short := str.take width |>.replace "\n" "⏎"
  if short.toSlice == str then short else short ++ "…"

meta def LeanBlockConfig.outlineMeta : LeanBlockConfig → String
  | {«show», error, ..} =>
    match «show», error with
    | true, true => " (error)"
    | false, true => " (hidden, error)"
    | false, false => " (hidden)"
    | _, _ => " "

meta def firstToken? (stx : Syntax) : Option Syntax :=
  stx.find? fun
    | .ident info .. => usable info
    | .atom info .. => usable info
    | _ => false
where
  usable
    | .original .. => true
    | _ => false

/--
Reports the messages that result from elaborating Lean code in a document.

Messages that don't require immediate attention are logged silently, which keeps them out of build
logs.

If `errorExpected` is `false`, then errors are logged as they are and all other messages are logged
silently.

If `errorExpected` is `true`, then errors are downgraded to warnings and all messages are logged
silently. Furthermore, an error is thrown at `blame` when the message log doesn't contain an error.
-/
meta def reportMessages {m} [Monad m] [MonadLog m] [MonadError m]
    (errorExpected : Bool) (blame : Syntax) (messages : MessageLog) :
    m Unit := do
  if errorExpected then
    if messages.hasErrors then
      for msg in messages.errorsToWarnings.toArray do
        logMessage {msg with isSilent := true}
    else
      throwErrorAt blame "Error expected in code block, but none occurred"
  else
    for msg in messages.toArray do
      logMessage {msg with isSilent := msg.isSilent || msg.severity != .error}

/--
Highlights the messages of Lean code shown in `leanOutput` blocks.

`binderIds` and `trees` are those that the code is highlighted with, and the environment is the
code's. The highlighted messages show the variable IDs of the highlighted code.
-/
meta def highlightOutputs (messages : MessageLog) (binderIds : BinderIds)
    (trees : Array (Option InfoTree)) : DocElabM (List Highlighted.Message) := do
  let shown := messages.toArray.filter (!·.isSilent)
  (← aliasMessages binderIds trees shown).toList.mapM fun am => do
    let head := if am.message.caption != "" then am.message.caption ++ ":\n" else ""
    let msg ← highlightMessage am.message (aliases? := some am.aliases)
    pure { msg with contents := .append #[.text head, msg.contents] }

/--
Saves the highlighted messages of Lean code in a document under the code's name and reports the
messages.

The highlighted messages `outputs` are saved under `name?`, where `leanOutput` blocks find them. All
messages are then reported as `reportMessages` describes.
-/
meta def saveAndReportMessages
    (name? : Option Name) (errorExpected : Bool) (blame : Syntax) (messages : MessageLog)
    (outputs : List Highlighted.Message) :
    DocElabM Unit := do
  if let some name := name? then
    saveOutputs name outputs
  reportMessages errorExpected blame messages

def reconstructHighlight (docReconst : DocReconstruction g) (key : Export.Key) :=
  match docReconst.highlightDeduplication.toHighlighted key with
  | .error msg => panic! s!"Unable to export key {key}: {msg}"
  | .ok v => v

/--
Produces the syntax of an expression that denotes the `hls` value. Specifically,
within the DocElabM monad, `← quoteHighlightViaSerialization hls` will result in a `Term` that
represents the same highlight as `quote hls`, but will hopefully produce smaller code because of
quoting a compressed version of the highlighted code.
-/
private meta def quoteHighlightViaSerialization (hls : Highlighted) : DocElabM Term := do
  match (( ← readThe DocElabContext).docReconstructionPlaceholder, (← getThe DocElabM.State).highlightDeduplicationTable) with
    | (.some placeholder, .some exportTable) =>
      let (key, exportTable) := hls.export.run exportTable
      modifyThe DocElabM.State ({ · with highlightDeduplicationTable := exportTable })
      ``(reconstructHighlight $placeholder $(quote key))
    | _ =>
      let repr := hlToExport hls
      ``(hlFromExport! $(quote repr))

/--
De-indents and returns (syntax of) a Block representation containing highlighted Lean code.
The argument `hls` must be a highlighting of the parsed string `str`.
-/
private meta def toHighlightedLeanBlock [Literal k] (shouldShow : Bool)
    (hls : Highlighted) (str : TSyntax k) : DocElabM Term := do
  if !shouldShow then
    return ← ``(Block.concat #[])

  let col? := (← getRef).getPos? |>.map (← getFileMap).utf8PosToLspPos |>.map (·.character)
  let hls := match col? with
  | .none => hls
  | .some col => hls.deIndent col

  let range := str.raw.getRange?
  let range := range.map (← getFileMap).utf8RangeToLspRange
  ``(Block.other
      (Block.lean $(← quoteHighlightViaSerialization hls) (some $(quote (← getFileName))) $(quote range))
      #[Block.code $(quote (Literal.decode str))])

/--
Returns (syntax of) an Inline representation containing highlighted Lean code.
The argument `hls` must be a highlighting of the parsed string `str`.
-/
private meta def toHighlightedLeanInline [Literal k] (shouldShow : Bool)
    (hls : Highlighted) (str : TSyntax k) : DocElabM Term := do
  if !shouldShow then
    return ← ``(Inline.concat #[])

  ``(Inline.other (Verso.Stem.InlineLean.Inline.lean $(← quoteHighlightViaSerialization hls)) #[Inline.code $(quote (Literal.decode str))])


/--
Sets `linter.unusedVariables` to `false` in all `CommandContextInfo.options` within an info tree.

This prevents the outer unused variable linter from re-processing variables that the inner linter
(running via `elabCommandTopLevel`) has already correctly handled. This is needed to allow the
unused variable linter to do the right thing for embedded Lean code. On the one hand, the linter
needs to run, so that its warnings are accurately recorded. But the linter also may run on the Verso
document, at which time it can inspect the info trees left behind by the embedded Lean and generate
spurious warnings. Turning it off before saving info trees works around this issue.
-/
public meta partial def disableUnusedVarLinterInInfoTree : InfoTree → InfoTree
  | .context (.commandCtx ci) child =>
    .context (.commandCtx { ci with options := Lean.Linter.linter.unusedVariables.set ci.options false })
      (disableUnusedVarLinterInInfoTree child)
  | .context pci child =>
    .context pci (disableUnusedVarLinterInInfoTree child)
  | .node info children =>
    .node info (children.map disableUnusedVarLinterInInfoTree)
  | .hole id => .hole id

/--
Runs `act` and collects the info trees that it produces into a single tree.

This function is a lower-level building block used by elaborators that are aleady in the saved scope
of the document's Lean code. Term elaborators should call `elabInlineLean` instead to correctly
establish the scope.

The unused variable linter is disabled in this saved tree because Lean code is linted when it is
elaborated, and the linter would otherwise report binders from the inline code when linting the
surrounding Verso command, leading to spurious warnings.

The resulting info tree is pushed onto the trees that were present when `act` started. It is also
returned so it can be used for highlighting.
-/
meta def withInlineLeanInfoTree [Monad m] [MonadInfoTree m] [MonadFinally m] [MonadEnv m] [MonadFileMap m]
    [MonadMCtx m] [MonadResolveName m] [MonadOptions m] [MonadNameGenerator m]
    (elaborator : Name) (stx : Syntax) (act : m α) : m (α × InfoTree) := do
  let saved ← getResetInfoTrees
  MonadFinally.tryFinally' act fun _ => do
    let ctx := PartialContextInfo.commandCtx {
      env := ← getEnv, fileMap := ← getFileMap, mctx := ← getMCtx, currNamespace := ← getCurrNamespace,
      openDecls := ← getOpenDecls, options := ← getOptions, ngen := ← getNGen
    }
    let tree := disableUnusedVarLinterInInfoTree <|
      .context ctx (.node (.ofCommandInfo { elaborator, stx }) (← getInfoState).trees)
    modifyInfoState fun s => { s with trees := saved.push tree }
    pure tree

/--
Runs `act` to elaborate inline Lean code in the saved scope that the document's Lean code has
established.  The resulting info trees are saved as one tree with appropriate options, associated
with `elaborator` and `stx`.

This is the main entry point to be used when elaborating inline terms and goals. It ensures that the
current namespace and open declarations are in effect, that the saved tree's context records them,
and that the section variables are elaborated at the right time and passed to `act`. The tree is
pushed onto the document's info trees.

The returned tree is for highlighting. It also contains the binders of the section variables, so
that highlighting with the document's binder IDs identifies them with the `variable` command's
variables.
-/
meta def elabInlineLean (elaborator : Name) (stx : Syntax) (act : Array Expr → TermElabM α) :
    TermElabM (α × InfoTree) := do
  let ((result, binders), tree) ←
    runWithOpenDecls <| withInlineLeanInfoTree elaborator stx <| runWithVariablesAndBinders act
  let tree :=
    match tree with
    | .context ctx (.node info children) => .context ctx (.node info (binders ++ children))
    | tree => tree
  return (result, tree)

/--
Elaborates the term `stx` and applies `act` to the resulting expression, collecting the messages.

The term is elaborated against the expected type `type?` when there is one, with the names in
`universes?` as universe parameters. `act` runs in the context of the term, and only when
elaboration succeeds (that is, when it does not log an error). If either elaboration or `act` throws
an exception, it is caught and added to the message log.

If elaboration and `act` both succeed, then the result of `act` is returned. This is paired with the
info tree and message log produced during elaboration. The messages in the log are not added to the
surrounding message log; callers should report them appropriately.
-/
private meta def elabTermCollectingMessages
    (elaborator : Name) (ref : Syntax) (stx : Syntax) (type? universes? : Option StrLit)
    (act : Expr → TermElabM α) :
    TermElabM (Option α × InfoTree × MessageLog) := do
  let leveller : TermElabM Expr → TermElabM Expr :=
    if let some us := universes? then
      let us :=
        us.getString.splitOn " " |>.filterMap fun (s : String) =>
          if s.isEmpty then none else some s.toName
      Elab.Term.withLevelNames us
    else id
  let initMsgs ← Core.getMessageLog
  try
    Core.resetMessageLog
    let (value?, tree) ← elabInlineLean elaborator ref fun _ => do
      try
        let expectedType ← type?.mapM fun (s : StrLit) => do
          match Parser.runParserCategory (← getEnv) `term s.getString (← getFileName) with
          | .error e => throwErrorAt s e
          | .ok stx => withEnableInfoTree false do
            let t ← leveller <| Elab.Term.elabType stx
            Term.synthesizeSyntheticMVarsNoPostponing
            let t ← instantiateMVars t
            if t.hasExprMVar || t.hasLevelMVar then
              throwErrorAt s "Type contains metavariables: {t}"
            pure t
        let e ← leveller <| Elab.Term.elabTerm (catchExPostpone := true) stx expectedType
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← Term.levelMVarToParam (← instantiateMVars e)
        Term.synthesizeSyntheticMVarsNoPostponing
        if (← Core.getMessageLog).hasErrors then pure none
        else some <$> act (← instantiateMVars e)
      catch ex =>
        -- An abort signals that its error is already logged.
        match ex with
        | .error ref msg => logErrorAt ref msg; pure none
        | .internal id _ => if isAbortExceptionId id then pure none else throw ex
    pure (value?, tree, ← Core.getMessageLog)
  finally
    Core.setMessageLog initMsgs

/--
Elaborates a Lean term in a document, reports its messages, and highlights it.

The term is the contents of the code literal `term`. It is elaborated in the scope that the
document's Lean code has established, against the expected type `type?` when there is one, with the
names in `universes?` as universe parameters. If elaboration succeeds, then `act` is applied to the
resulting expression in the same context.

If elaboration or `act` throws an error, it is logged, and the resulting value is `none`. Otherwise,
the value of `act` is returned. The highlighted term is always returned. Messages are saved and
reported according to `config`, specifically its name field and error flag. The messages that are
not silent are part of the highlighted term.

-/
meta def elabLeanTerm [Literal k]
    (elaborator : Name) (config : LeanBlockConfig) (ref : Syntax) (term : TSyntax k)
    (type? universes? : Option StrLit) (act : Expr → TermElabM α) :
    DocElabM (Option α × Highlighted) :=
  -- Async elab is turned off to make sure that info trees and messages are available when highlighting
  withoutAsync do
    let stx ← parseStrLitAsCategory `term term
    EmbeddedLeanSyntax.save stx
    let (value?, tree, messages) ←
      elabTermCollectingMessages elaborator ref stx type? universes? act
    let binderIds ← getBinderIds
    let outputs ←
      if config.name.isSome then highlightOutputs messages binderIds #[some tree] else pure []
    saveAndReportMessages config.name config.error term messages outputs
    let shown := messages.toArray.filter (!·.isSilent)
    let (hls, _) ← highlightWithBinderIds binderIds stx shown (PersistentArray.empty.push tree)
    pure (value?, hls)

meta def elabCommands [Literal k] (config : LeanBlockConfig) (str : TSyntax k)
    (toHighlightedLeanContent :
      (shouldShow : Bool) → (hls : Highlighted) → (str : TSyntax k) → DocElabM Term)
    (minCommands : Option Nat := none)
    (maxCommands : Option Nat := none) :
    DocElabM Term :=
  withoutAsync <| do
    PointOfInterest.save (← getRef) ((config.name.map (·.toString)).getD (abbrevFirstLine 20 (Literal.decode str)))
      (kind := Lsp.SymbolKind.file)
      (detail? := some ("Lean code" ++ config.outlineMeta))

    let col? := (← getRef).getPos? |>.map (← getFileMap).utf8PosToLspPos |>.map (·.character)

    let origScopes ← if config.fresh then pure [{header := ""}] else getScopes

    -- Turn off async elaboration so that info trees and messages are available when highlighting syntax.
    -- Elaborate declarations as public so that documented code keeps its written names rather than
    -- the mangled private names used in a module, and so later code blocks can refer to them.
    let origScopes := origScopes.modifyHead fun sc =>
      let opts := Elab.async.set sc.opts false
      let opts := pp.tagAppFns.set opts true
      { sc with opts, isPublic := true }

    let text ← getFileMap
    let (ictx, startPos) ← SyntaxUtils.strLitInputContext str.raw (← getFileName)
    let cctx : Command.Context := { fileName := ← getFileName, fileMap := text, snap? := none, cancelTk? := none}

    -- Name auxiliary declarations under the module's private prefix, as `Command.mkState` does,
    -- so that documents elaborated in different modules don't create clashing names.
    let mut cmdState : Command.State := {
      env := ← getEnv, maxRecDepth := ← MonadRecDepth.getMaxRecDepth, scopes := origScopes,
      auxDeclNGen := .ofPrefix <| mkPrivateName (← getEnv) .anonymous
    }
    let mut pstate := { pos := startPos, recovering := false, leadingStartPos? := none }
    let mut cmds := #[]
    let mut cmdTrees : Array (Option Lean.Elab.InfoTree) := #[]

    repeat
      let scope := cmdState.scopes.head!
      let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
      let (cmd, ps', messages) := Parser.parseCommand ictx pmctx pstate cmdState.messages
      cmds := cmds.push cmd
      EmbeddedLeanSyntax.save cmd
      pstate := ps'
      cmdState := { cmdState with messages := messages }


      -- Use elabCommandTopLevel so that linters run after each command (matching Lean's normal
      -- behavior). Since it resets messages and infoState, save and restore them to accumulate.
      let savedMsgs := cmdState.messages
      let savedTrees := cmdState.infoState.trees
      cmdState ← withInfoTreeContext (mkInfoTree := pure ∘ InfoTree.node (.ofCommandInfo {elaborator := `Manual.Meta.lean, stx := cmd})) <|
        runCommand (Command.elabCommandTopLevel cmd) cmd cctx cmdState
      -- `elabCommandTopLevel` reset the info state, so the trees present now are exactly this
      -- command's; record them for the batched highlighting pass below.
      cmdTrees := cmdTrees.push <|
        match cmdState.infoState.trees.toArray with
        | #[t] => some t
        | #[] => none
        | ts => some (.node (.ofCommandInfo {elaborator := `Manual.Meta.lean, stx := cmd}) ts.toPArray')
      cmdState := { cmdState with
        messages := savedMsgs ++ cmdState.messages,
        infoState := { cmdState.infoState with trees := savedTrees ++ cmdState.infoState.trees }
      }

      if Parser.isTerminalCommand cmd then break

    let nonTerm := cmds.filter (! Parser.isTerminalCommand ·)
    if let some maxCmds := maxCommands then
      if h : nonTerm.size > maxCmds then
        logErrorAt nonTerm.back m!"Expected at most {maxCmds} commands, but got {nonTerm.size} commands."

    if let some minCmds := minCommands then
      if h : nonTerm.size < minCmds then
        let blame := nonTerm[0]? |>.getD (← getRef)
        logErrorAt blame m!"Expected at least {minCmds} commands, but got {nonTerm.size} commands."

    let origEnv ← getEnv
    let binderIds ← getBinderIds
    try
      setEnv cmdState.env
      setScopes cmdState.scopes

      -- The inner linter has already run correctly via elabCommandTopLevel, so we need to avoid
      -- re-running it.
      for t in cmdState.infoState.trees do
        pushInfoTree (disableUnusedVarLinterInInfoTree t)


      let nonSilentMsgs := cmdState.messages.toArray.filter (!·.isSilent)
      -- One batched highlighting pass shares caches between the whole block's commands. The binder
      -- IDs of earlier blocks give section variables the IDs of their `variable` commands.
      let (hlArr, binderIds') ← highlightManyWithBinderIds binderIds cmds nonSilentMsgs cmdTrees
        (includeUnparsed := true) (startPos? := some startPos)
      setBinderIds binderIds'
      let hls := hlArr.foldl (· ++ ·) Highlighted.empty

      toHighlightedLeanContent config.show hls str
    finally
      let outputs ←
        if config.name.isSome then highlightOutputs cmdState.messages binderIds cmdTrees
        else pure []
      if !config.keep then
        setEnv origEnv

      saveAndReportMessages config.name config.error str cmdState.messages outputs

where
  runCommand (act : Command.CommandElabM Unit) (stx : Syntax)
      (cctx : Command.Context) (cmdState : Command.State) :
      DocElabM Command.State := do
    let (output, cmdState) ←
      match (← liftM <| IO.FS.withIsolatedStreams <| EIO.toIO' <| (act.run cctx).run cmdState) with
      | (output, .error e) => Lean.logError e.toMessageData; pure (output, cmdState)
      | (output, .ok ((), cmdState)) => pure (output, cmdState)

    if output.trimAscii.isEmpty then return cmdState

    let log : MessageData → Command.CommandElabM Unit :=
      if let some tok := firstToken? stx then logInfoAt tok
      else logInfo

    match (← liftM <| EIO.toIO' <| ((log output).run cctx).run cmdState) with
    | .error _ => pure cmdState
    | .ok ((), cmdState) => pure cmdState

/--
Elaborates the provided Lean command in the context of the current Verso module.
-/
@[code_block]
meta def lean : CodeBlockExpanderOf LeanBlockConfig
  | config, str => do
    -- Only a code block is rendered wide enough for its line lengths to matter.
    if config.show then warnLongLines str
    elabCommands config str toHighlightedLeanBlock

@[role]
meta def leanCommand : RoleExpanderOf LeanBlockConfig
  | config, inls => do
    if let some str ← onlyCode? inls then
      elabCommands config str toHighlightedLeanInline (minCommands := some 1) (maxCommands := some 1)
    else
      `(sorry)


/--
Elaborates the provided Lean term in the context of the current Verso module.
-/
@[code_block]
meta def leanTerm : CodeBlockExpanderOf LeanInlineConfig
  | config, str => do
    let (_, hls) ←
      elabLeanTerm `Manual.leanTerm config.toLeanBlockConfig str str config.type config.universes
        fun _ => pure ()
    toHighlightedLeanBlock config.show hls str

/--
Elaborates the provided Lean term in the context of the current Verso module.
-/
@[role lean]
meta def leanInline : RoleExpanderOf LeanInlineConfig
  | config, inlines => do
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := term, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the example name"

    let (type?, hls) ←
      elabLeanTerm `Manual.leanInline config.toLeanBlockConfig arg term config.type config.universes
        fun e => do
          let t ← Meta.inferType e >>= instantiateMVars >>= (Meta.ppExpr ·)
          pure <| Std.Format.group <| (← Meta.ppExpr e) ++ (" :" ++ .line) ++ t

    if let some type := type? then
      if let some v := RoleView.of ⟨← getRef⟩ then
        Hover.addCustomHover (mkNullNode #[v.braceOpen, v.braceClose]) type
        Hover.addCustomHover v.name type

    toHighlightedLeanInline config.show hls term


/--
Elaborates the provided term in the current Verso context, then ensures that it's a type class that has an instance.
-/
@[role]
meta def inst : RoleExpanderOf LeanBlockConfig
  | config, inlines => do
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := term, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the example name"

    let (_, hls) ←
      elabLeanTerm `Manual.inst config arg term none none fun e => discard <| Meta.synthInstance e

    toHighlightedLeanInline config.show hls term

/--
Elaborates the contained document in a new section.
-/
@[directive_expander leanSection]
meta def leanSection : IncrementalDirectiveExpander
  | args, contents => do
    let name? ← ArgParse.run ((some <$> .positional `name .string) <|> pure none) args
    let scopes ← getScopes
    let curScope := scopes.head!
    -- Push a new scope for each component of the section name (matching Lean's behavior for
    -- `section a.b.c`), or a single anonymous scope if no name is given.
    let headers := match name? with
      | some n => n.toName.componentsRev.reverse.map (Name.toString ·)
      | none => [""]
    let newScopes := headers.foldl (init := scopes) fun acc header =>
      { curScope with header } :: acc
    setScopes newScopes
    -- Push scoped environment extensions for each scope level (matching what `section` does),
    -- so that local macros and scoped attributes defined inside are properly deactivated on exit.
    for _ in headers do
      Lean.pushScope
    -- Pop the scopes we pushed (both the scope list and the scoped extensions)
    let popScopes : DocElabM Unit := do
      let scopes ← getScopes
      setScopes (scopes.drop headers.length)
      for _ in headers do
        Lean.popScope
    return Incremental.elabChildrenThen contents (fun xs => ``(Block.concat $xs))
      (cleanup := popScopes)

private def getClass : MessageSeverity → String
  | .error => "error"
  | .information => "information"
  | .warning => "warning"

block_extension Block.leanOutput via withHighlighting where
  traverse _ _ _ := do
    pure none
  toTeX :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean output while rendering TeX: " ++ err ++ "\n" ++ toString data
        pure .empty
      | .ok ((msg, _summarize, expandTraces) : Highlighted.Message × Bool × List Name) =>
        msg.toTeX (expandTraces := expandTraces) (g := AnyStem)
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean output while rendering HTML: " ++ err ++ "\n" ++ toString data
        pure .empty
      | .ok ((msg, summarize, expandTraces) : Highlighted.Message × Bool × List Name) =>
        codeBlock .leanOutput <$> msg.blockHtml summarize (expandTraces := expandTraces) (g := AnyStem)


structure LeanOutputConfig where
  name : Ident
  «show» : Bool := true
  severity : Option MessageSeverity
  summarize : Bool
  whitespace : WhitespaceMode
  normalizeMetas : Bool
  allowDiff : Nat
  expandTraces : List Name := []
  startAt : Option String := none
  stopAt : Option String := none

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

meta def LeanOutputConfig.parser : ArgParse m LeanOutputConfig :=
  LeanOutputConfig.mk <$>
    .positional `name output <*>
    .flag `show true <*>
    .named `severity .messageSeverity true <*>
    .flag `summarize false <*>
    .namedD `whitespace .whitespaceMode .exact <*>
    .flag `normalizeMetas true <*>
    .namedD `allowDiff .nat 0 <*>
    .many (.named `expandTrace .name false) <*>
    .named `startAt .string true <*>
    .named `stopAt .string true
where
  output : ValDesc m Ident := {
    description := "output name",
    signature := .Ident
    get := fun
      | .name x => pure x
      | other => throwError "Expected output name, got {repr other}"
  }

meta instance : FromArgs LeanOutputConfig m := ⟨LeanOutputConfig.parser⟩

end

private meta def withNl (s : String) : String :=
  if s.endsWith "\n" then s else s ++ "\n"

open SubVerso.Examples.Messages in
@[code_block]
meta def leanOutput : CodeBlockExpanderOf LeanOutputConfig
 | config, str => do

    PointOfInterest.save (← getRef) (config.name.getId.toString)
      (kind := Lsp.SymbolKind.file)
      (selectionSyntax? := some config.name)
      (detail? := some ("Lean output" ++ (config.severity.map (s!" ({sevStr ·})") |>.getD "")))

    let msgs : List Highlighted.Message ← getOutputs config.name

    let expected :=
      if config.normalizeMetas then
        normalizeMetavars str.getVersoCodeBlock
      else str.getVersoCodeBlock

    let mut texts : Array (Highlighted.Span.Kind × String) := #[]

    if config.allowDiff == 0 then
      for msg in msgs do
        let msg ←
          if let some b := config.startAt then
            if let some msg' := msg.startAt b then pure msg'
            else
              texts := texts.push (msg.severity, msg.toString (expandTraces := config.expandTraces))
              continue
          else pure msg

        let msg ←
          if let some e := config.stopAt then
            if let some msg' := msg.stopAt e then pure msg'
            else
              texts := texts.push (msg.severity, msg.toString (expandTraces := config.expandTraces))
              continue
          else pure msg

        let txt := msg.toString (expandTraces := config.expandTraces)
        texts := texts.push (msg.severity, txt)
        let actual :=
          if config.normalizeMetas then
            normalizeMetavars txt
          else txt
        if mostlyEqual config.whitespace expected actual then
          if let some s := config.severity then
            if s != msg.severity.toSeverity then
              throwErrorAt str s!"Expected severity {sevStr s}, but got {sevStr msg.severity.toSeverity}"
          if config.show then
            let content ← `(Block.other {Block.leanOutput with data := ToJson.toJson ($(quote msg), $(quote config.summarize), ($(quote config.expandTraces) : List Name))} #[Block.code $(quote str.getVersoCodeBlock)])
            return content
          else return (← ``(Block.concat #[]))
    else
      let mut best : Option (Nat × String × Highlighted.Message) := none
      for msg in msgs do
        let txt := msg.toString (expandTraces := config.expandTraces)
        texts := texts.push (msg.severity, txt)
        let actual :=
          if config.normalizeMetas then
            normalizeMetavars txt
          else txt
        let (d, d') := diffSize config.whitespace expected actual
        if d ≤ config.allowDiff then
          if let some (n, _, _) := best then
            if d < n then best := (d, d', msg)
          else best := (d, d', msg)
      if let some (d, d', msg) := best then
        if let some s := config.severity then
          let sev := msg.severity.toSeverity
          if s != sev then
            throwErrorAt str s!"Expected severity {sevStr s}, but got {sevStr sev}"

        Log.logSilentInfo m!"Diff is {d} lines:\n{d'}"
        if config.show then
          let content ← `(Block.other {Block.leanOutput with data := ToJson.toJson ($(quote msg), $(quote config.summarize), ($(quote config.expandTraces) : List Name))} #[Block.code $(quote str.getVersoCodeBlock)])
          return content
        else return (← ``(Block.concat #[]))

    let suggs : Array (Nat × Meta.Hint.Suggestion) := texts.map fun (sev, msg) =>
      ((diffSize config.whitespace msg str.getVersoCodeBlock).1, {
        suggestion := withNl msg,
        preInfo? := some s!"{sevStr sev.toSeverity}: "
      })
    let suggs : Array Meta.Hint.Suggestion := suggs.qsort (fun x y => x.1 < y.1) |>.map (·.2)

    let hintMsg := if suggs.size > 1 then m!"Replace with one of the actual messages:" else m!"Replace with the actual message:"
    let hint ← hintAt str hintMsg suggs

    throwErrorAt str (m!"Didn't match{if config.allowDiff > 0 then s!" even with allowDiff := {config.allowDiff}" else ""} - got: {indentD (toMessageData <| texts.map (Std.Format.text ·.2))}\nbut expected:{indentD (toMessageData str.getVersoCodeBlock)}" ++ hint)
where
  sevStr : MessageSeverity → String
    | .error => "error"
    | .information => "information"
    | .warning => "warning"

  mostlyEqual (ws : WhitespaceMode) (s1 s2 : String) : Bool :=
    messagesMatch (ws.apply s1.trimAscii.copy) (ws.apply s2.trimAscii.copy)

  diffSize (ws : WhitespaceMode) (s1 s2 : String) : (Nat × String) :=
    let s1 := ws.apply s1.trimAscii.copy |>.splitOn "\n" |>.toArray
    let s2 := ws.apply s2.trimAscii.copy |>.splitOn "\n" |>.toArray
    let d := Diff.diff s1 s2
    let insDel := d.filter fun
      | (.insert, _) => true
      | (.delete, _) => true
      | _ => false
    (insDel.size, Diff.linesToString d)


inline_extension Inline.name via withHighlighting where
  traverse _ _ _ := do
    pure none
  toTeX := some <| fun go _ _ content => content.mapM go
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        hl.inlineHtml (g := AnyStem) "examples"

structure NameConfig where
  full : Option Name

section
variable [Monad m] [MonadError m] [MonadLiftT CoreM m] [MonadLiftT TermElabM m]

meta def NameConfig.parse : ArgParse m NameConfig :=
  NameConfig.mk <$> ((fun _ => none) <$> .done <|> .positional `name ref)
where
  ref : ValDesc m (Option Name) := {
    description := "reference name"
    signature := .Ident
    get := fun
      | .name x =>
        try
          let resolved ← liftM (runWithOpenDecls (realizeGlobalConstNoOverloadWithInfo x))
          return some resolved
        catch
          | .error ref e => throwErrorAt ref e
          | _ => return none
      | other => throwError "Expected reference name, got {repr other}"
  }

meta instance : FromArgs NameConfig m := ⟨NameConfig.parse⟩
end

meta def constTok [Monad m] [MonadEnv m] [MonadLiftT MetaM m] [MonadLiftT IO m]
    (name : Name) (str : String) :
    m Highlighted := do
  let docs ← findDocString? (← getEnv) name
  let sig := toString (← (PrettyPrinter.ppSignature name)).1
  pure <| .token ⟨.const name sig docs false none, str⟩

@[role]
meta def name : RoleExpanderOf NameConfig
  | cfg, #[arg] => do
    let some { content := name, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the example name"
    let exampleName := name.getVersoCode.toName
    let identStx := mkIdentFrom arg (cfg.full.getD exampleName) (canonical := true)

    try
      let resolvedName ←
        runWithOpenDecls <|
          withInfoTreeContext (mkInfoTree := pure ∘ InfoTree.node (.ofCommandInfo {elaborator := `Manual.Meta.name, stx := identStx})) do
            realizeGlobalConstNoOverloadWithInfo identStx

      let hl : Highlighted ← constTok resolvedName name.getVersoCode

      `(Inline.other {Inline.name with data := ToJson.toJson $(quote hl)} #[Inline.code $(quote name.getVersoCode)])
    catch e =>
      logErrorAt identStx e.toMessageData
      ``(Inline.code $(quote name.getVersoCode))
  | _, more =>
    if h : more.size > 0 then
      throwErrorAt more[0] "Unexpected contents"
    else
      throwError "Unexpected arguments"

-- Placeholder for module names (eventually hyperlinking these will be important, so better to tag them now)

@[role]
meta def module : RoleExpanderOf Unit
  | (), #[arg] => do
    let some { content := name, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the module's name"
    let exampleName := name.getVersoCode.toName
    let identStx := mkIdentFrom arg exampleName (canonical := true)
    ``(Inline.code $(quote name.getVersoCode))
  | _, more =>
    if h : more.size > 0 then
      throwErrorAt more[0] "Expected code literal with the module's name"
    else
      throwError "Expected code literal with the module's name"
