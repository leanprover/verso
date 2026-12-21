/-
Copyright (c) 2023-2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Doc.Elab.Monad
meta import Verso.Doc.Elab.Monad
public import Lean.DocString.Syntax
public meta import Verso.Doc.Elab.ExtensionResolution
import Verso.Doc.Elab.Inline
public import Verso.Doc.Elab.Inline
public meta import Verso.Doc.Elab.Inline
public import Verso.Doc.Elab.Block
public meta import Verso.Doc.Elab.Block
public meta import Verso.Doc.PartialDirectiveView

namespace Verso.Doc.Elab

open Lean Elab
open PartElabM
open DocElabM
open Lean.Doc (ArgView ArgValView BlockView DescItemView MathMode VersoBlock)
open Lean.Doc.Parser
open Verso.ArgParse (SigDoc)

set_option backward.privateInPublic false

/--
Elaborates the children's terms {lit}`child_array% [p] T xs` as
{name}`Incremental.elabChildArraySyntax` describes.
-/
@[term_elab Incremental.childArray]
public meta def elabChildArrayTerm : Term.TermElab := Incremental.elabChildArraySyntax

@[inline_expander Lean.Doc.Parser.Inline.text]
public meta partial def _root_.Lean.Doc.Parser.Inline.text.expand : InlineExpander
  -- `quote` builds the literal without source locations, preventing unwanted hover info
  | .text v => ``(Inline.text $(quote v.getVersoText))
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.linebreak]
public meta def _root_.Lean.Doc.Parser.Inline.linebreak.expand : InlineExpander
  | .linebreak _ => ``(Inline.linebreak $(quote "\n"))
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.emph]
public meta def _root_.Lean.Doc.Parser.Inline.emph.expand : InlineExpander
  | .emph v => do
    ``(Inline.emph #[$[$(← v.content.mapM elabInline)],*])
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.bold]
public meta def _root_.Lean.Doc.Parser.Inline.bold.expand : InlineExpander
  | .bold v => do
    ``(Inline.bold #[$[$(← v.content.mapM elabInline)],*])
  | _ => throwUnsupportedSyntax

meta def parseArgVal? (val : TSyntax ``Lean.Doc.Parser.argVal) : Option ArgVal :=
  match ArgValView.of val with
  | some (.str s _) => some <| .str s
  | some (.name x) => some <| .name x
  | some (.num n _) => some <| .num n
  | none => none

/--
The arguments {name}`argStx` as values for an expander's argument parser.

An argument that parse error recovery left incomplete is an error, or is left out when
{name}`completeOnly` is true.
-/
public meta def parseArgs (argStx : TSyntaxArray ``Lean.Doc.Parser.arg) (completeOnly := false) :
    DocElabM (Array Arg) := do
  let mut argVals := #[]
  let parseArgVal (v : TSyntax ``Lean.Doc.Parser.argVal) : DocElabM (Option ArgVal) := do
    match parseArgVal? v with
    | some val => return some val
    | none =>
      if completeOnly then return none
      else throwErrorAt v "Can't decode argument value '{repr v}'"
  for arg in argStx do
    if completeOnly && arg.raw.hasMissing then continue
    match ArgView.of arg with
    | some (.anon (val := v) ..) =>
      let some v ← parseArgVal v | continue
      argVals := argVals.push (.anon v)
    | some (.named (parens := none) (name := x) (val := v) ..) => do
      let some val ← parseArgVal v | continue
      -- A named argument without parentheses is the deprecated spelling.
      let src := (← getFileMap).source
      if let some ⟨s, e⟩ := x.raw.getRange? (canonicalOnly := true) then
        if let some ⟨s', e'⟩ := v.raw.getRange? (canonicalOnly := true) then
          let hint ← MessageData.hint m!"Replace with the updated syntax:" #[s!"({s.extract src e} := {s'.extract src e'})"] (ref? := some arg)
          logWarningAt arg m!"Deprecated named argument syntax for `{x}`{hint}"
      argVals := argVals.push (.named arg x val)
    | some (.named (parens := some _) (name := x) (val := v) ..) =>
      let some v ← parseArgVal v | continue
      argVals := argVals.push (.named arg x v)
    | some (.flag (name := x) (isOn := isOn) ..) =>
      argVals := argVals.push (.flag arg x isOn)
    | none =>
      unless completeOnly do throwErrorAt arg "Can't decode argument '{repr arg}'"
  pure argVals

open Lean.Parser.Term in
open Lean.Doc in
meta def appFallback
    (stx : Syntax)
    (name : Ident) (resolvedName : Name)
    (argVals : Array Arg) (subjectArr : Option (Array VersoInline))
    : DocElabM Term := do
  let f := mkIdentFrom name resolvedName
  let valStx : ArgVal → DocElabM Term := fun
    | .str s => pure s
    | .num n => pure n
    | .name x => pure x

  let argStx : Array Syntax ← argVals.mapM fun
    | .anon v => valStx v
    | .named _orig y v => do `(namedArgument|($y := $(← valStx v))) -- TODO location
    | .flag _orig y v => `(namedArgument|($y := $(quote v))) -- TODO location
  let subs ← subjectArr.mapM (·.mapM elabInline)
  let arrArg ← match subs with
    | some ss => (#[·]) <$> `(#[$ss,*])
    | none => pure #[]
  let appStx :=
    Syntax.node2 stx.getHeadInfo ``app
      f (.node .none nullKind <| arrArg ++ argStx)
  return ⟨appStx⟩

private meta def expanderDocHover (stx : Syntax) (what : String) (name : Name) (doc? : Option String) (sig? : Option SigDoc) : DocElabM Unit := do
  let mut out := s!"{what} `{name}`"
  if let some sig := sig? then

    out := out ++ "\n\n" ++ (← sig.toString)
  if let some d := doc? then
    out := out ++ "\n\n" ++ d
  Hover.addCustomHover stx out

private inductive ExtensionResultShape where
  | inline
  | block

private meta def extensionResult {α : Type}
    (shape : ExtensionResultShape)
    (what : String) (nameStx : Ident) (resolvedName : Name)
    (expanders : Array (α × Option String × Option SigDoc))
    (run : α → DocElabM (Array (TSyntax `term))) :
    DocElabM Term := do
  let genre := (← readThe DocElabContext).genreSyntax
  tryExtensionExpanders expanders fun (e, doc?, sig?) => do
    let termStxs ← withFreshMacroScope <| run e
    expanderDocHover nameStx what resolvedName doc? sig?
    match shape with
    | .inline =>
      let termStxs ← termStxs.mapM fun t => (``(($t : Inline $(⟨genre⟩))))
      if h : termStxs.size = 1 then return termStxs[0]
      else return (← ``(Inline.concat (genre := $(⟨genre⟩)) #[$[$termStxs],*]))
    | .block =>
      return (← ``(Block.concat (genre := $(⟨genre⟩)) #[$[$termStxs],*]))

open Lean.Parser.Term in
@[inline_expander Lean.Doc.Parser.Inline.role]
public meta def _root_.Lean.Doc.Parser.Inline.role.expand : InlineExpander
  | .role v => do
      let (name, args, subjects) := (v.name, v.args, v.content)
      withRef v.stx <| withFreshMacroScope <| withIncRecDepth <| do
        let (resolvedName, exp) ← registeredExtensionExpanders
          "role" "@[role]" registeredRoleNames roleExpandersFor isRoleExpanderTargetType name
        let argVals ← parseArgs args
        extensionResult .inline "Role" name resolvedName exp fun e => e argVals subjects
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.link]
public meta def _root_.Lean.Doc.Parser.Inline.link.expand : InlineExpander
  | .link v => do
    let url : TSyntax `term ←
      match v.target with
      | .url (url := u) .. => pure (quote u.getVersoLinkUrl)
      | .ref (name := name) .. => addLinkRef name
    ``(Inline.link #[$[$(← v.content.mapM elabInline)],*] $url)
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.footnote]
public meta def _root_.Lean.Doc.Parser.Inline.footnote.expand : InlineExpander
  | .footnote v => do
    ``(Inline.footnote $(quote v.getName) $(← addFootnoteRef v.name))
  | _ => throwUnsupportedSyntax


/-- Whether the genre of the document that is being elaborated has its images in the project. -/
meta def hasLocalImages : DocElabM Bool := do
  let genre := (← readThe DocElabContext).genre
  return (← Meta.synthInstance? (mkApp (mkConst ``LocalImages) genre)).isSome

@[inline_expander Lean.Doc.Parser.Inline.image]
public meta def _root_.Lean.Doc.Parser.Inline.image.expand : InlineExpander
  | .image v => do
    if ← hasLocalImages then
      let genre : Term := ⟨(← readThe DocElabContext).genreSyntax⟩
      let path : TSyntax `term ←
        match v.target with
        | .url (url := u) .. =>
          match ← resolveImageFile (← getFileName) u.getVersoLinkUrl with
          | .ok path => pure (quote path)
          | .error msg => throwErrorAt u msg
        | .ref (name := name) .. => addImageRef name
      return ← ``(LocalImages.image (genre := $genre) $(quote v.getAlt) $path)
    let url : TSyntax `term ←
      match v.target with
      | .url (url := u) .. => pure (quote u.getVersoLinkUrl)
      | .ref (name := name) .. => addLinkRef name
    ``(Inline.image $(quote v.getAlt) $url)
  | _ => throwUnsupportedSyntax


@[inline_expander Lean.Doc.Parser.Inline.code]
public meta def _root_.Lean.Doc.Parser.Inline.code.expand : InlineExpander
  | .code v => ``(Inline.code $(quote v.getVersoCode))
  | _ => throwUnsupportedSyntax


/-- Both math markers share a view, which records which of them was written. -/
private meta def mathExpand : InlineExpander
  | .math v =>
    match v.mode with
    | .inline => ``(Inline.math MathMode.inline $(quote v.getVersoCode))
    | .display => ``(Inline.math MathMode.display $(quote v.getVersoCode))
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.inline_math]
public meta def _root_.Lean.Doc.Parser.Inline.inline_math.expand : InlineExpander := mathExpand

@[inline_expander Lean.Doc.Parser.Inline.display_math]
public meta def _root_.Lean.Doc.Parser.Inline.display_math.expand : InlineExpander := mathExpand


/--
The pieces of recovered syntax of a top-level block given as a null node by error recovery, or
{name}`none` for any other top-level block.

The block's _recovered syntax_ is the blocks that its parser finished before its parse error, each
one a _piece_.
-/
public meta def recoveredBlockSyntax? (cmd : VersoBlock) : Option (Array VersoBlock) :=
  if cmd.raw.isOfKind nullKind then
    some <| cmd.raw.getArgs.filterMap fun stx =>
      if stx.isMissing || stx.isOfKind `Verso.Parser.recoveredBlockStart then none
      else some ⟨stx⟩
  else none

/--
Elaborates a top-level block that isn't a null node, or one piece of a top-level block's recovered
syntax.

The part commands for the block's kind are tried first, and only the incremental ones receive the
context's snapshot bundle. When each of them rejects the block, the block is elaborated with
{name}`elabBlock` and added to the current part.
-/
public meta def elabTopLevelBlockSyntax (cmd : VersoBlock) : PartElabM Unit :=
  withTraceNode `Elab.Verso.part (fun _ => pure m!"Part modification {cmd}") <|
  withRef cmd <| withFreshMacroScope <| do
  match cmd.raw with
  | stx@(.node _ kind _) =>
    let some view := blockView? stx
      | fallback cmd
    let exp ← partCommandsFor kind
    tryCandidates exp (fun e => withFreshMacroScope <| e view) (fallback cmd)
  | _ =>
    fallback cmd
where
  fallback (cmd : VersoBlock) : PartElabM Unit := do
    if (← getThe PartElabM.State).partContext.priorParts.size > 0 then
      let which := (← getThe PartElabM.State).partContext.priorParts.findSomeRev? some |>.map fun
        | .mk _ _ _ titleString .. => s!" (namely “{titleString}”)"
        | .included n => s!" (namely `{unDocName n.getId}`)"
      let which := which.getD ""
      let msg := m!"Block content found in a context where a header was expected."
      let note := MessageData.note m!"A document part (section/chapter/etc) consists of a header, followed by zero or more blocks, followed by zero or more sub-parts. This block occurs after a sub-part{which}, but outside of the sub-parts."
      logErrorAt cmd m!"{msg}\n{note}"
      -- At this location, there's no syntactically available position for the block. Nonetheless,
      -- it is elaborated for its messages and language server information. It is, however, neither
      -- compiled nor added.
      let placeholder := mkIdent (← mkFreshUserName `docReconstInBlock)
      discard <|
        withTheReader DocElabContext ({ · with docReconstructionPlaceholder := some placeholder })
          (elabBlock cmd)
      return
    elabAndAddBlock (elabBlock cmd)

/--
Elaborates a top-level block with {name}`elabTopLevelBlockSyntax`.

A null node given by error recovery is elaborated as each piece of its recovered syntax
({name}`recoveredBlockSyntax?`) in order, and the pieces run without the snapshot bundle.
-/
public meta def partCommand (cmd : VersoBlock) : PartElabM Unit := do
  match recoveredBlockSyntax? cmd with
  | some blocks =>
    withTheReader DocElabContext ({ · with snap? := none }) do
      for b in blocks do elabTopLevelBlockSyntax b
  | none => elabTopLevelBlockSyntax cmd

/--
Resets the state for the top-level block {name}`cmd` whose declaration name is {name}`name`, and
returns the block index counter, the generator of the names of delayed highlights and the number of
sequences of children from before the block, which {name}`endTopLevelBlock` restores after it.

The counters start at 0 for the block, the names of delayed highlights are under {name}`name`, and
{name}`PartElabM.State.blockHasMissing` records whether {name}`cmd` contains {name}`Syntax.missing`.
-/
public meta def startTopLevelBlock (name : Name) (cmd : VersoBlock) :
    PartElabM (Nat × DeclNameGenerator × Nat) := do
  let saved := (← getThe PartElabM.State).nextBlockIndex
  let docState ← getThe DocElabM.State
  let savedNames := (docState.delayedHighlightNames, docState.delayedHighlightChildSequences)
  modifyThe PartElabM.State ({ · with nextBlockIndex := 0, blockHasMissing := cmd.raw.hasMissing })
  modifyThe DocElabM.State
    ({ · with delayedHighlightNames := .ofPrefix name, delayedHighlightChildSequences := 0 })
  return (saved, savedNames)

/--
Ends the elaboration of a top-level block, restoring the block index counter, the generator of the
names of delayed highlights and the number of sequences of children that
{name}`startTopLevelBlock` returned.
-/
public meta def endTopLevelBlock (saved : Nat × DeclNameGenerator × Nat) : PartElabM Unit := do
  modifyThe PartElabM.State ({ · with nextBlockIndex := saved.1 })
  modifyThe DocElabM.State
    ({ · with delayedHighlightNames := saved.2.1, delayedHighlightChildSequences := saved.2.2 })

/--
Elaborates the top-level block {name}`cmd` with {name}`partCommand`, using {name}`name` as the
declaration name.

Before calling this function, the caller must increment the block index counter with
{name}`PartElabM.nextBlockDefinitionName`, which returns the block definition name to be used as
{name}`name`. If the block's elaboration throws, the caller must preserve the document's elaboration
state ({name}`PartElabM.State` and {name}`DocElabM.State`) from after the increment, so the block's
index stays unused. The environment and the messages are not part of that state and may be rolled
back.
-/
public meta def elabTopLevelBlock (name : Name) (cmd : VersoBlock) : PartElabM Unit := do
  let saved ← startTopLevelBlock name cmd
  withTheReader DocElabContext ({ · with declName := name }) <| partCommand cmd
  endTopLevelBlock saved

@[part_command Lean.Doc.Parser.Block.footnote_ref]
public meta partial def _root_.Lean.Doc.Parser.Block.footnote_ref.command : PartCommand
  | .footnoteRef v => do
    let before := (← getThe DocElabM.State).footnoteRefs
    let contents ← v.content.mapM (elabInline ·)
    -- The footnote uses in the contents are tracked so we can check for cycles when finishing the doc
    let mut contentUses := #[]
    for (label, uses) in (← getThe DocElabM.State).footnoteRefs do
      let known := before.find? label |>.map (·.useSites.size) |>.getD 0
      contentUses := uses.useSites.foldl (init := contentUses) (start := known) fun acc use =>
        acc.push (label, use)
    addFootnoteDef v.name contents contentUses
  | _ => throwUnsupportedSyntax

@[part_command Lean.Doc.Parser.Block.link_ref]
public meta partial def _root_.Lean.Doc.Parser.Block.link_ref.command : PartCommand
  | .linkRef v => addLinkDef v.name v.getUrl
  | _ => throwUnsupportedSyntax

partial def PartElabM.State.close (endPos : String.Pos.Raw) (state : PartElabM.State) : Option PartElabM.State :=
  state.partContext.close endPos |>.map ({state with partContext := ·})

partial def PartElabM.State.closeAll (endPos : String.Pos.Raw) (state : PartElabM.State) : PartElabM.State :=
  match state.close endPos with
  | none => state
  | some state' =>
    if state'.currentLevel > 0 then
      state'.closeAll endPos
    else state'



@[part_command Lean.Doc.Parser.Block.header]
public meta partial def _root_.Lean.Doc.Parser.Block.header.command : PartCommand
  | .header v => do
    let stx := v.stx
    let titleBits ← liftDocElabM <| v.content.mapM elabInline
    let titleString := inlinesToString (← getEnv) (v.content.map (·.raw))
    let ambientLevel ← currentLevel
    let headerLevel := v.level + 1
    -- A header that is nested too deeply recovers by opening its part at the deepest level allowed
    -- in its parent.
    let headerLevel ←
      if headerLevel > ambientLevel + 1 then
        logErrorAt stx m!"Wrong header nesting - got {"".pushn '#' headerLevel} but expected at most {"#".pushn '#' ambientLevel}"
        pure (ambientLevel + 1)
      else pure headerLevel
    -- New subheader?
    if headerLevel == ambientLevel + 1 then
      -- Prelude is done!
      pure ()
    else
      if let none := stx.raw.getPos? then dbg_trace "No start position for {stx}"
      PartElabM.closePartsUntil headerLevel stx.raw.getPos!

    -- Start a new subpart
    push {
      rangeSyntax := stx,
      selectionSyntax := stx,
      expandedTitle := some (titleString, titleBits),
      metadata := none,
      blocks := {},
      priorParts := {}
    }

  | _ => throwUnsupportedSyntax

@[part_command Lean.Doc.Parser.Block.metadata_block]
public meta def _root_.Lean.Doc.Parser.Block.metadata_block.command : PartCommand
  | stx => do
    if (← getThe PartElabM.State).blockHasMissing then return
    go stx
where
  go : PartCommand
  | .metadata v => do
    let ctxt := (← getThe PartElabM.State).partContext
    if ctxt.blocks.size > 0 || ctxt.priorParts.size > 0 then
      throwErrorAt v.opener "Metadata blocks must precede both content and subsections"
    if ctxt.metadata.isSome then
      throwErrorAt v.opener "Metadata already provided for this section"
    let fields := v.fields
    let stx : Term := ⟨(← `(Lean.Parser.Term.structInst| { $[$fields],* })).raw⟩
    modifyThe PartElabM.State fun st => {st with partContext.metadata := some stx}
  | _ => throwUnsupportedSyntax

@[part_command Lean.Doc.Parser.Block.command]
public meta def includeSection : PartCommand
  | .command v => do
    unless v.name.getId == `include do Lean.Elab.throwUnsupportedSyntax
    -- An include that is partial syntax has no effect.
    if (← getThe PartElabM.State).blockHasMissing then return
    let args := v.args
    if h : args.size = 0 then throwError "Expected an argument"
    else if h : args.size > 2 then throwErrorAt args[2] "Expected one or two arguments"
    else
      let ref ← getRef
      Hover.addCustomHover ref
        r#"Includes another document at this point in the document.

  * `{include NAME}`: Includes the document as a child part.
  * `{include N NAME}`: Includes the document at header level `N`, as if its header had `N` header indicators (`#`) before it.
  "#
      match (← parseArgs args) with
      | #[.anon (.name x)] =>
        let name ← resolved x
        addPart <| .included name
      | #[.anon (.num lvl), .anon (.name x)] =>
        let name ← resolved x
        closePartsUntil lvl.getNat ref.getHeadInfo.getPos!
        addPart <| .included name
      | _ => throwErrorAt ref "Expected exactly one positional argument that is a name"
  | _ => (Lean.Elab.throwUnsupportedSyntax : PartElabM Unit)
where
 resolved id := mkIdentFrom id <$> realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (docName id.getId))

@[block_expander Lean.Doc.Parser.Block.command]
public meta def _root_.Lean.Doc.Parser.Block.command.expand : BlockExpander
  | .command v => do
    let (block, name, args) := (v.stx, v.name, v.args)
    withTraceNode `Elab.Verso.block (fun _ => pure m!"Block role {name}") <|
    withRef block <| withFreshMacroScope <| withIncRecDepth <| do
      let resolvedName ← resolveKnownExtensionName "block command" registeredBlockCommandNames name
      let exp ← blockCommandExpandersFor resolvedName
      let argVals ← parseArgs args
      if exp.isEmpty then
        return ← appFallback block name resolvedName argVals none
      extensionResult .block "Command" name resolvedName exp fun e => e argVals
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.para]
public meta partial def _root_.Lean.Doc.Parser.Block.para.expand : BlockExpander
  | .para v => do
    let genre := (← readThe DocElabContext).genreSyntax
    ``(Block.para (genre := $(⟨genre⟩)) #[$[$(← v.content.mapM elabInline)],*])
  | _ =>
    throwUnsupportedSyntax


/--
The marker of a list item. The old snapshot of the item's blocks is kept only when the marker is
unchanged.
-/
meta def listItemMarker : Syntax → Option Syntax
  | `(ListItem.item| $marker:listMarker $_*) => some marker
  | _ => none

/--
Elaborates a list item, given its syntax, as a child of its list. The item's blocks are reused only
when its marker is unchanged.
-/
meta def elabLi : Syntax → DocElabM (TSyntax `term)
  | stx@`(ListItem.item| $_:listMarker $contents*) =>
    withRef stx <| Incremental.withNarrowedReuse listItemMarker stx do
      let genre := (← readThe DocElabContext).genreSyntax
      ``(ListItem.mk (α := Block $(⟨genre⟩)) $(← Incremental.elabChildren contents))
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.ul, incremental]
public meta def _root_.Lean.Doc.Parser.Block.ul.expand : BlockExpander
  | .ul v => do
    let genre := (← readThe DocElabContext).genreSyntax
    let bullets := v.items.map (·.marker.raw)
    let items ← Incremental.elabChildrenWithTraceRecords (v.items.map (·.stx.raw)) elabLi
      (← ``(ListItem (Block $(⟨genre⟩))))
    let info := DocListInfo.mk bullets (v.items.map (·.stx.raw))
    for b in bullets do
      pushInfoLeaf <| .ofCustomInfo {stx := b, value := Dynamic.mk info}
    ``(Block.ul (genre := $(⟨genre⟩)) $items)
  | _ =>
    throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.ol, incremental]
public meta def _root_.Lean.Doc.Parser.Block.ol.expand : BlockExpander
  | .ol v => do
    let genre := (← readThe DocElabContext).genreSyntax
    let bullets := v.items.map (·.marker.raw)
    let items ← Incremental.elabChildrenWithTraceRecords (v.items.map (·.stx.raw)) elabLi
      (← ``(ListItem (Block $(⟨genre⟩))))
    let info := DocListInfo.mk bullets (v.items.map (·.stx.raw))
    for b in bullets do
      pushInfoLeaf <| .ofCustomInfo {stx := b, value := Dynamic.mk info}
    ``(Block.ol (genre := $(⟨genre⟩)) $(quote v.start) $items)
  | _ =>
    throwUnsupportedSyntax

/--
The marker and the term of a description list item. The item elaborates its term before its
description, whose old snapshot is kept only when the marker and the term are unchanged.
-/
meta def descItemHead : Syntax → Option Syntax
  | `(DescItem.item| :%$marker $term:inline* $_:block*) =>
    some (mkNullNode #[marker, mkNullNode term])
  | _ => none

/--
Elaborates a description list item, given its syntax, as a child of its list. The item's description
is reused only when its marker and term are unchanged.
-/
meta def elabDesc : Syntax → DocElabM (TSyntax `term)
  | stx@`(DescItem.item| :%$_ $term:inline* $desc:block*) =>
    withRef stx <| Incremental.withNarrowedReuse descItemHead stx do
      let genre := (← readThe DocElabContext).genreSyntax
      -- The term's errors are suppressed only when the term contains `Syntax.missing`, or when the
      -- item ends at a parse error and doesn't have a description.
      let settings ← Incremental.childErrorSettings (mkNullNode term) desc.isEmpty
      let term ← withTheReader DocElabContext ({ · with snap? := none }) <|
        withTheReader PartElabM.State
          ({ · with blockHasMissing := (mkNullNode term).hasMissing }) <|
        Incremental.withChildErrorSettings settings <| term.mapM elabInline
      ``(DescItem.mk (α := Inline $(⟨genre⟩)) (β := Block $(⟨genre⟩)) #[$term,*]
          $(← Incremental.elabChildren desc))
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.dl, incremental]
public meta def _root_.Lean.Doc.Parser.Block.dl.expand : BlockExpander
  | .dl v => do
    let genre := (← readThe DocElabContext).genreSyntax
    let colons := v.items.map (·.marker)
    let items ← Incremental.elabChildrenWithTraceRecords (v.items.map (·.stx.raw)) elabDesc
      (← ``(DescItem (Inline $(⟨genre⟩)) (Block $(⟨genre⟩))))
    let info := DocListInfo.mk colons (v.items.map (·.stx.raw))
    for b in colons do
      pushInfoLeaf <| .ofCustomInfo {stx := b, value := Dynamic.mk info}
    ``(Block.dl (genre := $(⟨genre⟩)) $items)
  | _ =>
    throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.blockquote, incremental]
public meta def _root_.Lean.Doc.Parser.Block.blockquote.expand : BlockExpander
  | .blockquote v => do
    ``(Block.blockquote $(← Incremental.elabChildren v.content))
  | _ =>
    throwUnsupportedSyntax

/--
The opening fence, name and arguments of the code block {name}`stx`, or {name}`none` for another
block. The old snapshot of a code block is kept only when the old block is a code block with the
same opening fence, name and arguments.
-/
meta def codeBlockOpeningLine (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Lean.Doc.Parser.Block.codeblock then some (mkNullNode #[stx[0], stx[1]])
  else none

@[block_expander Lean.Doc.Parser.Block.codeblock, incremental]
public meta def _root_.Lean.Doc.Parser.Block.codeblock.expand : BlockExpander
  | .codeblock v => Incremental.withNarrowedReuse codeBlockOpeningLine v.stx do
    let some nameStx := v.name?
      | return ← ``(Block.code $(quote v.getVersoCodeBlock))
    let args ← parseArgs v.args
    let (resolvedName, exp) ← registeredExtensionExpanders
      "code block" "@[code_block]" registeredCodeBlockNames codeBlockExpandersFor
      isCodeBlockExpanderTargetType nameStx
    extensionResult .block "Code block" nameStx resolvedName exp fun e => e args v.content
  | _ =>
    throwUnsupportedSyntax

/--
Elaborates a directive, also one that parse error recovery left partial.

A directive with a name runs its expander on its complete arguments, and a directive without a name
elaborates its blocks in order.
-/
@[block_expander Lean.Doc.Parser.Block.directive, incremental]
public meta def _root_.Lean.Doc.Parser.Block.directive.expand : BlockExpander
  | .directive v => do
    let some view := PartialDirectiveView.of v.stx | throwUnsupportedSyntax
    match view.openingLine with
    | .named name args =>
      let args ← parseArgs args (completeOnly := true)
      let (resolvedName, exp) ← registeredExtensionExpanders
        "directive" "@[directive]" registeredDirectiveNames
        directiveExpandersFor isDirectiveExpanderTargetType name
      withTheReader DocElabContext ({ · with directive? := some v.stx }) <|
        extensionResult .block "Directive" name resolvedName exp fun e => e args view.content
    | .nameMissing =>
      let genre := (← readThe DocElabContext).genreSyntax
      ``(Block.concat (genre := $(⟨genre⟩)) $(← Incremental.elabChildren view.content))
  | _ =>
    throwUnsupportedSyntax
