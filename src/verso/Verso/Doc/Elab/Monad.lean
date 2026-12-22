/-
Copyright (c) 2023-2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Std.Data.HashMap
import Std.Data.HashSet

import Lean.Compiler.IR.CompilerM
import Lean.Elab.DeclUtil
import Lean.Meta.Reduce
import Lean.DocString.Syntax
public import Lean.DocString.View
import Lean.DocString

import SubVerso.Highlighting
import Verso.Code.Highlighted
import Verso.Doc
import Verso.EnvExtension
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab.InlineString
meta import Verso.Doc.Elab.InlineString
public import Verso.Doc.Elab.Basic
public import Verso.Doc.Elab.CallbackM
public import Verso.Doc.Elab.Chunks
import Verso.Doc.Elab.ExpanderAttribute
public import Verso.Doc.Name
import Verso.Doc.DocName
import Verso.Doc.SemanticTokens.EmbeddedSyntax

set_option doc.verso true

namespace Verso.Doc.Elab

open Lean
open Lean.Elab
open Lean.Doc (BlockView BoldView CodeView EmphView FootnoteView HeaderView ImageView InlineView
  LinebreakView LinkView MathView RoleView TextView VersoBlock VersoCodeBlock VersoInline
  VersoRefName)
open Lean.Doc.Parser
open Std (HashMap HashSet)
open Verso.ArgParse (FromArgs SigDoc)

initialize registerTraceClass `Elab.Verso
initialize registerTraceClass `Elab.Verso.part
initialize registerTraceClass `Elab.Verso.block


-- For use in IDE features and previews and such.
-- `inline_to_string` takes its key literally rather than resolving it, so these names are
-- written in full.
@[inline_to_string Lean.Doc.Parser.Inline.text]
public meta def _root_.Lean.Doc.Parser.Inline.text.inline_to_string : InlineToString
  | _, stx => TextView.of ⟨stx⟩ |>.map (·.getVersoText)

@[inline_to_string Lean.Doc.Parser.Inline.linebreak]
public meta def _root_.Lean.Doc.Parser.Inline.linebreak.inline_to_string : InlineToString
  | _, stx => LinebreakView.of ⟨stx⟩ |>.map fun _ => " "

@[inline_to_string Lean.Doc.Parser.Inline.emph]
public meta def _root_.Lean.Doc.Parser.Inline.emph.inline_to_string : InlineToString
  | env, stx => EmphView.of ⟨stx⟩ |>.map fun v =>
    String.intercalate " " (v.content.toList.map (inlineToString env ·.raw))

@[inline_to_string Lean.Doc.Parser.Inline.bold]
public meta def _root_.Lean.Doc.Parser.Inline.bold.inline_to_string : InlineToString
  | env, stx => BoldView.of ⟨stx⟩ |>.map fun v =>
    String.intercalate " " (v.content.toList.map (inlineToString env ·.raw))

@[inline_to_string Lean.Doc.Parser.Inline.code]
public meta def _root_.Lean.Doc.Parser.Inline.code.inline_to_string : InlineToString
  | _, stx => CodeView.of ⟨stx⟩ |>.map (·.getVersoCode)

@[inline_to_string Lean.Doc.Parser.Inline.inline_math]
public meta def _root_.Lean.Doc.Parser.Inline.inline_math.inline_to_string : InlineToString
  | _, stx => MathView.of ⟨stx⟩ |>.map (·.getVersoCode)

@[inline_to_string Lean.Doc.Parser.Inline.display_math]
public meta def _root_.Lean.Doc.Parser.Inline.display_math.inline_to_string : InlineToString
  | _, stx => MathView.of ⟨stx⟩ |>.map (·.getVersoCode)

@[inline_to_string Lean.Doc.Parser.Inline.link]
public meta def _root_.Lean.Doc.Parser.Inline.link.inline_to_string : InlineToString
  | env, stx => LinkView.of ⟨stx⟩ |>.map fun v =>
    String.intercalate " " (v.content.toList.map (inlineToString env ·.raw))

@[inline_to_string Lean.Doc.Parser.Inline.image]
public meta def _root_.Lean.Doc.Parser.Inline.image.inline_to_string : InlineToString
  | _, stx => ImageView.of ⟨stx⟩ |>.map fun _ => ""

@[inline_to_string Lean.Doc.Parser.Inline.footnote]
public meta def _root_.Lean.Doc.Parser.Inline.footnote.inline_to_string : InlineToString
  | _, stx => FootnoteView.of ⟨stx⟩ |>.map fun _ => ""

@[inline_to_string Lean.Doc.Parser.Inline.role]
public meta def _root_.Lean.Doc.Parser.Inline.role.inline_to_string : InlineToString
  | env, stx => RoleView.of ⟨stx⟩ |>.map fun v =>
    String.join (v.content.toList.map (inlineToString env ·.raw))

@[inline_to_string null]
public meta def nullInline_to_string : InlineToString
  | env, .node _ _ contents =>
    return String.join <| contents.toList.map (inlineToString env)
  | _, _ => none

@[inline_to_string Lean.Parser.Term.app]
public meta def app_to_string : InlineToString := fun (env : Environment) => fun
  | `(Verso.Doc.Inline.text $s:str) =>
    return s.getString
  | `(Verso.Doc.Inline.concat #[$xs,*]) =>
    return String.join <| (xs : Array _).toList.map (inlineToString env)
  | _ => none

public def inlinesToString (env : Environment) (inlines : Array Syntax)  : String :=
  String.intercalate " " (inlines.map (inlineToString env) |>.filter (!·.isEmpty)).toList

public def inlineSyntaxToString (env : Environment) (inlines : Syntax) : String :=
    if let `<low| ~(.node _ _ args)> := inlines then
      inlinesToString env args
    else
      "<missing>"

public def headerStxToString (env : Environment) (headerStx : Syntax) : String :=
  match HeaderView.of ⟨headerStx⟩ with
  | some v => inlinesToString env (v.content.map (·.raw))
  | none => "<missing>"

/--
Specifies the elaboration behavior of inline references in Verso.
-/
public inductive RefsAllowed : Type where
  /--
  A footnote ref like `[^note]` or a link ref like {lit}`[wikipedia]` are treated as an error if the
  current {lit}`PartElabM` state does not contain a definition for the ref.
  -/
  | onlyIfDefined
  /--
  Undefined link and footnote references in inline text are permitted with no warning.
  -/
  | always
deriving Inhabited, BEq

public structure DocElabContext where
  genreSyntax : Syntax
  genre : Expr


  /-- Whether references to undefined (not-yet-defined) footnotes and links are permitted. -/
  refsAllowed : RefsAllowed

  /--
  The docReconstructionPlaceholder provides a free variable during Verso document elaboration. This
  syntax object cannot be successfully elaborated to a term until closed as a function
  {lit}`` `(fun $docReconstructionPlaceholder => $termContainingFreeVariable) ``.
  -/
  docReconstructionPlaceholder : Option Ident

  /--
  The root name used for the document and its generated block definitions.
  -/
  docConstName : Name

  /--
  {open DocElabContext}

  The name of the declaration under which elaboration runs, which is used as a source of auxiliary
  definition names.

  While a top-level block is elaborated, it is the block definition name of that block, and
  otherwise it is {name}`docConstName`. The names of the block definitions created while a top-level
  block is elaborated are also assigned based on it.
  -/
  declName : Name := docConstName

  /--
  The snapshot bundle for the children of the block that is being elaborated, in the language
  server.

  {lit}`Incremental.elabChildrenByPriority` reports the children through the bundle and reuses the
  children of its old snapshot. {lit}`elabBlock` gives the bundle only to the block's expanders that
  have the attribute {lit}`incremental`.
  -/
  snap? : Option (Language.SnapshotBundle Language.DynamicSnapshot) := none

  /--
  The declaration name of the candidate that is running, or {lean}`none` outside of any candidate.

  The _candidates_ of a block, directive or code block are its expanders, which are tried in order
  until one doesn't reject it. Only the candidate that ran a block's children reuses them.
  -/
  candidate? : Option Name := none

  /--
  The syntax of the directive whose expanders are running. The children of an incremental directive
  don't have access to it so they can't break incrementality by observing siblings.
  -/
  directive? : Option Syntax := none

  /--
  Whether an enclosing directive discards the changes to the environment that the blocks being
  elaborated make, as {lit}`Incremental.elabChildrenThen` describes. Only children that ran with
  the same value are reused.
  -/
  withoutModifyingEnv : Bool := false

  /--
  Whether the syntax that is being elaborated ends at a parse error.

  The recovered syntax of a top-level block is the blocks that its parser finished before a parse
  error, each one a piece. Its last piece ends at the parse error, and within that piece, so does
  the last child of each block, as {lit}`Incremental.childErrorSettings` decides.
  -/
  inParseErrorRecovery : Bool := false

  /--
  The prefix of the names of the chunks of the children of the blocks being elaborated. When it is
  anonymous, the children don't have chunks.
  -/
  childDefinitionPrefix : Name := .anonymous

  /--
  The variables bound by {lit}`let` around the blocks being elaborated that their children's terms
  may refer to, besides the document reconstruction placeholder.
  -/
  childLetVariables : Array Ident := #[]
deriving Inhabited

/--
Elaborates the genre {name}`genreSyntax` and creates the context for elaborating the document whose
constant name is {name}`docConstName`.
-/
public def DocElabContext.fromGenreTerm (genreSyntax : Term) (docConstName : Name) :
    TermElabM DocElabContext := do
  let genre ← Term.elabTerm genreSyntax (some (.const ``Doc.Genre []))
  return {
    genreSyntax, genre, refsAllowed := .always,
    docReconstructionPlaceholder := some <| mkIdent (← mkFreshUserName `docReconst),
    docConstName
  }

public structure DocElabM.State where
  /--
  The uses of each link label. States that are saved at different points of the document share the
  uses that they have in common.
  -/
  linkRefs : PersistentHashMap String DocUses := {}
  /--
  The uses of each footnote label. States that are saved at different points of the document share
  the uses that they have in common.
  -/
  footnoteRefs : PersistentHashMap String DocUses := {}
  /--
  The uses of link definitions that give the paths of images that are files in the project. States
  that are saved at different points of the document share the uses that they have in common.
  -/
  imageRefs : PersistentHashMap String DocUses := {}

  /--
  Retains a more efficient representation of document-wide information about highlighted code.
  (Used only by the {lit}`Manual` genre at present.)
  -/
  highlightDeduplicationTable : Option SubVerso.Highlighting.Exporting := .none
  /--
  The delayed highlights: highlighted code that the document refers to by a generated name. Each
  one's code is added to the deduplication table when the document is finished, also when it was
  already computed when it was added.
  -/
  delayedHighlights : PersistentArray (Name × Task SubVerso.Highlighting.Highlighted) := {}
  /--
  The generator of the names of delayed highlights. Its names are under the declaration name of the
  top-level block that is being elaborated, and under the document's constant name outside of
  top-level blocks.
  -/
  delayedHighlightNames : DeclNameGenerator := {}
  /--
  The number of times that the elaboration of a block's children has started in the extent of
  {lit}`delayedHighlightNames`. The counter is used to disambiguate saved highlighted code when a
  block's children are elaborated as more than one array, as for two block quotes in a directive.
  -/
  delayedHighlightChildSequences : Nat := 0
deriving Inhabited

/--
The initial state for elaborating the document whose constant name is {name}`docConstName`, with a
deduplication table for highlighted code.
-/
public def DocElabM.State.init (docConstName : Name) : DocElabM.State where
  highlightDeduplicationTable := some {}
  delayedHighlightNames := .ofPrefix docConstName

public structure PartElabM.State where
  partContext : PartContext
  /--
  The link definitions, by label. States that are saved at different points of the document share
  the definitions that they have in common.
  -/
  linkDefs : PersistentHashMap String (DocDef String) := {}
  /--
  The footnote definitions, by label. The value of each is a term that denotes the footnote's
  contents as a function from the document reconstruction data to inlines.
  -/
  footnoteDefs : PersistentHashMap String (DocDef Term) := {}
  /-- The footnote uses in each footnote's contents, by the footnote's label. -/
  footnoteUses : PersistentHashMap String (Array (String × Syntax)) := {}
  /--
  The block index counter, which is the index of the next block definition name that extends the
  current parent name.

  The names of block definitions are assigned based on the order of elaboration rather than the
  structure of either the source document or the final document.

  While a top-level block is elaborated, the parent name is the block's definition name. The counter
  starts at 0 for the block, and its value from before the block is restored afterwards.
  -/
  nextBlockIndex : Nat := 0
  /--
  Whether the top-level block being elaborated contains {lean}`Syntax.missing`, which marks a block
  with a parse error. Such a block is partial syntax. In a child of a block, it says whether the
  child contains {lean}`Syntax.missing`, and in the term of a description list item, whether the
  term contains it.
  -/
  blockHasMissing : Bool := false
  /--
  The names of the block definitions that each compiled chunk of consecutive top-level blocks
  contains, in order, by the chunk's name.
  -/
  blockChunks : NameMap (Array Name) := {}
deriving Inhabited

public def PartElabM.State.init (rangeSyntax : Syntax) (selectionSyntax : Syntax) (expandedTitle : Option (String × Array (TSyntax `term)) := none) : PartElabM.State where
  partContext := {rangeSyntax, selectionSyntax, expandedTitle, metadata := none, blocks := {}, priorParts := {}, parents := #[]}

/--
Top-level document elaboration monad. Can modify both DocElabM.State and PartElabM.State
-/
@[expose]
public def PartElabM (α : Type) : Type := ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)) α

public def PartElabM.run (ctx : DocElabContext) (st : DocElabM.State) (st' : PartElabM.State) (act : PartElabM α) : TermElabM (α × DocElabM.State × PartElabM.State) := do
  let ((res, st), st') ← EmbeddedLeanSyntax.collect <| act ctx st st'
  pure (res, st, st')

public instance : Alternative PartElabM := inferInstanceAs <| Alternative (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadRef PartElabM := inferInstanceAs <| MonadRef (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadAlwaysExcept Exception PartElabM := inferInstanceAs <| MonadAlwaysExcept Exception (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : AddErrorMessageContext PartElabM := inferInstanceAs <| AddErrorMessageContext (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadQuotation PartElabM := inferInstanceAs <| MonadQuotation (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : Monad PartElabM := inferInstanceAs <| Monad (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadLift TermElabM PartElabM where
  monadLift act := private fun ctx st st' => do return ((← Term.withDeclName ctx.declName act, st), st')

public instance : MonadExceptOf Exception PartElabM := inferInstanceAs <| MonadExceptOf Exception (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadStateOf DocElabM.State PartElabM := inferInstanceAs <| MonadStateOf DocElabM.State (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance instMonadStatePartElabM : MonadStateOf PartElabM.State PartElabM := inferInstanceAs <| MonadStateOf PartElabM.State (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadFinally PartElabM := inferInstanceAs <| MonadFinally (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadWithReaderOf Core.Context PartElabM := inferInstanceAs <| MonadWithReaderOf Core.Context (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance instMonadReaderOfPartElabM : MonadWithReaderOf Term.Context PartElabM := inferInstanceAs <| MonadWithReaderOf Term.Context (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadWithReaderOf DocElabContext PartElabM := inferInstanceAs <| MonadWithReaderOf DocElabContext (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadReaderOf DocElabContext PartElabM := inferInstanceAs <| MonadReaderOf DocElabContext (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public instance : MonadWithOptions PartElabM := inferInstanceAs <| MonadWithOptions (ReaderT DocElabContext (StateT DocElabM.State (StateT PartElabM.State TermElabM)))

public def PartElabM.withFileMap (fileMap : FileMap) (act : PartElabM α) : PartElabM α :=
  fun ρ ρ' σ ctxt σ' mctxt rw cctxt => act ρ ρ' σ ctxt σ' mctxt rw {cctxt with fileMap := fileMap}

public def withRefsAllowed [MonadWithReaderOf DocElabContext m] [Monad m] (b : RefsAllowed) : m a → m a :=
  withTheReader DocElabContext ({ · with refsAllowed := b})

/--
Text elaboration monad.

This monad can produce content, but it can't modify the structure of the surrounding document. It
can observe this structure, however.

This means it can modify the {lean}`DocElabM.State`, but it can only read from the
{lean}`PartElabM.State`.
-/
@[expose]
public def DocElabM (α : Type) : Type := ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)) α

public def DocElabM.run (ctx : DocElabContext) (st : DocElabM.State) (st' : PartElabM.State) (act : DocElabM α) : TermElabM (α × DocElabM.State) := do
  EmbeddedLeanSyntax.collect <| StateT.run (act ctx st') st

public instance : Inhabited (DocElabM α) := ⟨fun _ _ _ => default⟩

public instance : AddErrorMessageContext DocElabM := inferInstanceAs <| AddErrorMessageContext (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance [MonadWithReaderOf ρ TermElabM] : MonadWithReaderOf ρ DocElabM :=
  inferInstanceAs <| MonadWithReaderOf ρ (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadLift TermElabM DocElabM where
  monadLift act := fun ctx _ st' => do return (← Term.withDeclName ctx.declName act, st')

public instance : MonadLift IO DocElabM where
  monadLift act := fun _ _ st' => do return (← act, st')

public instance : Alternative DocElabM := inferInstanceAs <| Alternative (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadRef DocElabM := inferInstanceAs <| MonadRef (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadQuotation DocElabM := inferInstanceAs <| MonadQuotation (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : Monad DocElabM := inferInstanceAs <| Monad (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadControl TermElabM DocElabM :=
  let ⟨stM, liftWith, restoreM⟩ := (inferInstance : MonadControlT TermElabM (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM))))
  {stM, liftWith, restoreM := (· >>= restoreM)}

public instance : MonadExceptOf Exception DocElabM := inferInstanceAs <| MonadExceptOf Exception (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadAlwaysExcept Exception DocElabM := inferInstanceAs <| MonadAlwaysExcept Exception (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadReaderOf PartElabM.State DocElabM := inferInstanceAs <| MonadReaderOf PartElabM.State (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadStateOf DocElabM.State DocElabM := inferInstanceAs <| MonadStateOf DocElabM.State (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadFinally DocElabM := inferInstanceAs <| MonadFinally (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadInfoTree DocElabM := inferInstanceAs <| MonadInfoTree (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadEnv DocElabM := inferInstanceAs <| MonadEnv (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadFileMap DocElabM := inferInstanceAs <| MonadFileMap (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadOptions DocElabM := inferInstanceAs <| MonadOptions (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadWithOptions DocElabM := inferInstanceAs <| MonadWithOptions (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadWithReaderOf Core.Context DocElabM := inferInstanceAs <| MonadWithReaderOf Core.Context (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance instMonadWithReaderOfDocElabM : MonadWithReaderOf Term.Context DocElabM := inferInstanceAs <| MonadWithReaderOf Term.Context (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadReaderOf DocElabContext DocElabM := inferInstanceAs <| MonadReaderOf DocElabContext (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadWithReaderOf DocElabContext DocElabM := inferInstanceAs <| MonadWithReaderOf DocElabContext (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance instMonadReaderOfDocElabM : MonadReaderOf PartElabM.State DocElabM := inferInstanceAs <| MonadReaderOf PartElabM.State (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public instance : MonadWithReaderOf PartElabM.State DocElabM := inferInstanceAs <| MonadWithReaderOf PartElabM.State (ReaderT DocElabContext (ReaderT PartElabM.State (StateT DocElabM.State TermElabM)))

public def DocElabM.withFileMap (fileMap : FileMap) (act : DocElabM α) : DocElabM α :=
  fun ρ ρ' σ ctxt σ' mctxt rw cctxt => act ρ ρ' σ ctxt σ' mctxt rw {cctxt with fileMap := fileMap}

public instance : MonadRecDepth DocElabM where
  withRecDepth n act := fun ρ st st' => MonadRecDepth.withRecDepth n (act ρ st st')
  getRecDepth := fun _ _ st' => do return (← MonadRecDepth.getRecDepth, st')
  getMaxRecDepth := fun _ _ st' => do return (← MonadRecDepth.getMaxRecDepth, st')

public def PartElabM.liftDocElabM (act : DocElabM α) : PartElabM α := do
  let (out, stDoc) ← act.run (← readThe DocElabContext) (← getThe DocElabM.State) (← getThe PartElabM.State)
  modifyThe DocElabM.State (fun _ => stDoc)
  pure out

public instance : MonadLift DocElabM PartElabM := ⟨PartElabM.liftDocElabM⟩

/--
The value of {name}`t` once it is finished, or {name}`none` when {name}`stop` is resolved first.
-/
public def waitUnlessResolved (stop : IO.Promise Unit) (t : Task α) : BaseIO (Option α) := do
  unless (← stop.isResolved) || (← IO.hasFinished t) do
    -- Unlike `IO.waitAny`, `IO.wait` lets the task manager run other tasks meanwhile.
    let either : IO.Promise Unit ← IO.Promise.new
    discard <| BaseIO.mapTask (sync := true) (fun _ => either.resolve ()) t
    discard <| BaseIO.mapTask (sync := true) (fun _ => either.resolve ()) stop.result?
    discard <| IO.wait either.result?
  if ← IO.hasFinished t then return some t.get
  return none

/--
The value of {name}`t` once it is finished. When the context's cancellation token is set first, the
function throws the interrupt exception.
-/
public def waitUnlessCancelled (t : Task α) : CoreM α := do
  let some tk := (← read).cancelTk? | IO.wait t
  if ← IO.hasFinished t then return t.get
  let cancelled ← IO.Promise.new
  tk.onSet (cancelled.resolve ())
  let some a ← waitUnlessResolved cancelled t | throwInterruptException
  return a

/--
The state of {name}`DocElabM` together with the state of the term elaboration in which it runs.
-/
public structure DocElabM.SavedState where
  /--
  The state of the term elaboration, with the number of heartbeats used by the elaboration that led
  to it.
  -/
  term : Term.SavedState
  doc : DocElabM.State

/--
Saves the state, with the message log and without the info trees, traces and snapshot tasks of the
term elaboration.

{name}`passedHeartbeats` is the number of heartbeats used by the elaboration that led to the state.
-/
public def DocElabM.saveState (passedHeartbeats : Nat) : DocElabM DocElabM.SavedState := do
  let core ← getThe Core.State
  return {
    term := {
      «meta» := {
        core := {
          toState := { core with infoState := {}, traceState := {}, snapshotTasks := #[] }
          passedHeartbeats }
        «meta» := ← getThe Meta.State }
      «elab» := ← getThe Term.State }
    doc := ← getThe DocElabM.State }

/--
Restores the state {name}`s` and adds its heartbeats to the current heartbeats, as
{name}`Core.withRestoreOrSaveFull` does.

The message log is restored. The info state, traces, snapshot tasks and recorded dependencies of
the term elaboration keep their current values.
-/
public def DocElabM.SavedState.restore (s : DocElabM.SavedState) : DocElabM Unit := do
  let core := s.term.«meta».core
  modifyThe Core.State fun cur => { core.toState with
    infoState := cur.infoState, traceState := cur.traceState,
    snapshotTasks := cur.snapshotTasks, recordedDeps := cur.recordedDeps }
  set s.term.«meta».«meta»
  set s.term.«elab»
  set s.doc
  IO.addHeartbeats core.passedHeartbeats

/--
Adds the highlighted code that {name}`highlighted` computes as a delayed highlight, and returns its
name, which differs from the names of the document's other delayed highlights. When the document is
finished, it waits for the code, as {name}`waitUnlessCancelled` does, and adds it to the
deduplication table.

The name depends only on where the code is in the document's structure. It is the same in every
elaboration of the same text, also after an edit that reuses earlier blocks or children.
-/
public def addDelayedHighlight (highlighted : Task SubVerso.Highlighting.Highlighted) :
    DocElabM Name := do
  let names := (← getThe DocElabM.State).delayedHighlightNames
  -- Names of delayed highlights aren't declarations, so they aren't private names in a module.
  let (name, names) := names.mkUniqueName ((← getEnv).setExporting true) `highlight
  modifyThe DocElabM.State fun s => { s with
    delayedHighlightNames := names.next
    delayedHighlights := s.delayedHighlights.push (name, highlighted) }
  return name

/--
Produces the syntax of an expression that denotes the highlighted code that {name}`hls` computes.

The expression may refer to the document reconstruction data, so it belongs in a block or inline of
the document that is being elaborated. In a document with a table of highlighted code, the code is
added as a delayed highlight with {name}`addDelayedHighlight`, and this function doesn't wait for
{name}`hls`. Otherwise, it waits for {name}`hls` as {name}`waitUnlessCancelled` does.
-/
public def quoteDelayedHighlight (hls : Task SubVerso.Highlighting.Highlighted) :
    DocElabM Term := do
  match (← readThe DocElabContext).docReconstructionPlaceholder,
      (← getThe DocElabM.State).highlightDeduplicationTable with
    | some placeholder, some _ =>
      let name ← addDelayedHighlight hls
      ``(reconstructDelayedHighlight $placeholder $(quote name))
    | _, _ =>
      let repr := SubVerso.Highlighting.hlToExport (← waitUnlessCancelled hls)
      ``(SubVerso.Highlighting.hlFromExport! $(quote repr))

/--
Marks that the elaboration of an array of a block's children starts, and returns how many such
elaborations started before it in the extent of {lit}`delayedHighlightNames`.
-/
public def nextChildSequence : DocElabM Nat := do
  let sequence := (← getThe DocElabM.State).delayedHighlightChildSequences
  modifyThe DocElabM.State fun s => { s with delayedHighlightChildSequences := sequence + 1 }
  return sequence

/--
Runs {name}`act`, the elaboration of the child at {name}`place` in the child sequence
{name}`sequence` (one elaboration of an array of a block's children), with names of delayed
highlights of its own.

The names depend on the child sequence, on the child's place and on the names of the block. The
block's names are unchanged after the child.
-/
public def withChildDelayedHighlightNames (sequence place : Nat) (act : DocElabM α) :
    DocElabM α := do
  let s ← getThe DocElabM.State
  let (names, sequences) := (s.delayedHighlightNames, s.delayedHighlightChildSequences)
  modifyThe DocElabM.State fun s => { s with
    delayedHighlightNames := {
      namePrefix := names.namePrefix
      parentIdxs := (place + 1) :: (sequence + 1) :: names.parentIdxs }
    delayedHighlightChildSequences := 0 }
  try act
  finally
    modifyThe DocElabM.State fun s => { s with
      delayedHighlightNames := names, delayedHighlightChildSequences := sequences }

public def PartElabM.State.currentLevel (state : PartElabM.State) : Nat := state.partContext.level

public def PartElabM.currentLevel : PartElabM Nat := do return (← getThe State).currentLevel

public def PartElabM.setTitle (titlePreview : String) (titleInlines : Array (TSyntax `term)) : PartElabM Unit := modifyThe State fun st =>
  {st with partContext.expandedTitle := some (titlePreview, titleInlines)}

public partial def PartElabM.closePartsUntil (outer : Nat) (endPos : String.Pos.Raw) : PartElabM Unit := do
  let level ← currentLevel
  if outer ≤ level then
    match (← getThe PartElabM.State).partContext.close endPos with
    | some ctxt' =>
      modifyThe PartElabM.State fun st => {st with partContext := ctxt'}
      if outer < level then
        closePartsUntil outer endPos
    | none => pure ()

/--
The block definition name that consists of {name}`parent`, {lit}`block` and the index {name}`i`. The
parent name {name}`parent` is a document's constant name or a block definition name.
-/
public def blockDefinitionName (parent : Name) (i : Nat) : Name :=
  (parent ++ `block).num i

/-- Increments the block index counter and returns its value before the increment. -/
def PartElabM.incrementBlockIndex : PartElabM Nat := do
  let index := (← getThe State).nextBlockIndex
  modifyThe State ({ · with nextBlockIndex := index + 1 })
  return index

/--
Increments the block index counter and returns the block definition name with the index before the
increment.

The name is the document's constant name followed by {lit}`block` and the index. The index is a
number component, which can't be written in source. This function should be called outside the
elaboration of top-level blocks, where the parent name is the document's constant name.

Contexts in which the document's constant name is anonymous have no block definition names, because
the block definitions of two such documents would collide. Asking for one is an error.
-/
public def PartElabM.nextBlockDefinitionName : PartElabM Name := do
  let docConstName := (← read).docConstName
  if docConstName.isAnonymous then
    throwError "The document has no constant name, so its blocks' definitions can't be created. \
      Give its `DocElabContext` a `docConstName`."
  return blockDefinitionName docConstName (← incrementBlockIndex)

open Chunks in
/--
Elaborates {name}`value` against the type {name}`typeSyntax`, and adds it to the environment as the
compiled definition {name}`name`. Returns whether the definition was added.

When {name}`skipIfErrors` is {lean}`true`, a value with elaboration errors is not added.

The term is elaborated with {name}`name` as its declaration name, so the names of auxiliary
definitions are assigned based on the definition's name. An error without a position of its own is
reported at {name}`value`. It is an error for {name}`value` to refer to local variables. The
definition has the reducibility hint that Lean gives an ordinary {lit}`def`.

Large arrays in the value are moved into chunks, as {name}`chunkLargeArrays` describes, with the
thresholds {name}`chunkThreshold` and {name}`bodyThreshold`.
-/
public def compileDefinition (typeSyntax : Term) (name : Name) (value : Term)
    (skipIfErrors := false) (bodyThreshold := chunkThreshold) : TermElabM Bool :=
  Term.withDeclName name <| withRef value <| withCurrHeartbeats do
    let mut type ← Term.elabType typeSyntax
    let mut valueExpr ← Term.elabTerm value (some type)

    -- Wrap auto-bound implicits and global variables (this is possibly overly defensive)
    type ← Meta.mkForallFVars (← Term.addAutoBoundImplicits #[] none) type

    -- Replace any universe metavariables with universe variables; report errors
    type ← Term.levelMVarToParam type
    match sortDeclLevelParams [] [] (collectLevelParams {} type |>.params) with
    | Except.error msg      => throwErrorAt value msg
    | Except.ok levelParams =>
      Term.synthesizeSyntheticMVarsNoPostponing
      type ← instantiateMVars type
      valueExpr ← Term.ensureHasType (some type) (← instantiateMVars valueExpr)
      valueExpr ← instantiateMVars valueExpr
      -- A hole in the type is filled by the value's type.
      type ← instantiateMVars type
      if skipIfErrors && valueExpr.hasSyntheticSorry then return false
      let fvars := (collectFVars {} valueExpr).fvarIds
      unless fvars.isEmpty do
        let refs := MessageData.joinSep (fvars.map (m!"`{mkFVar ·}`")).toList ", "
        throwError m!"Can't refer to a local variable here (reference to {refs})."
      valueExpr ← chunkLargeArrays isContentType chunkThreshold name valueExpr
        (bodyThreshold := bodyThreshold)
      let decl := Declaration.defnDecl {
        name,
        levelParams,
        type,
        value := valueExpr,
        hints := .regular (getMaxHeight (← getEnv) valueExpr + 1),
        safety := .safe
      }

      -- This is possibly overly defensive (or ineffectual)
      Term.ensureNoUnassignedMVars decl
      withOptions (·.setBool `compiler.extract_closed false) <| addAndCompile decl
      return true

/--
Elaborates {name}`block`, a term of type {lit}`DocReconstruction g → Block g` for the genre
{name}`genreSyntax`, and adds it to the environment as the compiled definition {name}`name`, as
{name}`compileDefinition` does.
-/
def compileBlock (genreSyntax : Term) (name : Name) (block : Term) : TermElabM Unit :=
  withRef block do
    let type ← ``(DocReconstruction $genreSyntax → Doc.Block $genreSyntax)
    discard <| compileDefinition type name block

/--
Returns the name of the next definition created for the document's blocks or for the contents of
its footnotes.

The name is assigned based on the context's {name}`DocElabContext.declName`. If the document's
constant name is a proper prefix of the declaration name, the declaration name is the parent name.
In that case, the name is the declaration name while the environment doesn't contain it yet. Once
the environment contains it, the block index counter is incremented, and the name is the block
definition name that consists of the parent name, {lit}`block` and the counter's value before the
increment. In all other cases, the name comes from {name}`PartElabM.nextBlockDefinitionName`.
-/
def PartElabM.nextDefinitionName : PartElabM Name := do
  let ctx ← read
  if ctx.declName == ctx.docConstName || !ctx.docConstName.isPrefixOf ctx.declName then
    nextBlockDefinitionName
  else if !(← getEnv).contains ctx.declName then pure ctx.declName
  else pure (blockDefinitionName ctx.declName (← incrementBlockIndex))

/-- The number of blocks, or of chunks of one level, that a chunk of a part's blocks contains. -/
def blockChunkSize : Nat := 64

/--
The name of the block definition that {name}`block` refers to, when {name}`block` applies a
constant to the document reconstruction placeholder {name}`placeholder`.
-/
def blockDefinitionName? (placeholder : Ident) (block : Term) : Option Name :=
  match block with
  | `($f:ident $x:ident) =>
    if x.getId == placeholder.getId then some f.getId.eraseMacroScopes else none
  | _ => none

/--
The name of the chunk of level {name}`level` of the blocks that start with the block definition
{name}`first`.

A chunk of level 0 contains 64 blocks. A chunk of a higher level contains 64 chunks of the level
below.
-/
def blockChunkName (first : Name) (level : Nat) : Name :=
  (first ++ `blocks).num level

/--
Whether the chunk {name}`name` was compiled with the block definitions {name}`members`, in this
order, as {name}`chunks` records.
-/
def isBlockChunkOf (env : Environment) (chunks : NameMap (Array Name)) (name : Name)
    (members : Array Name) : Bool :=
  env.contains name && chunks.find? name == some members

/--
Compiles the chunks of the current part's blocks that its last block completes, and records the
block definitions that each of them contains. The document's constant refers to these chunks in
place of their blocks when the part has those blocks there, in the same order.

The last block completes a chunk of level 0 when the part's number of blocks is a multiple of
64, one of level 1 when the number is a multiple of 64 times 64, and so on. A chunk contains only
blocks that apply a block definition to the document reconstruction placeholder. A chunk whose name
the environment has already isn't compiled again.
-/
def PartElabM.compileBlockChunks : PartElabM Unit := do
  let ctx ← read
  let .some placeholder := ctx.docReconstructionPlaceholder
    | throwError "No doc reconstruction placeholder available"
  let genre : Term := ⟨ctx.genreSyntax⟩
  let blocks := (← getThe State).partContext.blocks
  let mut size := blockChunkSize
  let mut level := 0
  while blocks.size % size == 0 do
    let chunk := blocks.foldl (·.push ·) #[] (blocks.size - size)
    let some members := chunk.mapM (blockDefinitionName? placeholder) | return
    let name := blockChunkName members[0]! level
    if (← getEnv).contains name then return
    let value ← if level == 0 then
        ``((#[$chunk,*] : Array (Doc.Block $genre)))
      else
        let below := size / blockChunkSize
        let chunks := (← getThe State).blockChunks
        let env ← getEnv
        let mut refs := #[]
        for i in [0:blockChunkSize] do
          let lower := members.extract (i * below) ((i + 1) * below)
          let lowerName := blockChunkName lower[0]! (level - 1)
          unless isBlockChunkOf env chunks lowerName lower do return
          refs := refs.push (← ``($(mkCIdent lowerName) $placeholder))
        ``(Array.flatten (#[$refs,*] : Array (Array (Doc.Block $genre))))
    let type ← ``(DocReconstruction $genre → Array (Doc.Block $genre))
    if ← compileDefinition type name (← `(fun $placeholder => $value))
        (bodyThreshold := Chunks.definitionBodyThreshold) then
      modifyThe State fun st => { st with blockChunks := st.blockChunks.insert name members }
    size := size * blockChunkSize
    level := level + 1

/--
Creates and compiles the definition of {name}`block` as a function of {name}`param`, and adds the
block to the current part. The definition's name comes from {name}`PartElabM.nextDefinitionName`.
Then the chunks of blocks that the block completes are compiled, as
{name}`PartElabM.compileBlockChunks` describes.
-/
def PartElabM.addBlockWithParameter (param : Ident) (block : Term) : PartElabM Unit := do
  let ctx ← read
  let .some docReconstructionPlaceholder := ctx.docReconstructionPlaceholder
    | throwErrorAt block "No doc reconstruction placeholder available"
  let name ← nextDefinitionName
  compileBlock ⟨ctx.genreSyntax⟩ name (← `(fun $param => $block))

  let blockRefSyntax ← ``($(mkCIdent name) $docReconstructionPlaceholder)
  modifyThe PartElabM.State fun st =>
    { st with partContext.blocks := st.partContext.blocks.push blockRefSyntax }
  compileBlockChunks

/--
{given -show}`g : Genre`

Creates and compiles the definition of a block (syntax that denotes a {lean}`Block g`), and adds the
block to the current part.

The definition is a function from document reconstruction data to a {name}`Block`. Its name is
assigned based on the context's {name}`DocElabContext.declName` and the block index counter.
-/
public def PartElabM.addBlock (block : Term) : PartElabM Unit := do
  let .some docReconstructionPlaceholder := (← read).docReconstructionPlaceholder
    | throwErrorAt block "No doc reconstruction placeholder available"
  addBlockWithParameter docReconstructionPlaceholder block

/--
Elaborates a block with {name}`elabBlock` and adds it to the current part as {name}`addBlock` does.

The block is elaborated with the document reconstruction placeholder {lit}`docReconstInBlock`, which
becomes the parameter of the block's definition and doesn't capture an identifier in the document.
Every block uses the same placeholder, so the reused terms of a block's children refer to the
parameter after an edit of the block.

While a top-level block is elaborated, the children of its blocks are compiled in chunks, named
under the block's declaration name.
-/
public def PartElabM.elabAndAddBlock (elabBlock : PartElabM Term) : PartElabM Unit := do
  -- Lean's reserved macro scope keeps the parameter from capturing an identifier in the document.
  let placeholder :=
    mkIdent (addMacroScope (← getMainModule) `docReconstInBlock reservedMacroScope)
  let ctx ← read
  let childDefinitionPrefix :=
    if ctx.declName != ctx.docConstName && ctx.docConstName.isPrefixOf ctx.declName then
      ctx.declName
    else .anonymous
  let block ←
    withTheReader DocElabContext ({ · with
        docReconstructionPlaceholder := some placeholder, childDefinitionPrefix })
      elabBlock
  addBlockWithParameter placeholder block

public def PartElabM.addPart (finished : FinishedPart) : PartElabM Unit := modifyThe State fun st =>
  { st with partContext.priorParts := st.partContext.priorParts.push finished }

/--
The start of the document under construction. It identifies the document within its file.
-/
public def PartElabM.State.documentPos? (state : PartElabM.State) : Option String.Pos.Raw :=
  let root := state.partContext.parents[0]?.getD state.partContext.toPartFrame
  root.rangeSyntax.getPos?

/--
Records a definition or use of a link or footnote in the info tree, for editor features.
-/
def pushDocRefInfo [Monad m] [MonadInfoTree m]
    (state : PartElabM.State) (kind : DocRefKind) (labelStx : VersoRefName) (isDef : Bool) : m Unit :=
  let info : DocRefInfo :=
    { kind, label := labelStx.getVersoRefName, documentPos? := state.documentPos?, isDef }
  pushInfoLeaf <| .ofCustomInfo { stx := labelStx, value := Dynamic.mk info }

/--
Describes the location of the definition {name}`d`. The file name is included when it differs from
the current file.
-/
def describeDefLocation {α : Type} (d : DocDef α) : PartElabM MessageData := do
  let lineCol := m!"line {d.position.line}, column {d.position.column}"
  if d.fileName == (← getFileName) then
    return lineCol
  else
    return m!"{lineCol} of {d.fileName}"

/-- A definition of the label {name}`labelStx` with the value {name}`val`, in the current file. -/
def PartElabM.mkDocDef {α : Type} (labelStx : VersoRefName) (val : α) : PartElabM (DocDef α) := do
  let position := (← getFileMap).toPosition (labelStx.raw.getPos?.getD 0)
  return { labelStx, val, fileName := ← getFileName, position }

/--
Records the definition of the link whose label is {name}`labelStx`. A second definition of the same
label in one document is an error.
-/
public def PartElabM.addLinkDef (labelStx : VersoRefName) (url : String) : PartElabM Unit := do
  let label := labelStx.getVersoRefName
  match (← getThe State).linkDefs.find? label with
  | none =>
    let d ← mkDocDef labelStx url
    modifyThe State fun st => {st with linkDefs := st.linkDefs.insert label d}
    pushDocRefInfo (← getThe State) .link labelStx (isDef := true)
  | some prev =>
    throwErrorAt labelStx
      m!"Duplicate definition of link label [{label}]. It is already defined at {← describeDefLocation prev}, with the URL '{prev.val}'. This definition has the URL '{url}'."

/--
Records a use of the link whose label is {name}`labelStx`, and returns a term for its URL.
-/
public def DocElabM.addLinkRef (labelStx : VersoRefName) : DocElabM (TSyntax `term) := do
  let label := labelStx.getVersoRefName
  match (← readThe DocElabContext).refsAllowed with
    | .always => pure ()
    | .onlyIfDefined =>
      if !(← readThe PartElabM.State).linkDefs.contains label then
        throwErrorAt labelStx m!"Link reference [{label}] does not have a definition"
  let .some docReconst := (← readThe DocElabContext).docReconstructionPlaceholder
    | throwErrorAt labelStx m!"The link label [{label}] can't be used here, because this text is elaborated outside of a document"

  modifyThe State fun st =>
    {st with linkRefs := st.linkRefs.insert label ((st.linkRefs.findD label {}).add labelStx)}
  pushDocRefInfo (← readThe PartElabM.State) .link labelStx (isDef := false)
  ``(DocReconstruction.linkUrl $docReconst $(quote label))

/--
Records a use of the label in {name}`labelStx` as the source of an image that is a file in the
project. Returns a term for the file's path relative to the project root. Used only for genres with
{name}`LocalImages` instances.
-/
public def DocElabM.addImageRef (labelStx : VersoRefName) : DocElabM Term := do
  let label := labelStx.getVersoRefName
  match (← readThe DocElabContext).refsAllowed with
    | .always => pure ()
    | .onlyIfDefined =>
      if !(← readThe PartElabM.State).linkDefs.contains label then
        throwErrorAt labelStx m!"Link reference [{label}] does not have a definition"
  let .some docReconst := (← readThe DocElabContext).docReconstructionPlaceholder
    | throwErrorAt labelStx m!"The link label [{label}] can't be used here, because this text is elaborated outside of a document"
  modifyThe State fun st =>
    {st with imageRefs := st.imageRefs.insert label ((st.imageRefs.findD label {}).add labelStx)}
  pushDocRefInfo (← readThe PartElabM.State) .link labelStx (isDef := false)
  ``(DocReconstruction.imagePath $docReconst $(quote label))

/--
Whether {name}`str` starts with a URL scheme, such as {lit}`https:` or {lit}`data:`, or is a URL
without a scheme, such as {lit}`//example.org/image.png`.

A single letter before the colon is a drive letter rather than a scheme.
-/
def hasUrlScheme (str : String) : Bool :=
  str.startsWith "//" ||
  match str.splitOn ":" with
  | scheme :: _ :: _ =>
    scheme.length ≥ 2 && scheme.front.isAlpha &&
      scheme.all fun c => c.isAlphanum || c == '+' || c == '-' || c == '.'
  | _ => false

/--
Resolves an image's path {name}`path` as a file in the project.

The path is relative to the directory of {name}`sourceFile`, and the result is the file's path
relative to the project root.

The result is an error message when a URL is given instead of a path, when the file doesn't exist,
or when it is outside the project.
-/
public def resolveImageFile (sourceFile : System.FilePath) (path : String) :
    IO (Except String String) := do
  if hasUrlScheme path then
    return .error s!"The image `{path}` is a URL, but images in this genre are files in the \
      project. Download the image, and give its path relative to this file."
  let file := (sourceFile.parent.getD ".") / path
  unless ← file.pathExists do
    let cwd := (← IO.currentDir).toString ++ System.FilePath.pathSeparator.toString
    let shown := if file.toString.startsWith cwd then (file.toString.drop cwd.length).toString
      else file.toString
    return .error s!"The image file `{path}` doesn't exist. Its path is relative to the file that \
      contains it, so it refers to `{shown}`."
  let abs ← IO.FS.realPath file
  let root ← IO.FS.realPath "."
  let rootPrefix := root.toString ++ System.FilePath.pathSeparator.toString
  if abs.toString.startsWith rootPrefix then
    let rel : System.FilePath := (abs.toString.drop rootPrefix.length).toString
    return .ok ("/".intercalate rel.components)
  else
    return .error s!"The image file `{path}` is outside the project, in `{abs}`. Move it into the \
      project, which is `{root}`."

/--
Elaborates a footnote's contents {name}`content` and reports their errors. Returns a term that
denotes the contents as a function from the document reconstruction data to inlines.
-/
def PartElabM.elabFootnoteContents (content : Array (TSyntax `term)) : PartElabM Term := do
  let ctx ← readThe DocElabContext
  let .some docReconst := ctx.docReconstructionPlaceholder
    | throwError "No doc reconstruction placeholder available"
  let genre : Term := ⟨ctx.genreSyntax⟩
  let stx ←
    ``(fun ($docReconst : DocReconstruction $genre) => (#[$content,*] : Array (Doc.Inline $genre)))
  let empty ← ``(fun (_ : DocReconstruction $genre) => (#[] : Array (Doc.Inline $genre)))
  let orEmpty (act : TermElabM Term) : TermElabM Term := do
    try act
    catch ex =>
      logException ex
      return empty
  if ctx.docConstName.isAnonymous then
    withEnableInfoTree false <| orEmpty do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      return if (← instantiateMVars e).hasSyntheticSorry then empty else stx
  else
    let name ← nextDefinitionName
    let type ← ``(DocReconstruction $genre → Array (Doc.Inline $genre))
    orEmpty do
      let compiled ← compileDefinition type name stx (skipIfErrors := true)
      return if compiled then mkCIdent name else empty

/--
Records the definition of the footnote whose label is {name}`labelStx`, with the contents
{name}`content`, which are terms that denote inlines. A second definition of the same label in one
document is an error.

{name}`contentUses` are the footnote uses in the contents, each paired with its label.
-/
public def PartElabM.addFootnoteDef (labelStx : VersoRefName) (content : Array (TSyntax `term))
    (contentUses : Array (String × Syntax) := #[]) : PartElabM Unit := do
  let label := labelStx.getVersoRefName
  match (← getThe State).footnoteDefs.find? label with
  | none =>
    let d ← mkDocDef labelStx (← elabFootnoteContents content)
    modifyThe State fun st => { st with
      footnoteDefs := st.footnoteDefs.insert label d
      footnoteUses := st.footnoteUses.insert label contentUses
    }
    pushDocRefInfo (← getThe State) .footnote labelStx (isDef := true)
  | some prev =>
    throwErrorAt labelStx
      m!"Duplicate definition of footnote label [^{label}]. It is already defined at {← describeDefLocation prev}."

/--
Records a use of the footnote whose label is {name}`labelStx`, and returns a term for its contents.
-/
public def DocElabM.addFootnoteRef (labelStx : VersoRefName) : DocElabM (TSyntax `term) := do
  let label := labelStx.getVersoRefName
  match (← readThe DocElabContext).refsAllowed with
    | .always => pure ()
    | .onlyIfDefined =>
      if !(← readThe PartElabM.State).footnoteDefs.contains label then
        throwErrorAt labelStx m!"Footnote reference [^{label}] does not have a definition"
  let .some docReconst := (← readThe DocElabContext).docReconstructionPlaceholder
    | throwErrorAt labelStx m!"The footnote label [^{label}] can't be used here, because this text is elaborated outside of a document"

  modifyThe State fun st =>
    {st with footnoteRefs := st.footnoteRefs.insert label ((st.footnoteRefs.findD label {}).add labelStx)}
  pushDocRefInfo (← readThe PartElabM.State) .footnote labelStx (isDef := false)
  ``(DocReconstruction.footnoteContents $docReconst $(quote label))

/--
Orders the labels of a document's footnotes so that each footnote comes after the footnotes that its
contents use. Also returns each use that makes a footnote's contents use the footnote itself,
directly or through other footnotes. Each of these uses is paired with its label and with the labels
of the other footnotes in the cycle, in the order of the cycle.
-/
public partial def footnoteOrder (partElabState : PartElabM.State) :
    Array String × Array (String × Array String × Syntax) :=
  let labels := partElabState.footnoteDefs.toArray.mergeSort (fun (_, d1) (_, d2) =>
    d1.labelStx.raw.getPos?.getD 0 ≤ d2.labelStx.raw.getPos?.getD 0) |>.map (·.1)
  let (_, _, order, cycles) := labels.foldl (init := ({}, #[], #[], #[])) fun st label => visit label st
  (order, cycles)
where
  -- `active` holds the labels of the footnotes being visited, from the outermost to the innermost.
  visit (label : String) :
      HashSet String × Array String × Array String × Array (String × Array String × Syntax) →
      HashSet String × Array String × Array String × Array (String × Array String × Syntax)
    | (done, active, order, cycles) =>
      if done.contains label then (done, active, order, cycles) else
      let st := (partElabState.footnoteUses.findD label #[]).foldl (init := (done, active.push label, order, cycles))
        fun (done, active, order, cycles) (used, useStx) =>
          if !partElabState.footnoteDefs.contains used then (done, active, order, cycles)
          else match active.idxOf? used with
            | some i => (done, active, order, cycles.push (used, active.extract (i + 1) active.size, useStx))
            | none => visit used (done, active, order, cycles)
      let (done, active, order, cycles) := st
      (done.insert label, active.pop, order.push label, cycles)

/--
Compares a document's link and footnote uses with its definitions. Each use without a definition
results in an error, and each definition without a use results in a warning. Cyclic footnotes result
in an error as well. The messages are in source order.
-/
public def checkLinksAndFootnotes (docElabState : DocElabM.State) (partElabState : PartElabM.State) :
    Array (Syntax × MessageSeverity × MessageData) := Id.run do
  let mut msgs := #[]
  for (label, uses) in docElabState.footnoteRefs do
    if !partElabState.footnoteDefs.contains label then
      for use in uses.useSites do
        msgs := msgs.push (use, .error, m!"No definition for footnote [^{label}]")
  for (label, d) in partElabState.footnoteDefs do
    if !docElabState.footnoteRefs.contains label then
      msgs := msgs.push (d.labelStx.raw, .warning, m!"Unused footnote [^{label}]")
  for (label, uses) in docElabState.linkRefs.toArray ++ docElabState.imageRefs.toArray do
    if !partElabState.linkDefs.contains label then
      for use in uses.useSites do
        msgs := msgs.push (use, .error, m!"No definition for link [{label}]")
  for (label, d) in partElabState.linkDefs do
    if !docElabState.linkRefs.contains label && !docElabState.imageRefs.contains label then
      msgs := msgs.push (d.labelStx.raw, .warning, m!"Unused link [{label}]")
  for (label, path, use) in (footnoteOrder partElabState).2 do
    msgs := msgs.push (use, .error, m!"Footnote [^{label}] is used inside its own contents{through path}")
  return msgs.mergeSort fun (stx1, _) (stx2, _) => startPos stx1 ≤ startPos stx2
where
  startPos (stx : Syntax) : Nat := stx.getPos?.map (·.byteIdx) |>.getD 0
  -- ", through [^b]", ", through [^b] and [^c]", or ", through [^b], [^c] and [^d]"
  through (path : Array String) : String :=
    let labels := path.toList.map (s!"[^{·}]")
    match labels.reverse with
    | [] => ""
    | [l] => s!", through {l}"
    | last :: rest => s!", through {", ".intercalate rest.reverse} and {last}"

public def PartElabM.push (fr : PartFrame) : PartElabM Unit := modifyThe State fun st => {st with partContext := st.partContext.push fr}

public def PartElabM.debug (msg : String) : PartElabM Unit := do
  let st ← getThe State
  dbg_trace "DEBUG: {msg}"
  dbg_trace "  partContext: {repr st.partContext}"
  dbg_trace ""
  pure ()


public def closes (openTok closeTok : Syntax) : DocElabM Unit := do
  let (.original _ pos _ _) := openTok.getHeadInfo
    | return ()
  let (.original ..) := closeTok.getHeadInfo
    | return ()
  let text ← getFileMap
  let {line, ..} := text.utf8PosToLspPos pos
  let lineStr := (text.lineStart (line + 1)).extract text.source  (text.lineStart (line + 2)) |>.trimAscii
  let lineStr := if lineStr.startsWith "`" || lineStr.endsWith "`" then " " ++ lineStr ++ " " else lineStr.copy
  Hover.addCustomHover closeTok (.markdown s!"Closes line {line + 1}: ``````````{lineStr}``````````")

public abbrev InlineExpander := InlineView → DocElabM (TSyntax `term)

initialize inlineExpanderAttr : KeyedDeclsAttribute InlineExpander ←
  mkDocExpanderAttribute `inline_expander ``InlineExpander "Indicates that this function expands inline elements of a given name" `inlineExpanderAttr

unsafe def inlineExpandersForUnsafe (x : Name) : DocElabM (Array InlineExpander) := do
  let expanders := inlineExpanderAttr.getEntries (← getEnv) x
  return expanders.map (·.value) |>.toArray

@[implemented_by inlineExpandersForUnsafe]
public opaque inlineExpandersFor (x : Name) : DocElabM (Array InlineExpander)

/--
Creates a term denoting a {lean}`VersoDoc` value from a {lean}`FinishedPart`. This is the final step
in turning a parsed verso doc into syntax.

It also reports the document's undefined and unused links and footnotes. The term applies each of
the document's block definitions to the reconstruction data.
-/
public def FinishedPart.toVersoDoc
    (genreSyntax : Term)
    (finished : FinishedPart)
    (ctx : DocElabContext)
    (docElabState : DocElabM.State)
    (partElabState : PartElabM.State) :
    TermElabM Term := do

  -- Lean suppresses the elaboration errors of a command with a parse error. Messages about syntax
  -- outside the current command are logged with this suppression turned off. This way, a parse
  -- error in the last block of a `#doc` document leaves the messages about earlier blocks visible.
  let cmdRange? := (← getRef).getRange?
  for (stx, severity, msg) in checkLinksAndFootnotes docElabState partElabState do
    let outsideCommand := match cmdRange?, stx.getPos? with
      | some r, some pos => !(r.start ≤ pos && pos ≤ r.stop)
      | _, _ => false
    if outsideCommand then
      withTheReader Core.Context ({ · with suppressElabErrors := false }) <|
        logAt stx msg severity
    else
      logAt stx msg severity

  -- Generate and return outermost syntax
  let .some docReconstructionPlaceholder := ctx.docReconstructionPlaceholder
    | throwError "No doc reconstruction placeholder available"
  let finishedSyntax ← finished.toSyntax genreSyntax
    (blocksTerm docReconstructionPlaceholder partElabState.blockChunks)

  -- The delayed highlights are added to the table in the order of their names, so that the table
  -- doesn't depend on the order in which they were added or computed.
  let reconstJson ← match docElabState.highlightDeduplicationTable with
    | .none => pure (Json.mkObj [])
    | .some table => do
      let mut table := table
      let mut keys : Array (String × Json) := #[]
      let delayed := docElabState.delayedHighlights.toArray.qsort (Name.lt ·.1 ·.1)
      for (name, highlighted) in delayed do
        let (key, table') := (← waitUnlessCancelled highlighted).export.run table
        table := table'
        keys := keys.push (name.toString, toJson key)
      if keys.isEmpty then pure (Json.mkObj [("highlight", table.toExport.toJson)])
      else pure (Json.mkObj [("highlight", table.toExport.toJson),
        ("delayedHighlights", Json.mkObj keys.toList)])

  -- Each link definition that an image uses is resolved against the file that contains it.
  let mut images := #[]
  for (label, _) in docElabState.imageRefs do
    let some d := partElabState.linkDefs.find? label | continue
    match ← resolveImageFile d.fileName d.val with
    | .ok path => images := images.push (label, path)
    | .error msg => logErrorAt d.labelStx msg

  let body ← refTables docReconstructionPlaceholder partElabState images finishedSyntax
  ``(VersoDoc.mk (fun $docReconstructionPlaceholder => $body) $(quote reconstJson.compress))
where
  /--
  The term of the array {name}`blocks` of a part's blocks. The term refers to a chunk of blocks that
  {name}`PartElabM.compileBlockChunks` compiled in place of the consecutive blocks that the chunk
  contains, as {name}`chunks` records them.
  -/
  blocksTerm (docReconst : Ident) (chunks : NameMap (Array Name)) (blocks : Array Term) :
      TermElabM Term := do
    let env ← getEnv
    let mut arrays : Array Term := #[]
    let mut unchunked : Array Term := #[]
    let mut i := 0
    while h : i < blocks.size do
      -- The largest chunk that contains the blocks from `i` on, if there is one.
      let mut found := none
      let mut size := blockChunkSize
      let mut level := 0
      while i + size ≤ blocks.size do
        if let some first := blockDefinitionName? docReconst blocks[i] then
          let name := blockChunkName first level
          if let some members := chunks.find? name then
            if (blocks.extract i (i + size)).mapM (blockDefinitionName? docReconst) ==
                some members &&
                isBlockChunkOf env chunks name members then
              found := some (name, size)
        size := size * blockChunkSize
        level := level + 1
      match found with
      | some (name, chunkSize) =>
        unless unchunked.isEmpty do
          arrays := arrays.push (← `((#[$unchunked,*] : Array (Block $genreSyntax))))
          unchunked := #[]
        arrays := arrays.push (← ``($(mkCIdent name) $docReconst))
        i := i + chunkSize
      | none =>
        unchunked := unchunked.push (← `(($(blocks[i]) : Block $genreSyntax)))
        i := i + 1
    if arrays.isEmpty then return ← `(#[$unchunked,*])
    unless unchunked.isEmpty do
      arrays := arrays.push (← `((#[$unchunked,*] : Array (Block $genreSyntax))))
    ``(Array.flatten (#[$arrays,*] : Array (Array (Block $genreSyntax))))
  /--
  Wraps {name}`body` so that the document reconstruction data {name}`docReconst` also holds the
  document's link table, footnote table and image table.
  Each footnote's contents can use the links and images. Footnotes are added in the order of
  {name}`footnoteOrder`, so each footnote comes after its footnote dependencies.
  -/
  refTables (docReconst : Ident) (partElabState : PartElabM.State)
      (images : Array (String × String)) (body : Term) :
      TermElabM Term := do
    if partElabState.linkDefs.isEmpty && partElabState.footnoteDefs.isEmpty then
      return body
    let links ← (inSourceOrder partElabState.linkDefs).mapM fun (label, d) =>
      ``(($(quote label), $(quote d.val)))
    let footnotes ← (footnoteOrder partElabState).1.filterMapM fun label => do
      let some d := partElabState.footnoteDefs.find? label | return none
      some <$> ``(($(quote label), $(d.val)))
    let images ← images.mapM fun (label, path) => ``(($(quote label), $(quote path)))
    let tables ← ``(DocReconstruction.withDefs $docReconst #[$links,*] #[$footnotes,*] #[$images,*])
    `(let $docReconst := $tables
      $body)
  inSourceOrder {α : Type} (defs : PersistentHashMap String (DocDef α)) :
      Array (String × DocDef α) :=
    defs.toArray.mergeSort fun (_, d1) (_, d2) =>
      d1.labelStx.raw.getPos?.getD 0 ≤ d2.labelStx.raw.getPos?.getD 0


/--
Runs {name}`run` on each of {name}`candidates` in order, and returns the result of the first
candidate that doesn't reject the syntax, or the result of {name}`allRejected` when each of them
rejects it.

A candidate rejects the syntax by throwing the exception of {name}`throwUnsupportedSyntax`. The next
candidate runs in the state from before the rejecting one. That state covers the environment, the
message log, the info trees, the term elaborator's and the meta state, and, in {name}`DocElabM` and
{name}`PartElabM`, the document's and the part's elaboration states. Traces are kept.

A candidate that rejects the syntax throws the exception before it elaborates any of its content.
Content that was elaborated before the rejection is elaborated again by the next candidate, and the
language server can show its messages twice.
-/
public def tryCandidates [Monad m] [MonadLiftT TermElabM m] [MonadExcept Exception m]
    (candidates : Array α) (run : α → m β) (allRejected : m β) : m β := do
  for candidate in candidates do
    let saved ← (Term.saveState : TermElabM Term.SavedState)
    try
      return ← run candidate
    catch
      | ex@(.internal id) =>
        unless id == unsupportedSyntaxExceptionId do throw ex
        (saved.restore (restoreInfo := true) : TermElabM Unit)
      | ex => throw ex
  allRejected

public abbrev BlockExpander := BlockView → DocElabM (TSyntax `term)

initialize blockExpanderAttr : KeyedDeclsAttribute BlockExpander ←
  mkDocExpanderAttribute `block_expander ``BlockExpander "Indicates that this function expands block elements of a given name" `blockExpanderAttr

/--
Runs {name}`act`, the candidate {name}`declName`, with {name}`declName` as the context's
{name}`DocElabContext.candidate?`.

The candidate sees the context's snapshot bundle only when its declaration has the attribute
{lit}`incremental`. The children elaborated by a candidate without the attribute don't have chunks
at any depth.
-/
def withCandidate [Monad m] [MonadEnv m] [MonadLiftT IO m] [MonadLiftT BaseIO m] [MonadOptions m]
    [MonadReaderOf DocElabContext m] [MonadWithReaderOf DocElabContext m]
    (declName : Name) (act : m α) : m α :=
  withTheReader DocElabContext ({ · with candidate? := some declName }) do
  if ← isIncrementalElab declName then act
  else
    let result ←
      withTheReader DocElabContext
        ({ · with snap? := none, childDefinitionPrefix := .anonymous }) act
    if let some snap := (← readThe DocElabContext).snap? then
      if let some old := snap.old? then
        if (← getOptions).getBool `trace.Elab.reuse then
          unless ← snap.new.isResolved do
            IO.eprintln s!"reuse stopped: a candidate that isn't incremental elaborated the block \
              at {old.stx}"
    return result

unsafe def blockExpandersForUnsafe (x : Name) : DocElabM (Array BlockExpander) := do
  let expanders := blockExpanderAttr.getEntries (← getEnv) x
  return expanders.map (fun e view => withCandidate e.declName (e.value view)) |>.toArray

/--
The block expanders for the syntax kind {name}`x`, in the order in which they are tried.

Each expander runs with its declaration name as the context's {name}`DocElabContext.candidate?`, and
with the context's snapshot bundle only when it has the attribute {lit}`incremental`.
-/
@[implemented_by blockExpandersForUnsafe]
public opaque blockExpandersFor (x : Name) : DocElabM (Array BlockExpander)

/--
Whether a block expander registered for the kind of {name}`block` has the attribute
{lit}`incremental`.

A block whose kind doesn't have an incremental expander elaborates its children without a snapshot
bundle. The built-in expanders of directives, code blocks, lists, description lists and block
quotes are incremental.
-/
public def hasIncrementalExpander [Monad m] [MonadEnv m] [MonadLiftT IO m] (block : VersoBlock) :
    m Bool := do
  let .node _ kind _ := block.raw | return false
  (blockExpanderAttr.getEntries (← getEnv) kind).anyM (isIncrementalElab ·.declName)

-- We eagerly rebuild a `NameMap` from imported entries instead of keeping the
-- exported arrays sorted and doing binary search at lookup time, which is the
-- more common pattern for local persistent extensions.
--
-- This preserves the existing eager lookup-state initialization: doc expander
-- signatures are looked up by name repeatedly during elaboration, so the hot path
-- should be a single map lookup. The import-time cost should be small in the
-- expected case, since few signatures are exported by typical modules.
--
-- Another reason not to rely on per-module sorted arrays is that expanders are
-- not required to be registered in the same module as their associated
-- identifier, so lookup would otherwise need to search all imported arrays unless
-- we built an index anyway.
initialize expanderSignatureExt :
    LocalPersistentEnvExtension (Name × SigDoc) (Name × SigDoc) (NameMap SigDoc) ←
  LocalPersistentEnvExtension.register {
    name := `expanderSignatureExt
    mkInitialState := pure {}
    addImportedEntryFn
      | entries, (x, y) =>
        entries.insert x y
    addEntryFn
      | entries, (x, y) =>
        entries.insert x y
    exportEntriesFn _ entries :=
      .uniform entries.toArray
  }

public def sig (α) [inst : FromArgs α DocElabM] : Option ArgParse.SigDoc :=
  inst.fromArgs.signature

public abbrev PartCommand := BlockView → PartElabM Unit

initialize partCommandAttr : KeyedDeclsAttribute PartCommand ←
  mkDocExpanderAttribute `part_command ``PartCommand "Indicates that this function is used for side effects on the structure of the document" `partCommandAttr

unsafe def partCommandsForUnsafe (x : Name) : PartElabM (Array PartCommand) := do
  let expanders := partCommandAttr.getEntries (← getEnv) x
  return expanders.map (fun e view => withCandidate e.declName (e.value view)) |>.toArray

/--
The part commands for the syntax kind {name}`x`, in the order in which they are tried.

Each part command runs with its declaration name as the context's
{name}`DocElabContext.candidate?`, and with the context's snapshot bundle only when it has the
attribute {lit}`incremental`.
-/
@[implemented_by partCommandsForUnsafe]
public opaque partCommandsFor (x : Name) : PartElabM (Array PartCommand)

/--
Whether a part command registered for the kind of {name}`block` has the attribute
{lit}`incremental`.
-/
public def hasIncrementalPartCommand [Monad m] [MonadEnv m] [MonadLiftT IO m] (block : VersoBlock) :
    m Bool := do
  let .node _ kind _ := block.raw | return false
  (partCommandAttr.getEntries (← getEnv) kind).anyM (isIncrementalElab ·.declName)

private def addExpanderEntry (entries : NameMap (Array Name)) (key value : Name) :
    NameMap (Array Name) :=
  entries.insert key <| (entries.find? key |>.getD #[]).push value

private abbrev ExpanderExtension :=
  LocalPersistentEnvExtension (Name × Array Name) (Name × Name) (NameMap (Array Name))

private def mkExpanderExtension (name : Name) : IO ExpanderExtension :=
  LocalPersistentEnvExtension.register {
    name
    mkInitialState := pure {}
    addImportedEntryFn
      | entries, (x, ys) =>
        ys.foldl (init := entries) fun entries y =>
          addExpanderEntry entries x y
    addEntryFn
      | entries, (x, y) =>
        addExpanderEntry entries x y
    exportEntriesFn _ entries :=
      .uniform entries.toArray
  }

public abbrev RoleExpander := Array Arg → Array VersoInline → DocElabM (Array (TSyntax `term))

public abbrev RoleExpanderOf α := α → Array VersoInline → DocElabM Term

initialize roleExpanderAttr : KeyedDeclsAttribute RoleExpander ←
  mkDocExpanderAttribute `role_expander ``RoleExpander "Indicates that this function is used to implement a given role" `roleExpanderAttr

public def toRole {α : Type} [FromArgs α DocElabM]
    (expander : α → Array VersoInline → DocElabM Term) : RoleExpander :=
  fun args inlines => do
    let v ← ArgParse.parse args
    return #[← expander v inlines]

public section
syntax (name := role) "role " (ident)? : attr
end

initialize roleExpanderExt : ExpanderExtension ←
  mkExpanderExtension `roleExpanderExt

private unsafe def roleExpandersForUnsafe' (x : Name) : DocElabM (Array (RoleExpander × Option String × Option SigDoc)) := do
  let expanders := roleExpanderExt.getState (← getEnv) |>.find? x |>.getD #[]
  expanders.mapM fun n => do
    let e ← evalConst RoleExpander n
    let doc? ← findDocString? (← getEnv) n
    let sig := expanderSignatureExt.getState (← getEnv) |>.find? n
    return (e, doc?, sig)

private unsafe def roleExpandersForUnsafe'' (x : Name) : DocElabM (Array RoleExpander) := do
  let expanders := roleExpanderAttr.getEntries (← getEnv) x
  return expanders.map (·.value) |>.toArray

private unsafe def roleExpandersForUnsafe (x : Name) : DocElabM (Array (RoleExpander × Option String × Option SigDoc)) := do
  return (← roleExpandersForUnsafe' x) ++ (← roleExpandersForUnsafe'' x).map (·, none, none)

@[implemented_by roleExpandersForUnsafe]
public opaque roleExpandersFor (x : Name) : DocElabM (Array (RoleExpander × Option String × Option SigDoc))

private def registeredExpanderNames
    (ext : LocalPersistentEnvExtension (Name × Array Name) (Name × Name) (NameMap (Array Name)))
    (attr : KeyedDeclsAttribute α) : DocElabM (Array Name) := do
  let env ← getEnv
  let mut names : NameSet := {}
  for (n, _) in ext.getState env do
    names := names.insert n
  for (n, _) in env.constants do
    if !(attr.getEntries env n).isEmpty then
      names := names.insert n
  pure names.toList.toArray

private def registeredRoleNamesImpl : DocElabM (Array Name) :=
  registeredExpanderNames roleExpanderExt roleExpanderAttr

@[implemented_by registeredRoleNamesImpl]
public opaque registeredRoleNames : DocElabM (Array Name)

private unsafe def evalIOOptStringUnsafe (x : Name) : MetaM (Option SigDoc) := do
  evalConst (Option SigDoc) x

@[implemented_by evalIOOptStringUnsafe]
private opaque evalOptMsg (x : Name) : MetaM (Option SigDoc)

private meta unsafe def evalSigDocUnsafe (s : Expr) : MetaM (Option SigDoc) :=
  Meta.evalExpr (Option SigDoc) (.app (.const ``Option [0]) (.const ``SigDoc [])) s (checkMeta := false)

@[implemented_by evalSigDocUnsafe]
private opaque evalSigDoc (s : Expr) : MetaM (Option SigDoc)

private def saveSignature (expanderName : Name) (argTy : Expr) : MetaM Unit := do
  let s ← Meta.mkAppM ``sig #[argTy]
  let inst ← Meta.synthInstance (mkApp2 (.const ``FromArgs []) argTy (.const ``DocElabM []))
  let s := .app s inst
  let s ← instantiateExprMVars s
  -- Evaluate the signature now, while the argument parser's definitions are available in the
  -- elaboration environment, and store the result as data. The parser may be built from `partial`
  -- or meta definitions; storing the parser expression unevaluated would re-run it when the module
  -- is loaded, where those definitions are absent.
  let sig ← evalSigDoc s
  let name ← mkFreshUserName <| expanderName ++ `signature
  let decl := Declaration.defnDecl {
    name,
    levelParams := [],
    type := .app (.const ``Option [0]) (.const ``SigDoc []),
    value := toExpr sig,
    hints := .opaque,
    safety := .safe
  }
  addDecl decl

  if (← getEnv).header.isModule then
    modifyEnv (markMeta · name)

  compileDecl decl
  let str? ← evalOptMsg name
  if let some str := str? then
    modifyEnv (expanderSignatureExt.addEntry · (expanderName, str))

unsafe initialize registerBuiltinAttribute {
  name := `role,
  descr := "Define a new role",
  applicationTime := .afterCompilation,
  add declName stx k := do
    unless k == .global do throwError m!"Must be `global`"
    let roleName ←
      match stx with
      | `(attr|role) => pure declName
      | `(attr|role $x) => realizeGlobalConstNoOverloadWithInfo x
      | _ => throwError "Invalid `role` attribute"

    ensureAttrDeclIsMeta `role declName k

    let n ← mkFreshUserName <| declName ++ `role

    let ((e, t), _) ← Meta.MetaM.run (ctx := {}) (s := {}) do
      let e ← Meta.mkAppM ``toRole #[.const declName []]
      let e ← instantiateMVars e
      let t ← Meta.inferType e


      match_expr e with
      | toRole ty _ _ => saveSignature n ty
      | _ => pure ()

      pure (e, t)

    let decl := Declaration.defnDecl {
      name := n,
      levelParams := [],
      type := t,
      value := e,
      hints := .opaque,
      safety := .safe
    }
    addDecl decl

    if (← getEnv).header.isModule then
      modifyEnv (markMeta · n)

    compileDecl decl

    addDocStringCore' n (← findSimpleDocString? (← getEnv) declName)

    modifyEnv fun env =>
      roleExpanderExt.addEntry env (roleName, n)
}


public abbrev CodeBlockExpander :=
  Array Arg → VersoCodeBlock → DocElabM (Array (TSyntax `term))

public abbrev CodeBlockExpanderOf α := α → VersoCodeBlock → DocElabM Term


initialize codeBlockExpanderAttr : KeyedDeclsAttribute CodeBlockExpander ←
  mkDocExpanderAttribute `code_block_expander ``CodeBlockExpander "Indicates that this function is used to implement a given code block" `codeBlockExpanderAttr

public def toCodeBlock {α : Type} [FromArgs α DocElabM]
    (expander : α → VersoCodeBlock → DocElabM Term) : CodeBlockExpander :=
  fun args str => do
    let v ← ArgParse.parse args
    return #[← expander v str]

syntax (name := code_block) "code_block " (ident)? : attr

initialize codeBlockExpanderExt : ExpanderExtension ←
  mkExpanderExtension `codeBlockExpanderExt

unsafe initialize registerBuiltinAttribute {
  name := `code_block,
  descr := "Define a new code_block",
  applicationTime := .afterCompilation,
  add declName stx k := do
    unless k == .global do throwError m!"Must be `global`"
    let blockName ←
      match stx with
      | `(attr|code_block) => pure declName
      | `(attr|code_block $x) => realizeGlobalConstNoOverloadWithInfo x
      | _ => throwError "Invalid `code_block` attribute"

    ensureAttrDeclIsMeta `code_block declName k

    let n ← mkFreshUserName <| declName ++ `code_block

    let ((e, t), _) ← Meta.MetaM.run (ctx := {}) (s := {}) do
      let e ← Meta.mkAppM ``toCodeBlock #[.const declName []]
      let e ← instantiateMVars e
      let t ← Meta.inferType e


      match_expr e with
      | toCodeBlock ty _ _ => saveSignature n ty
      | _ => pure ()

      pure (e, t)

    let decl := Declaration.defnDecl {
      name := n,
      levelParams := [],
      type := t,
      value := e,
      hints := .opaque,
      safety := .safe
    }
    addDecl decl

    if (← getEnv).header.isModule then
      modifyEnv (markMeta · n)

    compileDecl decl

    addDocStringCore' n (← findSimpleDocString? (← getEnv) declName)

    -- The block expander for code blocks runs the generated declaration as a candidate, so the
    -- declaration has the attribute `incremental` when the user's expander has it.
    if incrementalAttr.hasTag (← getEnv) declName then incrementalAttr.setTag n

    modifyEnv fun env =>
      codeBlockExpanderExt.addEntry env (blockName, n)
}

private unsafe def codeBlockExpandersForUnsafe' (x : Name) : DocElabM (Array (CodeBlockExpander × Option String × Option SigDoc)) := do
  let expanders := codeBlockExpanderExt.getState (← getEnv) |>.find? x |>.getD #[]
  expanders.mapM fun n => do
    let e ← evalConst CodeBlockExpander n
    let doc? ← findDocString? (← getEnv) n
    let sig := expanderSignatureExt.getState (← getEnv) |>.find? n
    return (fun args code => withCandidate n (e args code), doc?, sig)

private unsafe def codeBlockExpandersForUnsafe'' (x : Name) : DocElabM (Array CodeBlockExpander) := do
  let expanders := codeBlockExpanderAttr.getEntries (← getEnv) x
  return expanders.map (fun e args code => withCandidate e.declName (e.value args code)) |>.toArray

private unsafe def codeBlockExpandersForUnsafe (x : Name) : DocElabM (Array (CodeBlockExpander × Option String × Option SigDoc)) := do
  return (← codeBlockExpandersForUnsafe' x) ++ (← codeBlockExpandersForUnsafe'' x).map (·, none, none)

/--
The code block expanders for the name {name}`x`, in the order in which they are tried, with their
documentation and signatures.

Each expander runs with its declaration name as the context's {name}`DocElabContext.candidate?`, and
with the context's snapshot bundle only when it has the attribute {lit}`incremental`.
-/
@[implemented_by codeBlockExpandersForUnsafe]
public opaque codeBlockExpandersFor (x : Name) : DocElabM (Array (CodeBlockExpander × Option String × Option SigDoc))

private def registeredCodeBlockNamesImpl : DocElabM (Array Name) :=
  registeredExpanderNames codeBlockExpanderExt codeBlockExpanderAttr

@[implemented_by registeredCodeBlockNamesImpl]
public opaque registeredCodeBlockNames : DocElabM (Array Name)

public abbrev DirectiveExpander := Array Arg → Array VersoBlock → DocElabM (Array (TSyntax `term))

public abbrev DirectiveExpanderOf α := α → Array VersoBlock → DocElabM Term

/--
How the children of an incremental directive are elaborated, as made by
{lit}`Incremental.elabChildrenThen`.
-/
public structure Incremental.ChildElaboration where
  private mk ::
  children : Array VersoBlock
  toResult : Term → DocElabM Term
  cleanup : DocElabM Unit
  withoutModifyingEnv : Bool
  priority : VersoBlock → CallbackM Nat

/-- A block or an inline of a directive's contents, as core's view of it. -/
public inductive Incremental.ContentView where
  /-- A block. -/
  | block (view : Lean.Doc.BlockView)
  /-- An inline. -/
  | inline (view : Lean.Doc.InlineView)

/-- The syntax of the block or inline. -/
public def Incremental.ContentView.stx : Incremental.ContentView → Syntax
  | .block v => v.stx
  | .inline v => v.stx

/--
One elaboration of a directive with extraction, with a state of its own that the elaborator for
extracted syntax and the steps change.
-/
public structure Incremental.ExtractionRun where
  private mk ::
  elabExtracted : Array Ident → Incremental.ContentView → DocElabM Term
  steps : Array (Nat × DocElabM Term)
  save : DocElabM Dynamic
  restore : Dynamic → DocElabM Bool
  body : Array VersoBlock → DocElabM Incremental.ChildElaboration

/-- A directive's extraction, as made by {lit}`Incremental.extractThen`. -/
public structure Incremental.Extraction where
  private mk ::
  contents : Array VersoBlock
  select : Incremental.ContentView → CallbackM (Option Nat)
  start : DocElabM Incremental.ExtractionRun

/-- The result of an incremental directive expander. -/
public inductive Incremental.ChildrenThen where
  | children (c : Incremental.ChildElaboration)
  | extraction (e : Incremental.Extraction)

/--
Makes an incremental directive's result: the blocks {name}`children` are elaborated after the
expander returns, and {name}`toResult` turns them into the directive's term.

The children are elaborated by descending {name}`priority`, in source order among equal priorities.
{name}`priority` reads a child's syntax and, through {name}`CallbackM`, the state before the
children. After an edit, the children are reused along the order of elaboration, up to the first
child that changed or moved, if the directive's opening line, with its opening delimiter, is
unchanged and they ran with the same {name}`withoutModifyingEnv`, both in this directive and in the
directives around it. {name}`toResult` receives a term for the array of the children's blocks in
source order. It runs after the children each time the directive is elaborated, also when every
child is reused.

The terms that result from elaborating children can't refer to local variables bound in
{name}`toResult`.

{name}`cleanup` runs afterwards in any case, like a {lit}`finally` block, and is for undoing the
expander's changes to the elaboration state. When {name}`withoutModifyingEnv` is true, the changes
to the environment that the children and {name}`toResult` make are discarded before {name}`cleanup`
runs. The children at every depth then don't have chunks. A directive whose {name}`cleanup`
discards its children's changes to the environment sets {name}`withoutModifyingEnv`.
-/
public def Incremental.elabChildrenThen (children : Array VersoBlock)
    (toResult : Term → DocElabM Term) (cleanup : DocElabM Unit := pure ())
    (withoutModifyingEnv := false) (priority : VersoBlock → CallbackM Nat := fun _ => pure 0) :
    ChildrenThen :=
  .children { children, toResult, cleanup, withoutModifyingEnv, priority }

/--
Work of a directive with extraction that isn't tied to a node of its contents. Its term is the
result that the terms of extracted syntax refer to by name.
-/
public structure Incremental.Step (σ : Type) where
  /-- The step's place in the order of elaboration, as a piece of extracted syntax has. -/
  priority : Nat := 0
  /-- Returns the step's term. -/
  run : StateT σ DocElabM Term

/--
Makes an incremental directive's result that extracts blocks and inlines of {name}`contents` and
elaborates them itself before the rest of the contents.

A node selected for extraction that occurs more than once in {name}`contents` is an error at the
directive. {name}`select` runs on every block and inline of {name}`contents` at any depth, and a
priority that it returns makes the node a piece of extracted syntax. It reads a node's syntax and,
through {name}`CallbackM`, the state before the pieces, and the environment is set back after it.
The pieces are elaborated with {name}`elabExtracted` and the {name}`steps` run by descending
priority, threading a state that starts as {name}`init`. Among equal priorities, the pieces come
first in source order, and then the steps in their order.
{name}`elabExtracted` receives the names of the steps' results in the order of {name}`steps`, and a
piece's syntax without trailing whitespace, with each piece inside it replaced by a placeholder. An
exception in a piece is reported at the piece, the piece's term is empty, and the state is set back
to the state before the piece. An error in a piece's term is reported once, with the piece's own
suppression of elaboration errors, and the piece's term is empty. An exception in a step makes the
directive empty.

{name}`body` receives the final state and the contents without trailing whitespace, with each
outermost piece replaced by a placeholder, and returns the result of
{name}`Incremental.elabChildrenThen` for them. Any other result is an error that makes the directive
empty. A placeholder elaborates to its piece's term.

The steps and {name}`body` run with the directive's syntax as their reference, so their messages
have the directive's range. A step's action is determined by the directive's opening line and by
that reference. After an edit that keeps the number of steps, the pieces and steps are reused along
the order of elaboration up to the first piece that changed, moved or has different pieces inside
it. When the directive's end moved, by bytes or to another line or column, neither the first step
nor the body is reused. The body's children are reused as
{name}`Incremental.elabChildrenThen` describes when every piece and step is. A reused piece restores
the state after it, so {name}`init` must depend only on the state before the directive and on the
directive's opening line with its opening delimiter. Likewise, the result of {name}`elabExtracted`
must depend only on the piece's syntax, the names that it receives and the state threaded through
the pieces and steps. The state after each piece and step is saved and restored on reuse, so it
must be a value that later pieces and steps don't change, which excludes mutable references. When
the directive is cancelled during the calls of {name}`select`, it throws an interrupt before any
piece runs.
-/
public def Incremental.extractThen [TypeName σ] (contents : Array VersoBlock)
    (select : ContentView → CallbackM (Option Nat)) (init : σ)
    (elabExtracted : Array Ident → ContentView → StateT σ DocElabM Term)
    (body : σ → Array VersoBlock → DocElabM ChildrenThen) (steps : Array (Step σ) := #[]) :
    ChildrenThen :=
  .extraction {
    contents, select
    start := do
      let state ← IO.mkRef init
      let thread (act : StateT σ DocElabM Term) : DocElabM Term := do
        let (term, s) ← act.run (← state.get)
        state.set s
        return term
      return {
        elabExtracted := fun names v => thread (elabExtracted names v)
        steps := steps.map fun s => (s.priority, thread s.run)
        save := return Dynamic.mk (← state.get)
        restore := fun d => match d.get? σ with
          | some s => do state.set s; return true
          | none => return false
        body := fun blocks => do
          match ← body (← state.get) blocks with
          | .children c => return c
          | .extraction _ =>
            throwError "The body of a directive with extraction is described by the result of \
              `Incremental.elabChildrenThen`, and this one is described by the result of \
              `Incremental.extractThen`"
      } }

/--
The type of an incremental directive's expander, which returns the result of
{name}`Incremental.elabChildrenThen` or {name}`Incremental.extractThen`.

The expander runs before the children each time the directive is elaborated. A reused child keeps
what it observed, so the changes that the expander makes to the state that the children observe must
depend only on the state before the directive and on the directive's opening line with its opening
delimiter.
-/
public abbrev IncrementalDirectiveExpanderOf α :=
  α → Array VersoBlock → DocElabM Incremental.ChildrenThen

/--
An {name}`IncrementalDirectiveExpanderOf` that receives its arguments unparsed, for the attribute
{lit}`directive_expander`.
-/
public abbrev IncrementalDirectiveExpander :=
  Array Arg → Array VersoBlock → DocElabM Incremental.ChildrenThen

public def toDirective {α : Type} [FromArgs α DocElabM]
    (expander : α → Array VersoBlock → DocElabM Term) : DirectiveExpander :=
  fun args blocks => do
    let v ← ArgParse.parse args
    return #[← expander v blocks]

/-- The incremental directive expander that parses the arguments of {name}`expander`. -/
public def toIncrementalDirective {α : Type} [FromArgs α DocElabM]
    (expander : α → Array VersoBlock → DocElabM Incremental.ChildrenThen) :
    IncrementalDirectiveExpander :=
  fun args blocks => do expander (← ArgParse.parse args) blocks

/-- The name of {lit}`IncrementalDirectiveExpander.toDirectiveExpander`, from a later module. -/
def toDirectiveExpanderName : Name := `Verso.Doc.Elab.IncrementalDirectiveExpander.toDirectiveExpander

/--
The directive expander {lit}`IncrementalDirectiveExpander.toDirectiveExpander e`, given the
expression {name}`e` of an incremental directive expander.
-/
def toDirectiveExpanderExpr (e : Expr) : CoreM Expr := do
  unless (← getEnv).contains toDirectiveExpanderName do
    throwError m!"An incremental directive expander needs `{toDirectiveExpanderName}`, which isn't \
      imported"
  return mkApp (mkConst toDirectiveExpanderName) e

unsafe def mkDirectiveExpanderAttrUnsafe : IO (KeyedDeclsAttribute DirectiveExpander) := do
  let builtinsRef ← IO.mkRef ([] : List (KeyedDeclsAttribute.AttributeEntry DirectiveExpander))
  let ext ← registerScopedEnvExtension {
    name := `Verso.Doc.Elab.directiveExpanderAttr
    mkInitial := do
      let table := (← builtinsRef.get).reverse.foldl (init := {})
        fun (t : KeyedDeclsAttribute.Table DirectiveExpander) e =>
          t.insert e.key (e :: t.findD e.key [])
      return KeyedDeclsAttribute.mkStateOfTable table
    ofOLeanEntry := fun _ entry => do
      let ctx ← read
      match ctx.env.evalConstCheck DirectiveExpander ctx.opts ``DirectiveExpander
          entry.declName with
      | .ok value => return { toOLeanEntry := entry, value, isBuiltin := false }
      | .error ex => throw (IO.userError ex)
    addEntry := fun s e => s.insert e
    toOLeanEntry := (·.toOLeanEntry)
  }
  let defn := {
    name := `directive_expander
    descr := "Indicates that this function is used to implement a given directive"
    valueTypeName := ``DirectiveExpander
  }
  return { defn, builtinsRef, ext }

@[implemented_by mkDirectiveExpanderAttrUnsafe]
opaque mkDirectiveExpanderAttr : IO (KeyedDeclsAttribute DirectiveExpander)

/--
The name of the declarations generated for the incremental directive expander {name}`declName`,
without their macro scopes.
-/
def incrementalExpanderPrefix (declName : Name) : Name := declName ++ `directiveExpander

/--
Adds the declaration {name}`generated` to those generated for the incremental directive expander
{name}`declName` in {name}`map`.
-/
def addGeneratedExpander (map : NameMap (Array Name)) (declName generated : Name) :
    NameMap (Array Name) :=
  map.insert declName ((map.find? declName).getD #[] |>.push generated)

/--
The directive expanders generated for each incremental directive expander that has the attribute
{lit}`directive_expander`, by the incremental expander's name.
-/
initialize generatedExpandersExt :
    SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (declName, generated) => addGeneratedExpander map declName generated
    addImportedFn := fun entries => entries.foldl (init := {}) fun map es =>
      es.foldl (init := map) fun map (declName, generated) =>
        addGeneratedExpander map declName generated
  }

/--
The directive expanders registered with the attribute {lit}`directive_expander`, keyed by directive
name.
-/
initialize directiveExpanderAttr : KeyedDeclsAttribute DirectiveExpander ← mkDirectiveExpanderAttr

/--
Adds a directive expander that runs the incremental directive expander {name}`declName`, and returns
its name.
-/
def addIncrementalExpanderDecl (declName : Name) : AttrM Name := do
  let n ← mkFreshUserName (incrementalExpanderPrefix declName)
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], type := mkConst ``DirectiveExpander,
    value := ← toDirectiveExpanderExpr (mkConst declName), hints := .opaque
    safety := if (← getConstInfo declName).isUnsafe then .unsafe else .safe
  }
  addDecl decl
  if (← getEnv).header.isModule then
    modifyEnv (markMeta · n)
  compileDecl decl
  incrementalAttr.setTag n
  modifyEnv (generatedExpandersExt.addEntry · (declName, n))
  return n

unsafe initialize registerBuiltinAttribute {
  name := `directive_expander,
  descr := "Indicates that this function is used to implement a given directive",
  applicationTime := .afterCompilation,
  add declName stx kind := do
    ensureAttrDeclIsMeta `directive_expander declName kind
    let key ← realizeGlobalConstNoOverloadWithInfo (← Attribute.Builtin.getIdent stx)
    -- A declaration that depends on `sorry` isn't registered, and its only message is the one about
    -- `sorry`.
    if (IR.getSorryDep (← getEnv) declName).isSome then return
    let type := (← getConstInfo declName).type
    let registered ←
      if type.isConstOf ``DirectiveExpander then pure declName
      else if type.isConstOf ``IncrementalDirectiveExpander then addIncrementalExpanderDecl declName
      else
        throwError m!"`{.ofConstName declName}` has type{indentExpr type}\nbut a directive \
          expander has type `DirectiveExpander` or `IncrementalDirectiveExpander`"
    let value ← evalConstCheck DirectiveExpander ``DirectiveExpander registered
    directiveExpanderAttr.ext.add { key, declName := registered, value, isBuiltin := false } kind
  -- Erasing the attribute from an incremental expander erases each declaration generated for it.
  erase declName := do
    let s := directiveExpanderAttr.ext.getState (← getEnv)
    let generated := (generatedExpandersExt.getState (← getEnv)).find? declName |>.getD #[]
    let registered := s.table.fold (init := (#[] : Array Name)) fun names _ entries =>
      entries.foldl (init := names) fun names e =>
        if s.declNames.contains e.declName && !names.contains e.declName &&
            (e.declName == declName || generated.contains e.declName)
        then names.push e.declName
        else names
    if registered.isEmpty then
      throwError m!"Cannot erase attribute `directive_expander`: `{.ofConstName declName}` does \
        not have this attribute"
    let s ← registered.foldlM (fun s n => s.erase `directive_expander n) s
    modifyEnv fun env => directiveExpanderAttr.ext.modifyState env fun _ => s
}

syntax (name := directive) "directive " (ident)? : attr

initialize directiveExpanderExt : ExpanderExtension ←
  mkExpanderExtension `directiveExpanderExt

unsafe initialize registerBuiltinAttribute {
  name := `directive,
  descr := "Define a new directive",
  applicationTime := .afterCompilation,
  add declName stx k := do
    unless k == .global do throwError m!"Must be `global`"
    let directiveName ←
      match stx with
      | `(attr|directive) => pure declName
      | `(attr|directive $x) => realizeGlobalConstNoOverloadWithInfo x
      | _ => throwError "Invalid `directive` attribute"

    ensureAttrDeclIsMeta `directive declName k

    let n ← mkFreshUserName <| declName ++ `directive

    -- An expander whose result is `Incremental.ChildrenThen` becomes an incremental directive.
    let incremental ← Meta.MetaM.run' <| Meta.withReducible do
      Meta.forallTelescopeReducing (← getConstInfo declName).type fun _ result => do
        match ← Meta.whnfR result with
        | .app _ (.const ``Incremental.ChildrenThen _) => return true
        | _ => return false

    let ((e, t), _) ← Meta.MetaM.run (ctx := {}) (s := {}) do
      let wrapper := if incremental then ``toIncrementalDirective else ``toDirective
      let e ← Meta.mkAppM wrapper #[.const declName []]
      let e ← instantiateMVars e

      match_expr e with
      | toDirective ty _ _ => saveSignature n ty
      | toIncrementalDirective ty _ _ => saveSignature n ty
      | _ => pure ()

      let e ← if incremental then toDirectiveExpanderExpr e else pure e
      pure (e, ← Meta.inferType e)

    let decl := Declaration.defnDecl {
      name := n,
      levelParams := [],
      type := t,
      value := e,
      hints := .opaque,
      safety := .safe
    }
    addDecl decl

    if (← getEnv).header.isModule then
      modifyEnv (markMeta · n)

    compileDecl decl

    addDocStringCore' n (← findSimpleDocString? (← getEnv) declName)

    -- The block expander for directives runs the generated declaration as a candidate, so the
    -- declaration has the attribute `incremental` when the user's expander has it or is
    -- incremental.
    if incrementalAttr.hasTag (← getEnv) declName || incremental then incrementalAttr.setTag n

    modifyEnv fun env =>
      directiveExpanderExt.addEntry env (directiveName, n)
}

private unsafe def directiveExpandersForUnsafe' (x : Name) : DocElabM (Array (DirectiveExpander × Option String × Option SigDoc)) := do
  let expanders := directiveExpanderExt.getState (← getEnv) |>.find? x |>.getD #[]
  expanders.mapM fun n => do
    let e ← evalConst DirectiveExpander n
    let doc? ← findDocString? (← getEnv) n
    let sig := expanderSignatureExt.getState (← getEnv) |>.find? n
    return (fun args blocks => withCandidate n (e args blocks), doc?, sig)

private unsafe def directiveExpandersForUnsafe'' (x : Name) : DocElabM (Array DirectiveExpander) := do
  let expanders := directiveExpanderAttr.getEntries (← getEnv) x
  return expanders.map (fun e args blocks => withCandidate e.declName (e.value args blocks)) |>.toArray

private unsafe def directiveExpandersForUnsafe (x : Name) : DocElabM (Array (DirectiveExpander × Option String × Option SigDoc)) := do
  return (← directiveExpandersForUnsafe' x) ++ (← directiveExpandersForUnsafe'' x).map (·, none, none)

/--
The directive expanders for the name {name}`x`, in the order in which they are tried, with their
documentation and signatures.

Each expander runs with its declaration name as the context's {name}`DocElabContext.candidate?`, and
with the context's snapshot bundle only when it has the attribute {lit}`incremental`.
-/
@[implemented_by directiveExpandersForUnsafe]
public opaque directiveExpandersFor (x : Name) : DocElabM (Array (DirectiveExpander × Option String × Option SigDoc))

private def registeredDirectiveNamesImpl : DocElabM (Array Name) :=
  registeredExpanderNames directiveExpanderExt directiveExpanderAttr

@[implemented_by registeredDirectiveNamesImpl]
public opaque registeredDirectiveNames : DocElabM (Array Name)


public abbrev BlockCommandExpander := Array Arg → DocElabM (Array (TSyntax `term))

public abbrev BlockCommandOf α := α → DocElabM Term

initialize blockCommandExpanderAttr : KeyedDeclsAttribute BlockCommandExpander ←
  mkDocExpanderAttribute `block_command_expander ``BlockCommandExpander "Indicates that this function is used to implement a given block-level command" `blockCommandExpanderAttr

public def toBlockCommand {α : Type} [FromArgs α DocElabM] (expander : α → DocElabM Term) : BlockCommandExpander :=
  fun args => do
    let v ← ArgParse.parse args
    return #[← expander v]

syntax (name := block_command) "block_command " (ident)? : attr

initialize blockCommandExpanderExt : ExpanderExtension ←
  mkExpanderExtension `blockCommandExpanderExt

unsafe initialize registerBuiltinAttribute {
  name := `block_command,
  descr := "Define a new block command",
  applicationTime := .afterCompilation,
  add declName stx k := do
    unless k == .global do throwError m!"Must be `global`"
    let cmdName ←
      match stx with
      | `(attr|block_command) => pure declName
      | `(attr|block_command $x) => realizeGlobalConstNoOverloadWithInfo x
      | _ => throwError "Invalid `block_command` attribute"

    ensureAttrDeclIsMeta `block_command declName k

    let n ← mkFreshUserName <| declName ++ `block_command

    let ((e, t), _) ← Meta.MetaM.run (ctx := {}) (s := {}) do
      let e ← Meta.mkAppM ``toBlockCommand #[.const declName []]
      let e ← instantiateMVars e
      let t ← Meta.inferType e

      match_expr e with
      | toBlockCommand ty _ _ => saveSignature n ty
      | _ => pure ()

      pure (e, t)

    let decl := Declaration.defnDecl {
      name := n,
      levelParams := [],
      type := t,
      value := e,
      hints := .opaque,
      safety := .safe
    }
    addDecl decl

    if (← getEnv).header.isModule then
      modifyEnv (markMeta · n)

    compileDecl decl

    addDocStringCore' n (← findSimpleDocString? (← getEnv) declName)

    modifyEnv fun env =>
      blockCommandExpanderExt.addEntry env (cmdName, n)
}

private unsafe def blockCommandExpandersForUnsafe' (x : Name) : DocElabM (Array (BlockCommandExpander × Option String × Option SigDoc)) := do
  let expanders := blockCommandExpanderExt.getState (← getEnv) |>.find? x |>.getD #[]
  expanders.mapM fun n => do
    let e ← evalConst BlockCommandExpander n
    let doc? ← findDocString? (← getEnv) n
    let sig := expanderSignatureExt.getState (← getEnv) |>.find? n
    return (e, doc?, sig)

private unsafe def blockCommandExpandersForUnsafe'' (x : Name) : DocElabM (Array BlockCommandExpander) := do
  let expanders := blockCommandExpanderAttr.getEntries (← getEnv) x
  return expanders.map (·.value) |>.toArray

private unsafe def blockCommandExpandersForUnsafe (x : Name) : DocElabM (Array (BlockCommandExpander × Option String × Option SigDoc)) := do
  return (← blockCommandExpandersForUnsafe' x) ++ (← blockCommandExpandersForUnsafe'' x).map (·, none, none)

@[implemented_by blockCommandExpandersForUnsafe]
public opaque blockCommandExpandersFor (x : Name) : DocElabM (Array (BlockCommandExpander × Option String × Option SigDoc))

private def registeredBlockCommandNamesImpl : DocElabM (Array Name) :=
  registeredExpanderNames blockCommandExpanderExt blockCommandExpanderAttr

@[implemented_by registeredBlockCommandNamesImpl]
public opaque registeredBlockCommandNames : DocElabM (Array Name)
