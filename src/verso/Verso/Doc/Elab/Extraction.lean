/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Doc.Elab.Incremental
import all Verso.Doc.Elab.Incremental
import all Verso.Doc.Elab.CallbackM
public import Verso.Doc.Elab.Monad
meta import Verso.Doc.Elab.Monad
import Verso.Doc.Elab.Inline
import Verso.Doc.Elab.ExtractionRecord
public import Verso.Hover

set_option doc.verso true

/-!
The elaboration of a directive with extraction ({name}`Verso.Doc.Elab.Incremental.extractThen`).

The directive's children in its snapshot are its pieces of extracted syntax and its steps in the
order of elaboration, then the compilation of the pieces' definitions, then the body. The body has
snapshots of its own children, so that after an edit in the body, when every piece and step is
reused, the body's children are reused as an ordinary directive's are.
-/

namespace Verso.Doc.Elab.Incremental

open Lean Elab
open Lean.Doc (BlockView InlineView)
open Verso.ArgParse (SigDoc FromArgs)

/--
Adds the hover of the expander {name}`name` at {name}`stx`, which names it, with its signature and
documentation.
-/
public def expanderDocHover (stx : Syntax) (what : String) (name : Name) (doc? : Option String)
    (sig? : Option SigDoc) : DocElabM Unit := do
  let mut out := s!"{what} `{name}`"
  if let some sig := sig? then
    out := out ++ "\n\n" ++ (← sig.toString)
  if let some d := doc? then
    out := out ++ "\n\n" ++ d
  Hover.addCustomHover stx out

/-! # Placeholders -/

/-- The reference to the term of a piece of extracted syntax, which is a placeholder's argument. -/
public structure ExtractedRef where
  /-- The piece's definition, or the identifier that a {lit}`let` binds to the piece's term. -/
  head : Ident
  /-- The arguments of the definition. -/
  args : List Ident

public meta instance : FromArgs ExtractedRef DocElabM where
  fromArgs := ExtractedRef.mk <$> .positional `ref .ident <*> .many (.positional `arg .ident)

/-- The term of the reference {name}`r`. -/
meta def ExtractedRef.term (r : ExtractedRef) : Term :=
  Syntax.mkApp ⟨r.head.raw⟩ (r.args.toArray.map (⟨·.raw⟩))

/-- Elaborates to the piece of extracted syntax that a block of a directive's body stands for. -/
@[code_block]
public meta def extractedBlock : CodeBlockExpanderOf ExtractedRef
  | r, _ => return r.term

/-- Elaborates to the piece of extracted syntax that an inline of a directive's body stands for. -/
@[role]
public meta def extractedInline : RoleExpanderOf ExtractedRef
  | r, _ => return r.term

/-- The syntax of the argument {name}`x`. -/
def identArg (x : Ident) : Syntax :=
  .node .none ``Lean.Doc.Parser.Arg.anon #[.node .none ``Lean.Doc.Parser.ArgVal.ident #[x]]

/--
The placeholder for the block or inline {name}`orig` whose term is {name}`head` applied to
{name}`args`. Its first and last tokens start and end where {name}`orig` does, so that it has the
range of {name}`orig`, and its name has no position.
-/
def placeholder (orig : Syntax) (block : Bool) (head : Ident) (args : Array Ident) : Syntax :=
  -- A token's range in a trace record ends after the token's text, so the first token starts at
  -- the start of `orig` and the last one ends at its end.
  let (first, last) : (String → Syntax) × (String → Syntax) :=
    match orig.getPos?, orig.getTailPos? with
    | some start, some stop =>
      (fun text => .atom (.synthetic start ⟨start.byteIdx + text.utf8ByteSize⟩) text,
       fun text => .atom (.synthetic ⟨stop.byteIdx - text.utf8ByteSize⟩ stop) text)
    | _, _ => (.atom .none, .atom .none)
  let ref := mkNullNode ((#[head] ++ args).map identArg)
  if block then
    let fence (tok : Syntax) := Syntax.node .none ``Lean.Doc.Parser.codeBlockFence #[tok]
    .node .none ``Lean.Doc.Parser.Block.codeblock #[
      fence (first "```"), mkNullNode #[mkCIdent ``extractedBlock, ref],
      .node .none ``Lean.Doc.Parser.versoCodeBlock #[mkNullNode], fence (last "```")]
  else
    .node .none ``Lean.Doc.Parser.Inline.role #[
      first "{", mkCIdent ``extractedInline, ref, .atom .none "}",
      mkNullNode #[.atom .none "["], mkNullNode, mkNullNode #[last "]"]]

/-! # Selection -/

/-- The view of {name}`stx` when it is a block or an inline. -/
def contentView? (stx : Syntax) : Option ContentView :=
  (BlockView.of ⟨stx⟩).map .block <|> (InlineView.of ⟨stx⟩).map .inline

/-- A piece of extracted syntax. -/
structure Piece where
  /-- The piece's syntax as written, without trailing whitespace. -/
  stx : Syntax
  /-- The piece with the pieces inside it replaced by placeholders, without trailing whitespace. -/
  view : ContentView
  priority : Nat
  /-- The piece's place in source order among the nodes of the directive's contents. -/
  order : Nat
  /-- The piece's place among the pieces, each of which comes after the pieces inside it. -/
  post : Nat
  /--
  The place among the pieces of the first piece inside the piece, or {name}`Piece.post` when there
  is none.
  -/
  firstInside : Nat
  /-- The name of the piece's definition or identifier. -/
  refName : Name

/-- Whether the piece {name}`p` is a block. -/
def Piece.isBlock (p : Piece) : Bool := p.view matches .block _

/-- The constant for an empty block or inline, as the piece {name}`p` is. -/
def Piece.empty (p : Piece) : Name :=
  if p.isBlock then ``Verso.Doc.Block.empty else ``Verso.Doc.Inline.empty

/-- The state of the selection: the next node's place in source order and the pieces found. -/
structure Selection where
  next : Nat := 0
  /-- The pieces, each after the pieces inside it. -/
  pieces : Array Piece := #[]

/--
Selects the pieces in {name}`stx` with {name}`select`, from the innermost out, and replaces each
with a placeholder. A node with a parse error isn't selected. {name}`nameOf` names a piece, and
{name}`refOf` gives the term that its placeholder refers to. The selector receives a node's syntax
as written, and a piece's view has placeholders in place of the pieces inside it. Both are without
trailing whitespace.
-/
partial def selectIn (select : ContentView → CallbackM (Option Nat))
    (nameOf : Syntax → Bool → Name) (refOf : Name → DocElabM (Ident × Array Ident))
    (stx : Syntax) : StateT Selection DocElabM Syntax := do
  let .node info kind args := stx | return stx
  let order := (← get).next
  let firstInside := (← get).pieces.size
  modify ({ · with next := order + 1 })
  let stx' := .node info kind (← args.mapM (selectIn select nameOf refOf))
  let some original := contentView? stx.unsetTrailing | return stx'
  let some priority ← CallbackM.runRestoringState (select original) | return stx'
  -- A node with a parse error isn't extracted.
  if stx.hasMissing then return stx'
  let some view := contentView? stx'.unsetTrailing | return stx'
  let block := view matches .block _
  let name := nameOf stx block
  modify fun s => { s with
    pieces := s.pieces.push {
      stx := stx.unsetTrailing, view, priority, order, post := s.pieces.size, firstInside
      refName := name } }
  let (head, args) ← refOf name
  return placeholder stx block head args

/-! # Elaboration -/

/-- The state of a directive's extraction after a piece or step, with the steps that it had. -/
structure SavedExtraction where
  /-- The prefix of the definitions and the names of the steps' results. -/
  stepKey : Option Name × Array Name
  /-- The extraction's state. -/
  state : Dynamic
deriving TypeName

/-- A piece of extracted syntax or a step, in the order of elaboration. -/
inductive Item where
  | piece (p : Piece)
  | step (i : Nat) (act : DocElabM Term)

/-- Adds the name info and the hover of the expander that a code block or a role names. -/
def addExpanderInfo : ContentView → DocElabM Unit
  | .block (.codeblock v) => do
    if let some name := v.name? then add "Code block" name (codeBlockExpandersFor ·)
  | .inline (.role v) => add "Role" v.name (roleExpandersFor ·)
  | _ => pure ()
where
  add {α} (what : String) (name : Ident)
      (expandersFor : Name → DocElabM (Array (α × Option String × Option SigDoc))) :
      DocElabM Unit := do
    let .ok [n] ← observing (realizeGlobalConstWithInfos name) | return
    if let some (_, doc?, sig?) := (← expandersFor n)[0]? then
      expanderDocHover name what n doc? sig?

/--
How the terms of the pieces and steps of one directive are named. With a prefix, they are
definitions; otherwise they are identifiers with Lean's reserved macro scope, which {lit}`let`s
around the directive's term bind to the terms.
-/
structure Names where
  /-- The prefix of the definitions' names. -/
  defs? : Option Name
  /-- The document reconstruction placeholder, which a piece's definition takes. -/
  placeholder? : Option Ident
  /-- The start of the directive. -/
  pos : Nat

/-- The name of the piece {name}`stx`, from its range. -/
def Names.piece (n : Names) (stx : Syntax) (block : Bool) : Name :=
  let base := match n.defs? with
    | some pre => pre ++ `extracted
    | none => (`extracted).num n.pos
  ((base.num (stx.getPos?.map (·.byteIdx) |>.getD 0)).num
    (stx.getTailPos?.map (·.byteIdx) |>.getD 0)).str (if block then "block" else "inline")

/-- The name of the step number {name}`i`. -/
def Names.step (n : Names) (i : Nat) : Name :=
  match n.defs? with
  | some pre => (pre ++ `step).num i
  | none => ((`extractedStep).num n.pos).num i

/-- The identifier for the name {name}`x`. -/
def Names.ident (n : Names) (x : Name) : DocElabM Ident := do
  match n.defs? with
  | some _ => return mkCIdent x
  | none => return mkIdent (addMacroScope (← getMainModule) x reservedMacroScope)

/--
The identifier for the result of the step number {name}`i`. Without definitions, it has a synthetic
position where the directive begins.
-/
def Names.stepIdent (n : Names) (i : Nat) : DocElabM Ident := do
  let x ← n.ident (n.step i)
  if n.defs?.isSome then return x
  return ⟨x.raw.setInfo (.synthetic ⟨n.pos⟩ ⟨n.pos⟩)⟩

/--
The names {name}`n` with the prefix of the definitions extended when needed, so that the environment
doesn't have a definition yet for the pieces {name}`pieces` or for the first {name}`steps` steps.

The environment has them when a directive around this one elaborates it again.
-/
def Names.free (n : Names) (pieces : Array Piece) (steps : Nat) : DocElabM Names := do
  let some base := n.defs? | return n
  let env ← getEnv
  let taken (n : Names) := (List.range steps).any (env.contains <| n.step ·) ||
    pieces.any fun p => env.contains (n.piece p.stx p.isBlock)
  let mut n := n
  let mut k := 0
  while taken n do
    k := k + 1
    n := { n with defs? := some ((base ++ `next).num k) }
  return n

/-- The term that a placeholder for the piece named {name}`x` refers to, as a head and arguments. -/
def Names.ref (n : Names) (x : Name) : DocElabM (Ident × Array Ident) := do
  return (← n.ident x, if n.defs?.isSome then n.placeholder?.toArray else #[])

/--
The order of elaboration of the pieces {name}`pieces` and the steps {name}`steps`: by descending
priority, and among equal priorities the pieces in source order and then the steps in their order.
-/
def inOrder (pieces : Array Piece) (steps : Array (Nat × DocElabM Term)) : Array Item :=
  let keyed := pieces.map (fun p => ((p.priority, 0, p.order), Item.piece p)) ++
    steps.mapIdx fun i (priority, act) => ((priority, 1, i), Item.step i act)
  let sorted := keyed.qsort fun ((p, k, i), _) ((p', k', i'), _) =>
    p > p' || (p == p' && (k < k' || (k == k' && i < i')))
  sorted.map (·.2)

/--
Compiles the definition of the piece {name}`p` with the term {name}`term`, with the piece's own
suppression of elaboration errors. When the term has an error, the error is logged and the
definition is empty.
-/
def compilePiece (genre : Term) (placeholder : Ident) (p : Piece) (term : Term) :
    DocElabM Unit := withRef p.stx do
  withChildErrorSettings (← childErrorSettings p.stx false) do
  let type ← if p.isBlock then ``(Verso.Doc.DocReconstruction $genre → Verso.Doc.Block $genre)
    else ``(Verso.Doc.DocReconstruction $genre → Verso.Doc.Inline $genre)
  let compiled ←
    try compileDefinition type p.refName (← `(fun $placeholder => $term)) (skipIfErrors := true)
    catch ex =>
      logException ex
      pure false
  unless compiled do
    discard <| compileDefinition type p.refName (← `(fun _ => $(mkCIdent p.empty)))

/--
Elaborates to the value of the first term, or to the second one when the first has an error. The
error is logged. With {lit}`suppressing`, the elaboration errors of the first term are suppressed,
and without it they aren't.
-/
scoped syntax (name := extractedOrEmpty)
  "extracted_or_empty% " ("suppressing ")? term:max term:max : term

open Term in
@[term_elab extractedOrEmpty, inherit_doc extractedOrEmpty]
public meta def elabExtractedOrEmpty : TermElab := fun stx expectedType? => do
  let `(extracted_or_empty% $[suppressing%$suppressing?]? $t $empty) := stx
    | throwUnsupportedSyntax
  let value ← instantiateMVars <|
    ← withTheReader Core.Context ({ · with suppressElabErrors := suppressing?.isSome }) <|
      withSynthesize <| elabTermEnsuringType t expectedType?
  if value.hasSyntheticSorry then elabTermEnsuringType empty expectedType? else return value

/--
The term {name}`body` inside a {lit}`let` for each step and each piece of {name}`items`, whose terms
are {name}`terms`. The steps are bound first, and each piece after the pieces inside it. Each
term is elaborated once. A piece's value is empty when its term has an error, which is
logged with the piece's own suppression of elaboration errors.
-/
def bindTerms (genre : Term) (names : Names) (items : Array Item) (terms : Array Term)
    (body : Term) : DocElabM Term := do
  let pairs := items.zip terms
  let steps := pairs.filterMap fun | (.step i _, t) => some (i, t) | _ => none
  let pieces := pairs.filterMap fun | (.piece p, t) => some (p, t) | _ => none
  -- A piece comes after the pieces inside it, whose identifiers its term contains.
  let inOrder := pieces.qsort (·.1.post < ·.1.post)
  let withPieces ← inOrder.foldrM (init := body) fun (p, t) acc => do
    let type ← if p.isBlock then ``(Verso.Doc.Block $genre) else ``(Verso.Doc.Inline $genre)
    let value ← if (← childErrorSettings p.stx false).suppressElabErrors then
        `(extracted_or_empty% suppressing $t $(mkCIdent p.empty))
      else `(extracted_or_empty% $t $(mkCIdent p.empty))
    `(let $(← names.ident p.refName) : $type := $value; $acc)
  steps.foldrM (init := withPieces) fun (i, t) acc => do
    `(let $(← names.stepIdent i) := $t; $acc)

/--
Elaborates the directive {name}`stx` with the extraction {name}`e`. The body's description is
elaborated with {name}`elabBody`, which returns the directive's term.
-/
public def runExtraction (e : Extraction) (stx : Syntax)
    (elabBody : ChildElaboration → DocElabM Term) : DocElabM Term := do
  let ctx ← readThe DocElabContext
  let genre : Term := ⟨ctx.genreSyntax⟩
  let pos := stx.getPos?.map (·.byteIdx) |>.getD 0
  let mut names : Names := {
    defs? := match ctx.docReconstructionPlaceholder with
      | some _ =>
        if ctx.childDefinitionPrefix.isAnonymous then none
        else some ((ctx.childDefinitionPrefix ++ `extraction).num pos)
      | none => none
    placeholder? := ctx.docReconstructionPlaceholder, pos }
  let run ← e.start
  let selectWith (names : Names) :=
    (e.contents.mapM fun b => selectIn e.select names.piece names.ref b.raw).run {}
  let mut (body, selection) ← selectWith names
  let free ← names.free selection.pieces run.steps.size
  if free.defs? != names.defs? then
    names := free
    (body, selection) ← selectWith names
  if let some tk := (← readThe Core.Context).cancelTk? then
    if ← tk.isSet then throwInterruptException
  let pieces := selection.pieces
  let mut named : NameSet := {}
  for p in pieces do
    if named.contains p.refName then
      throwErrorAt stx "A block or inline occurs more than once in the contents of this directive \
        with extraction. Each node of the contents occurs once, at a position of its own."
    named := named.insert p.refName
  let stepNames ← run.steps.mapIdxM fun i _ => names.stepIdent i
  -- A piece's term depends on the steps that it receives, so a saved state is restored only with
  -- the same steps.
  let stepKey := (names.defs?, stepNames.map (·.getId))
  let localState : LocalState := {
    save := return Dynamic.mk { stepKey, state := ← run.save : SavedExtraction }
    restore := fun d => match d.get? SavedExtraction with
      | some saved => if saved.stepKey == stepKey then run.restore saved.state else pure false
      | none => pure false }
  let items := inOrder pieces run.steps
  let own : ChildErrorSettings := {
    suppressElabErrors := (← readThe Core.Context).suppressElabErrors
    inParseErrorRecovery := ctx.inParseErrorRecovery }
  let progressRange? := stx.getRange?
  -- The steps and the body run with the directive as their reference. Their syntax ends where the
  -- directive does, so that they are reused only when the directive's range and the place of its
  -- end are unchanged.
  let span : Syntax := match stx.getPos?, stx.getTailPos? with
    | some start, some stop => .atom (.synthetic start stop) "directive"
    | _, _ => mkNullNode
  -- Without definitions for the pieces and steps, the children inside them have none either, and
  -- their terms refer to the variables of the steps and of the pieces inside them.
  let prefixFor (pre : Name) : Name := if names.defs?.isSome then pre else .anonymous
  let pieceIdents ← pieces.mapM (names.ident ·.refName)
  let childLetVariables (first stop : Nat) :=
    if names.defs?.isSome then ctx.childLetVariables
    else ctx.childLetVariables ++ stepNames ++ pieceIdents.extract first stop
  let itemChildren ← items.mapIdxM fun index item => do
    match item with
    | .piece p => return {
        -- A piece is reused only when its view, with the placeholders and names of the pieces
        -- inside it, is the same as well.
        child := {
          stx := mkNullNode #[p.stx, p.view.stx]
          errorSettings := ← childErrorSettings p.stx false, index
          progressRange? := p.stx.getRange? (canonicalOnly := true) }
        nonIncremental := true
        act := fun _ _ =>
          withTheReader DocElabContext
            ({ · with
              childDefinitionPrefix := prefixFor p.refName
              childLetVariables := childLetVariables p.firstInside p.post }) <|
          withRef p.stx do
            traceExtractionRecord p.stx index
            addExpanderInfo p.view
            -- `run.elabExtracted` sets the state only when it returns a term.
            elabOrEmpty p.empty (run.elabExtracted stepNames p.view)
        : OrderedChild }
    | .step i act => return {
        child := {
          stx := mkNullNode #[mkAtom "step", Syntax.mkNumLit (toString i), span]
          errorSettings := own, index, progressRange? }
        nonIncremental := true
        act := fun _ _ => withRef stx do
          traceExtractionRecord stx index (step? := some i)
          let term ← act
          if names.defs?.isSome then
            discard <| compileDefinition (← `(_)) (names.step i) term
          return term }
  let definitions : Array OrderedChild := match names.placeholder?, names.defs? with
    | some placeholder, some _ =>
      if pieces.isEmpty then #[] else #[{
        child := {
          stx := mkNullNode #[mkAtom "definitions"], errorSettings := own
          index := items.size, progressRange? }
        nonIncremental := true
        act := fun _ before => do
          let terms := (items.zip before).filterMap fun
            | (.piece p, t) => some (p, t)
            | _ => none
          for (p, t) in terms.qsort (·.1.post < ·.1.post) do
            compilePiece genre placeholder p t
          `(()) }]
    | _, _ => #[]
  let bodyChild : OrderedChild := {
    child := {
      stx := mkNullNode #[(mkNullNode body).unsetTrailing, span], errorSettings := own
      index := items.size + definitions.size
      progressRange? }
    nonIncremental := false
    act := fun bodyStx before =>
      withTheReader DocElabContext
          ({ · with
            childDefinitionPrefix := (names.defs?.map (· ++ `body)).getD .anonymous
            childLetVariables := childLetVariables 0 pieces.size }) <|
        withRef stx do
        let term ← elabBody (← run.body (bodyStx[0].getArgs.map (⟨·⟩)))
        if names.defs?.isSome then return term
        bindTerms genre names items before term }
  let terms ← runChildrenInOrder (itemChildren ++ definitions |>.push bodyChild)
    (local? := some localState)
  let some term := terms.back?
    | throwError "The body of a directive with extraction has no term"
  return term
