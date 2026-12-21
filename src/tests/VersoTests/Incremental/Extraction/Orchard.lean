/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import all Verso.Doc.Elab.CallbackM
public meta import VersoTests.Incremental.DocsCommandSnapshots
public meta import VersoTests.Incremental.Children.Reuse

set_option doc.verso true

/-!
A directive with extraction for the tests of extraction, and helpers that elaborate documents with
it.

The directive {lit}`orchard` extracts the code blocks {lit}`seed`, the roles {lit}`fruit`, and, when
it is asked to, the paragraphs that begin with {lit}`Whole`. A number argument of a code block or
role is its priority. Each piece logs the time at which it is elaborated and the labels of the
pieces and steps before it, which the directive's state collects.
-/

namespace Verso.Tests.Incremental.Extraction.Orchard

open Lean Elab Command Language Verso.Doc.Elab
open Lean.Doc (ArgView ArgValView)
open Verso.ArgParse
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput elabInputWith serverOptions waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt withoutTimes)

/-- The state of an {lit}`orchard`: the labels of its pieces and steps in the order they ran. -/
public meta structure Tally where
  labels : Array String := #[]
deriving TypeName

/-- The configuration of an {lit}`orchard`. -/
public structure OrchardConfig where
  /-- The priority of paragraphs that begin with {lit}`Whole`, which are extracted only with it. -/
  whole : Option Nat
  /-- The priority of the first step, which exists only with it. -/
  first : Option Nat
  /-- The priority of the second step, which exists only with it. -/
  second : Option Nat
  /-- Whether the first step throws. -/
  broken : Bool
  /-- Whether the body begins with a paragraph that shows the final state. -/
  tally : Bool
  /-- Whether the steps and the body log the kind of their reference. -/
  refs : Bool

public meta instance : FromArgs OrchardConfig DocElabM where
  fromArgs := OrchardConfig.mk <$> .named `whole .nat true <*> .named `first .nat true <*>
    .named `second .nat true <*> .flag `broken false <*> .flag `tally true <*> .flag `refs false

/-- The number among the arguments {name}`args`, or 0. -/
meta def priorityOf (args : Array (TSyntax ``Lean.Doc.Parser.arg)) : Nat :=
  args.findSome? (fun a => match ArgView.of a with
    | some (.anon _ v) => match ArgValView.of v with
      | some (.num _ n) => some n
      | _ => none
    | _ => none) |>.getD 0

/-- The text of the inlines {name}`inlines`. -/
meta def textOf (inlines : Array Syntax) : DocElabM String :=
  return inlinesToString (← getEnv) inlines

/-- Logs the message {lit}`the selector ran`. -/
meta def logSelectorRanMessage : CallbackM Unit := ⟨logInfo "the selector ran"⟩

/-- Whether the paragraph's first inline is text that begins with {lit}`Whole`. -/
meta def isWhole (v : Lean.Doc.ParaView) : CallbackM Bool := do
  let some first := v.content[0]? | return false
  return (inlinesToString (← CallbackM.getEnv) #[first.raw]).startsWith "Whole"

/--
Selects the code blocks {lit}`seed` and the roles {lit}`fruit` with the priority of their number
argument, and the paragraphs that begin with {lit}`Whole` with the priority {name}`whole?`. At a
code block it logs a message.
-/
public meta def select (whole? : Option Nat) : Incremental.ContentView → CallbackM (Option Nat)
  | .block (.codeblock v) => do
    logSelectorRanMessage
    return if v.name?.any (·.getId == `seed) then some (priorityOf v.args) else none
  | .inline (.role v) =>
    return if v.name.getId == `fruit then some (priorityOf v.args) else none
  | .block (.para v) => do
    let some p := whole? | return none
    return if ← isWhole v then some p else none
  | _ => return none

/--
Logs the time at which the piece or step {name}`label` runs and the labels before it, and adds
{name}`label` to the state.
-/
meta def tally (label : String) : StateT Tally DocElabM Unit := do
  logInfo m!"{label} stamped at {← IO.monoNanosNow}"
  logInfo m!"{label} sees {(← get).labels}"
  modify fun s => { s with labels := s.labels.push label }

/-- The term of {name}`label` followed by the first step's result, if there is a step. -/
meta def labelTerm (steps : Array Ident) (label : String) : DocElabM Term := do
  match (steps[0]? : Option Ident) with
  | some s => ``($(quote label) ++ " with " ++ $s)
  | none => ``($(quote label))

/--
Elaborates a piece of an {lit}`orchard`. A code block whose label begins with {lit}`fail` throws
after it has changed the state, one whose label begins with {lit}`bad` has a term that doesn't
elaborate, and one whose label is {lit}`check` and a name logs whether the name is defined.
-/
public meta def elabPiece (steps : Array Ident) :
    Incremental.ContentView → StateT Tally DocElabM Term
  | .block (.codeblock v) => do
    let label := v.content.getVersoCodeBlock.trimAscii.copy
    tally label
    if label.startsWith "fail" then throwError "the seed {label} fails"
    if label.startsWith "bad" then return ← ``(Verso.Doc.Block.code (5 : Nat))
    if let some name := label.dropPrefix? "check " then
      logInfo m!"{name} is defined: {(← getEnv).contains name.toName}"
    ``(Verso.Doc.Block.code $(← labelTerm steps label))
  | .inline (.role v) => do
    let label ← textOf (v.content.map (·.raw))
    tally label
    ``(Verso.Doc.Inline.code $(← labelTerm steps label))
  | .block (.para v) => do
    tally "whole"
    let inlines : Array Term ← v.content.mapM (liftM <| elabInline ·)
    ``(Verso.Doc.Block.para #[$inlines,*])
  | _ => throwUnsupportedSyntax

/-- Logs the kind of the reference as {lit}`<who> has the reference <kind>`, at the reference. -/
meta def logReferenceKind (who : String) : DocElabM Unit := do
  logInfo m!"{who} has the reference {(← getRef).getKind}"

/--
A step that logs as {name}`tally` does and returns its label with the state's size. With
{name}`broken`, it throws. With {name}`refs`, it logs its reference as {name}`logReferenceKind`
does.
-/
meta def step (label : String) (broken refs : Bool) (priority : Nat) : Incremental.Step Tally where
  priority
  run := do
    tally label
    if refs then logReferenceKind label
    if broken then throwError "the {label} fails"
    ``($(quote s!"{label} result after {(← get).labels.size - 1}"))

/--
An {lit}`orchard`'s body: the blocks, after a paragraph with the final state when {name}`tally` is
true. With {name}`refs`, it logs its reference as {name}`logReferenceKind` does.
-/
public meta def body (tally : Bool) (s : Tally) (blocks : Array Lean.Doc.VersoBlock)
    (refs := false) : DocElabM Incremental.ChildrenThen := do
  if refs then logReferenceKind "the body"
  return Incremental.elabChildrenThen blocks fun xs =>
    if tally then
      ``(Verso.Doc.Block.concat
        (#[Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote s!"tally {s.labels}")]] ++ $xs))
    else ``(Verso.Doc.Block.concat $xs)

/-- A directive that extracts code blocks, roles and, when asked, paragraphs. -/
@[directive]
public meta def orchard : IncrementalDirectiveExpanderOf OrchardConfig
  | cfg, contents =>
    let steps := #[("first step", cfg.broken, cfg.first), ("second step", false, cfg.second)]
      |>.filterMap fun (label, broken, p?) => p?.map (step label broken cfg.refs)
    return Incremental.extractThen contents (select cfg.whole) {} elabPiece
      (body cfg.tally (refs := cfg.refs)) steps

/-- A code block that an {name}`orchard` extracts. -/
@[code_block]
public meta def seed : CodeBlockExpanderOf Unit
  | (), _ => throwError "A seed is used only inside an orchard"

/-- A role that an {name}`orchard` extracts. -/
@[role]
public meta def fruit : RoleExpanderOf Unit
  | (), _ => throwError "A fruit is used only inside an orchard"

/-- A directive whose children discard their changes to the environment. -/
@[directive]
public meta def cellar : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents (fun xs => ``(Verso.Doc.Block.concat $xs))
      (withoutModifyingEnv := true)

/-- A directive whose children discard their changes to the environment when it has more than one. -/
@[directive]
public meta def selective : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents (fun xs => ``(Verso.Doc.Block.concat $xs))
      (withoutModifyingEnv := contents.size > 1)

/-- A code block that elaborates as an {lit}`orchard`'s {lit}`seed` does without a step. -/
@[code_block]
public meta def sprout : CodeBlockExpanderOf Unit
  | (), str => ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock.trimAscii.copy))

/-- A role that elaborates as an {lit}`orchard`'s {lit}`fruit` does without a step. -/
@[role]
public meta def bud : RoleExpanderOf Unit
  | (), inlines => do
    ``(Verso.Doc.Inline.code $(quote (inlinesToString (← getEnv) (inlines.map (·.raw)))))

/-- A directive whose value is its children's blocks. -/
@[directive]
public meta def thicket : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents fun xs => ``(Verso.Doc.Block.concat $xs)

/-- The configuration of a {lit}`hedge`. -/
public structure HedgeConfig where
  /-- How many times the contents are elaborated. -/
  times : Nat

public meta instance : FromArgs HedgeConfig DocElabM where
  fromArgs := HedgeConfig.mk <$> .namedD `times .nat 1

/--
A directive that elaborates its contents {name}`HedgeConfig.times` times with {name}`elabBlock`
and keeps the blocks of the last time. Its children share its prefix of definitions.
-/
@[directive]
public meta def hedge : DirectiveExpanderOf HedgeConfig
  | cfg, contents => do
    let mut xs := #[]
    for _ in [0:cfg.times] do
      xs ← contents.mapM elabBlock
    ``(Verso.Doc.Block.concat #[$xs,*])

/-- A directive with extraction whose body is itself an extraction, which is an error. -/
@[directive]
public meta def nursery : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.extractThen contents (select none) {} elabPiece fun _ blocks =>
      return Incremental.extractThen blocks (select none) ({} : Tally) elabPiece (body false)

/--
A directive with extraction that extracts block quotes with priority 1 and the roles {lit}`fruit`
with priority 0. A block quote's term contains the blocks of its children.
-/
@[directive]
public meta def quotesBeforeFruit : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let select : Incremental.ContentView → CallbackM (Option Nat)
      | .block (.blockquote _) => pure (some 1)
      | .inline (.role v) => pure (if v.name.getId == `fruit then some 0 else none)
      | _ => pure none
    let elabQuoteOrFruit (_ : Array Ident) : Incremental.ContentView → StateT Tally DocElabM Term
      | .block (.blockquote v) => do
        ``(Verso.Doc.Block.blockquote $(← Incremental.elabChildren v.content))
      | _ => ``(Verso.Doc.Inline.text "picked")
    return Incremental.extractThen contents select {} elabQuoteOrFruit (body false)

/--
A directive with extraction that extracts the code blocks {lit}`seed`, the roles {lit}`fruit`, and
the paragraphs that contain a role {lit}`fruit`, which have the priority 0.
-/
@[directive]
public meta def fruitParagraphs : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let hasFruit (v : Lean.Doc.ParaView) := v.content.any fun i =>
      (Lean.Doc.InlineView.of i).any fun | .role r => r.name.getId == `fruit | _ => false
    let selectWithParagraphs : Incremental.ContentView → CallbackM (Option Nat)
      | .block (.para v) => pure (if hasFruit v then some 0 else none)
      | v => select none v
    return Incremental.extractThen contents selectWithParagraphs {} elabPiece (body true)

/-- A directive that defines {lit}`sapling` for its children and removes it after them. -/
@[directive]
public meta def greenhouse : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let env ← getEnv
    addDecl <| Declaration.defnDecl {
      name := `sapling, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0
      hints := .abbrev, safety := .safe }
    return Incremental.elabChildrenThen contents (fun xs => ``(Verso.Doc.Block.concat $xs))
      (cleanup := setEnv env) (withoutModifyingEnv := true)

/--
A directive with extraction that has a step for each paragraph of its contents and extracts the
roles {lit}`fruit`. A piece's term is the number of steps that it receives.
-/
@[directive]
public meta def stepPerParagraph : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let paragraphs := contents.filter fun b => (Lean.Doc.BlockView.of b).any (· matches .para _)
    let steps : Array (Incremental.Step Tally) := paragraphs.map fun _ => { run := ``("step") }
    let select : Incremental.ContentView → CallbackM (Option Nat)
      | .inline (.role v) => return if v.name.getId == `fruit then some 0 else none
      | _ => return none
    return Incremental.extractThen contents select {}
      (fun names _ => ``(Verso.Doc.Inline.text $(quote s!"steps: {names.size}")))
      (fun _ blocks => body false {} blocks) steps

/--
A directive with extraction that extracts the code blocks {lit}`seed`. A piece's term shows the
trailing whitespace of the syntax that it receives and of its reference. The body logs the trailing
whitespace of its last block, and a code block that shows it comes first.
-/
@[directive]
public meta def showsTrailingWhitespace : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let trailing (stx : Syntax) := (stx.getTrailing?.map (·.toString)).getD "none"
    let select : Incremental.ContentView → CallbackM (Option Nat)
      | .block (.codeblock v) => return if v.name?.any (·.getId == `seed) then some 0 else none
      | _ => return none
    return Incremental.extractThen contents select ({} : Tally)
      (fun _ v => do
        let shown := s!"trailing: {repr (trailing v.stx)}, reference: {repr (trailing (← getRef))}"
        ``(Verso.Doc.Block.code $(quote shown)))
      (fun _ blocks => do
        let shown := s!"body: {repr ((blocks.back?.map (trailing ·.raw)).getD "none")}"
        logInfo shown
        return Incremental.elabChildrenThen blocks fun xs =>
          ``(Verso.Doc.Block.concat (#[Verso.Doc.Block.code $(quote shown)] ++ $xs)))

/-- The configuration of a {lit}`usesChildrenTimes`. -/
public structure UsesChildrenTimesConfig where
  /-- How many times the body's term contains the array of its children. -/
  uses : Nat
  /-- Whether the contents are given to the extraction twice. -/
  twice : Bool

public meta instance : FromArgs UsesChildrenTimesConfig DocElabM where
  fromArgs := UsesChildrenTimesConfig.mk <$> .namedD `uses .nat 1 <*> .flag `twice false

/--
An {lit}`orchard` without steps whose body's term contains the array of its children
{name}`UsesChildrenTimesConfig.uses` times. With {name}`UsesChildrenTimesConfig.twice`, the
extraction receives the contents twice.
-/
@[directive]
public meta def usesChildrenTimes : IncrementalDirectiveExpanderOf UsesChildrenTimesConfig
  | cfg, contents =>
    let contents := if cfg.twice then contents ++ contents else contents
    return Incremental.extractThen contents (select none) {} elabPiece fun _ blocks =>
      return Incremental.elabChildrenThen blocks fun xs =>
        ``(Verso.Doc.Block.concat (Array.flatten #[$(Array.replicate cfg.uses xs),*]))

/--
A directive with extraction that extracts paragraphs with priority 1 and, when it has more than one
child, the roles {lit}`bud` with priority 0. A piece elaborates the inlines that it receives.
-/
@[directive]
public meta def paragraphsAndBudsWhenManyChildren : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    let select : Incremental.ContentView → CallbackM (Option Nat)
      | .block (.para _) => pure (some 1)
      | .inline (.role v) =>
        pure (if v.name.getId == `bud && contents.size > 1 then some 0 else none)
      | _ => pure none
    let elabParagraphOrBud (_ : Array Ident) :
        Incremental.ContentView → StateT Tally DocElabM Term
      | .block (.para v) => do
        let inlines : Array Term ← v.content.mapM (liftM <| elabInline ·)
        ``(Verso.Doc.Block.para #[$inlines,*])
      | .inline v => liftM <| elabInline ⟨v.stx⟩
      | _ => throwUnsupportedSyntax
    return Incremental.extractThen contents select {} elabParagraphOrBud (body false)

/-- A {lit}`#docs` document with the given blocks, which can use the directives of this module. -/
public meta def docs (blocks : String) : String :=
  s!"open Verso.Tests.Incremental.Children.Reuse Verso.Tests.Incremental.Extraction.Orchard\n\n\
    #docs (Verso.Doc.Genre.none) trees \"Trees\" :=\n:::::::\n{blocks}:::::::\n\n\
    #eval trees.toPart\n"

/--
Elaborates {name}`old` and then {name}`new` with the old snapshots, and returns the messages that
the snapshots report after each.
-/
public meta def elabEdit (old new : String) :
    CommandElabM (Array (Position × String) × Array (Position × String)) := do
  let before ← elabInput old none
  let beforeTree := toSnapshotTree before.initialSnap
  waitForAll beforeTree
  let after ← elabInput new (some before)
  let afterTree := toSnapshotTree after.initialSnap
  waitForAll afterTree
  return (← reportedAt beforeTree, ← reportedAt afterTree)

/-- The state and the messages of {name}`input` elaborated once in the language server. -/
public meta def elabState (input : String) :
    CommandElabM (IncrementalState × Array (Position × String)) := do
  let st ← elabInput input none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return (st, ← reportedAt tree)

/-- The messages of {name}`input` elaborated once in the language server. -/
public meta def elabOnce (input : String) : CommandElabM (Array (Position × String)) :=
  return (← elabState input).2

/-- The time logged for {name}`label`, if it is logged once. -/
public meta def timeOf (messages : Array (Position × String)) (label : String) : Option String :=
  match messages.filterMap (·.2.dropPrefix? s!"{label} stamped at " |>.map (·.copy)) with
  | #[t] => some t
  | _ => none

/-- The labels of {name}`labels` that log the same time in {name}`before` and {name}`after`. -/
public meta def reusedAmong (before after : Array (Position × String)) (labels : List String) :
    List String :=
  labels.filter fun l => match timeOf before l, timeOf after l with
    | some t, some t' => t == t'
    | _, _ => false

/-- What the piece or step {name}`label` saw before it, as it logs it. -/
public meta def seenBy (messages : Array (Position × String)) (label : String) : Option String :=
  messages.findSome? (·.2.dropPrefix? s!"{label} sees " |>.map (·.copy))

/-- The document's value, as {lit}`#eval` reports it. -/
public meta def valueOf (messages : Array (Position × String)) : Option String :=
  messages.findSome? fun (_, m) => if m.contains "Verso.Doc.Part.mk" then some m else none

/-- The messages of {name}`input` elaborated as on the command line, sorted, without times. -/
public meta def elabCommandLine (input : String) : CommandElabM (Array (Nat × String)) := do
  let opts := (← serverOptions).setBool `internal.cmdlineSnapshots true
  let st ← elabInputWith opts input none
  let tree := toSnapshotTree st.initialSnap
  waitForAll tree
  return sorted (withoutTimes (← reportedAt tree))
where
  sorted (messages : Array (Nat × String)) : Array (Nat × String) :=
    messages.qsort fun (l, m) (l', m') => l < l' || (l == l' && m < m')

/--
Whether {name}`messages`, without the logged times, are those of {name}`input` elaborated as on the
command line.
-/
public meta def sameAsCommandLine (messages : Array (Position × String)) (input : String) :
    CommandElabM Bool := do
  let strip (ms : Array (Nat × String)) := ms.map fun (l, m) =>
    (l, (m.splitOn " stamped at ")[0]?.getD m)
  return strip (elabCommandLine.sorted (withoutTimes messages)) ==
    strip (← elabCommandLine input)
