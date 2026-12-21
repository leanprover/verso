/-
Copyright (c) 2023-2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Json.Basic
public import Lean.Data.Lsp.LanguageFeatures
public import Lean.Server.CodeActions.Basic
import Lean.Data.Lsp
import Lean.Server

public meta import Verso.Doc.Elab.Basic
import Verso.Method
import Verso.Doc.Elab.Monad
import Lean.DocString.Syntax
public meta import Verso.Hover
public meta import Verso.Doc.PointOfInterest
meta import Verso.Doc.SemanticTokens
meta import Verso.Doc.SemanticTokens.EmbeddedSyntax
public meta import Lean.Server.FileWorker.SemanticHighlighting
public meta import Verso.Doc.Name
public meta import Verso.Doc.Concrete.Environment
public meta import VersoUtil.InfoTree

namespace Verso.Lsp

open Verso.Doc.Elab (DocListInfo DocRefInfo TOC)
open Verso.Doc (PointOfInterest EmbeddedLeanSyntax addSemanticTokens)
open Verso.Hover
open Lean.Doc
open Lean.Doc.Parser

open Lean


open Lean Server in
/--
Runs `act` to handle a request. If the result satisfies `accept`, then it is returned.

If the result does not satisfy request, then it is handled by the prior response `resp`. If it
fails, then the error is logged and `resp` is used.
-/
meta def withFallbackAs (accept : α → Bool) (resp : RequestTask α) (act : RequestM α) : RequestM (RequestTask α) := do
  RequestM.bindTaskCostly (← act.asTask) fun
    | .error e => do
      (← read).hLog.putStrLn s!"Doc LSP request failed: {e.message}"
      pure resp
    | .ok v =>
      if accept v then pure (.pure v)
      else pure resp

meta defmethod Syntax.containsPos (s : Syntax) (p : String.Pos.Raw) : Bool :=
  match span s.getHeadInfo, span s.getTailInfo with
  | some (start, _), some (_, stop) => p >= start && p < stop
  | _, _ => false
where
  span : SourceInfo → Option (String.Pos.Raw × String.Pos.Raw)
    | .original (pos := start) (endPos := stop) .. => some (start, stop)
    | .synthetic (pos := start) (endPos := stop) .. => some (start, stop)
    | _ => none

meta defmethod Syntax.lspRange (text : FileMap) (s : Syntax) : Option Lsp.Range :=
  match span s.getHeadInfo, span s.getTailInfo with
  | some (start, _), some (_, stop) => some ⟨text.utf8PosToLspPos start, text.utf8PosToLspPos stop⟩
  | _, _ => none
where
  span : SourceInfo → Option (String.Pos.Raw × String.Pos.Raw)
    | .original (pos := start) (endPos := stop) .. => some (start, stop)
    | .synthetic (pos := start) (endPos := stop) .. => some (start, stop)
    | _ => none


open Lean.Lsp in
meta instance : FromJson DocumentHighlightKind where
  fromJson?
    | 1 => pure DocumentHighlightKind.text
    | 2 => pure DocumentHighlightKind.read
    | 3 => pure DocumentHighlightKind.write
    | n => throw s!"Expected 1, 2, or 3, got {n}"

meta section
deriving instance FromJson for Lean.Lsp.DocumentHighlight
end

meta instance : FromJson Lean.Lsp.SymbolKind where
  fromJson? v := open Lean.Lsp in do
    let .num i := v | throw "expected number"
    match i with
    | 1 => pure SymbolKind.file
    | 2 => pure SymbolKind.module
    | 3 => pure SymbolKind.namespace
    | 4 => pure SymbolKind.package
    | 5 => pure SymbolKind.class
    | 6 => pure SymbolKind.method
    | 7 => pure SymbolKind.property
    | 8 => pure SymbolKind.field
    | 9 => pure SymbolKind.constructor
    | 10 => pure SymbolKind.enum
    | 11 => pure SymbolKind.interface
    | 12 => pure SymbolKind.function
    | 13 => pure SymbolKind.variable
    | 14 => pure SymbolKind.constant
    | 15 => pure SymbolKind.string
    | 16 => pure SymbolKind.number
    | 17 => pure SymbolKind.boolean
    | 18 => pure SymbolKind.array
    | 19 => pure SymbolKind.object
    | 20 => pure SymbolKind.key
    | 21 => pure SymbolKind.null
    | 22 => pure SymbolKind.enumMember
    | 23 => pure SymbolKind.struct
    | 24 => pure SymbolKind.event
    | 25 => pure SymbolKind.operator
    | 26 => pure SymbolKind.typeParameter
    | _ => throw s!"didn't understand {i}"

meta section
deriving instance FromJson for Lean.Lsp.DocumentSymbolAux
end

open Lean Lsp in
set_option linter.unusedVariables false in -- it doesn't like the `inst` name here
meta partial def symFromJson? (j : Json) : Except String DocumentSymbol := do
  let fromJ : {α : _} → [inst : FromJson α] → FromJson (Lean.Lsp.DocumentSymbolAux α) := inferInstance
  DocumentSymbol.mk <$> @FromJson.fromJson? _ (fromJ (inst:=⟨symFromJson?⟩)) j

meta instance : FromJson Lean.Lsp.DocumentSymbol where
  fromJson? := symFromJson?

meta partial instance : FromJson Lean.Lsp.DocumentSymbolResult where
  fromJson? j := do
    let .arr elts := j
      | throw "expected array"
    let syms ← elts.mapM fromJson?
    pure ⟨syms⟩


/--
The link and footnote definitions and uses in the info trees found in `snaps`, each with the syntax
of its label.
-/
meta def docRefs (snaps : List Lean.Server.Snapshots.Snapshot) : Array (Syntax × DocRefInfo) :=
  snaps.foldl (init := #[]) fun acc snap =>
    snap.infoTree.foldInfo (init := acc) fun _ctxt info acc =>
      match info with
      | .ofCustomInfo ⟨stx, data⟩ =>
        if let some i := data.get? DocRefInfo then acc.push (stx, i) else acc
      | _ => acc

/--
All the custom info data of type `α` in `snap` whose syntax contains `pos`, paired with its syntax.
-/
meta def customInfoAt (α : Type) [TypeName α] (snap : Lean.Server.Snapshots.Snapshot)
    (pos : String.Pos.Raw) : Array (Syntax × α) :=
  Verso.foldCustomInfoAt α snap.cmdState.infoState pos (init := #[]) fun stx x acc =>
    if stx.containsPos pos then acc.push (stx, x) else acc

/-- The link and footnote definitions and uses in `snap` whose labels contain `pos`. -/
meta def docRefsAt (snap : Lean.Server.Snapshots.Snapshot) (pos : String.Pos.Raw) :
    Array (Syntax × DocRefInfo) :=
  customInfoAt DocRefInfo snap pos

/--
Every link and footnote definition and use that has been recorded so far in the state of the
`#doc` or `#docs` document in `env`. Each is paired with the syntax of its label at that location.
-/
meta def envDocRefs (env : Environment) : Array (Syntax × DocRefInfo) := Id.run do
  let st := Verso.Doc.Concrete.docEnvironmentExt.getState env
  let documentPos? := st.partState.documentPos?
  let mut out := #[]
  for (label, d) in st.partState.linkDefs do
    out := out.push (d.labelStx.raw, { kind := .link, label, documentPos?, isDef := true })
  for (label, d) in st.partState.footnoteDefs do
    out := out.push (d.labelStx.raw, { kind := .footnote, label, documentPos?, isDef := true })
  for (label, uses) in st.docState.linkRefs do
    for use in uses.useSites do
      out := out.push (use, { kind := .link, label, documentPos?, isDef := false })
  for (label, uses) in st.docState.footnoteRefs do
    for use in uses.useSites do
      out := out.push (use, { kind := .footnote, label, documentPos?, isDef := false })
  return out

open Lean Server RequestM in
/--
The definitions and uses of the links and footnotes in `here`, in source order. The entries of
`here` are from the snapshot `snap`. Each source range appears once in the result.
-/
meta def relatedDocRefs (snap : Lean.Server.Snapshots.Snapshot) (here : Array (Syntax × DocRefInfo)) :
    RequestM (Array (Syntax × DocRefInfo)) := do
  if here.isEmpty then return #[]
  let (snaps, _, _) ← (← readDoc).cmdSnaps.getFinishedPrefix
  let env := snaps.getLast?.getD snap |>.env
  let envDocumentPos? := (Verso.Doc.Concrete.docEnvironmentExt.getState env).partState.documentPos?
  let refs :=
    if envDocumentPos?.isSome && here.any (·.2.documentPos? == envDocumentPos?) then envDocRefs env
    else docRefs [snap]
  -- The definitions and uses under the cursor are always included. A block that fails leaves its
  -- definitions and uses out of the environment.
  let related := here ++ refs.filter fun (_, r) => here.any (·.2.sameRef r)
  let mut seen : Std.HashSet (Option String.Pos.Raw × Option String.Pos.Raw) := {}
  let mut out := #[]
  for (stx, r) in related do
    let span := (stx.getPos?, stx.getTailPos?)
    unless seen.contains span do
      seen := seen.insert span
      out := out.push (stx, r)
  return out.mergeSort fun (s1, _) (s2, _) => s1.getPos?.getD 0 ≤ s2.getPos?.getD 0

open Lean Server Lsp RequestM in
meta def handleRefs (params : ReferenceParams) (prev : RequestTask (Array Location)) : RequestM (RequestTask (Array Location)) := do
  let doc ← readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos params.position
  bindWaitFindSnap doc (·.endPos + ' ' >= pos) (notFoundX := pure prev) fun snap => do
    withFallbackAs (!·.isEmpty) prev <| do
      let related ← relatedDocRefs snap (docRefsAt snap pos)
      return related.filterMap fun (stx, _) =>
        stx.lspRange text |>.map ({uri := params.textDocument.uri, range := ·})

open Lean Server Lsp RequestM in
meta partial def handleHl (params : DocumentHighlightParams) (prev : RequestTask DocumentHighlightResult) : RequestM (RequestTask DocumentHighlightResult) := do
  let doc ← readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos params.position
  bindWaitFindSnap doc (·.endPos + ' ' >= pos) (notFoundX := pure prev) fun snap =>
    withFallbackAs (!·.isEmpty) prev <| do
      let lists := customInfoAt DocListInfo snap pos |>.map (·.2)
      let related ← relatedDocRefs snap (docRefsAt snap pos)
      if lists.isEmpty && related.isEmpty then
        if let some hls := syntactic text pos snap.stx then
          return hls.filterMap (fun stx : Syntax => stx.lspRange text) |>.map ({range := · : DocumentHighlight})
        else
          return #[]
      else
        let mut hls := #[]
        for ⟨bulletStxs, _⟩ in lists do
          for s in bulletStxs do
            if let some range := s.lspRange text then
              hls := hls.push {range : DocumentHighlight}
        for (s, _) in related do
          if let some range := s.lspRange text then
            hls := hls.push {range : DocumentHighlight}
        pure hls
where
  -- Unfortunately, VS Code doesn't do the right thing, so many of these highlights don't work there:
  --   https://github.com/microsoft/vscode/issues/127007
  -- Tested in Emacs and the problem isn't server side.
  syntactic (text : FileMap) (pos : String.Pos.Raw) (stx : Syntax) : Option (Array Syntax) := do
    if includes stx pos |>.getD true then
      if let some (toHighlight, alsoTriggers) := delimiters stx then
        if (toHighlight ++ alsoTriggers).any (fun s => (includes s pos).getD false) then
          return toHighlight
      if let .node _ _ contents := stx then
        for s in contents do
          if let some r := syntactic text pos s then return r
    failure

  /--
  An element's delimiters, which are highlighted together, paired with the syntax that highlights
  them without being highlighted itself.
  -/
  delimiters (stx : Syntax) : Option (Array Syntax × Array Syntax) :=
    match BlockView.of ⟨stx⟩ with
    | some (.directive v) => some (#[v.opener, v.closer], #[])
    | some (.codeblock v) => some (#[v.openFence, v.closeFence], #[])
    | some (.metadata v) => some (#[v.opener, v.closer], #[])
    | _ =>
      match InlineView.of ⟨stx⟩ with
      | some (.math v) => some (#[v.marker, v.code.opener, v.code.closer], #[])
      | some (.code v) => some (#[v.opener, v.closer], #[])
      | some (.emph v) => some (#[v.opener, v.closer], #[])
      | some (.bold v) => some (#[v.opener, v.closer], #[])
      | some (.footnote v) => some (#[v.opener, v.closer], #[])
      | some (.link v) => some (#[v.opener, v.closer] ++ targetDelimiters v.target, #[])
      | some (.image v) => some (#[v.opener, v.closer] ++ targetDelimiters v.target, #[])
      | some (.role v) =>
        let brackets := v.brackets.map (fun (o, c) => #[o, c]) |>.getD #[]
        some (#[v.braceOpen, v.braceClose] ++ brackets, #[v.name])
      | _ => none

  targetDelimiters : LinkTargetView → Array Syntax
    | .url (opener := opener) (closer := closer) ..
    | .ref (opener := opener) (closer := closer) .. => #[opener, closer]

  includes (stx : Syntax) (pos : String.Pos.Raw) : Option Bool :=
    stx.getRange?.map (fun r => pos ≥ r.start && pos < r.stop)

open Lean Lsp

meta def rangeContains (outer inner : Lsp.Range) :=
  outer.start < inner.start && inner.«end» ≤ outer.«end» ||
  outer.start == inner.start && inner.«end» < outer.«end»

-- TOC construction already checks that stored syntax anchors have recoverable ranges. If Lean's
-- LSP conversion fails here, the metadata invariant was violated; dropping the symbol would hide
-- the bug and may leave clients with partial outline or folding data.
private meta def requireTOCLspRange (text : FileMap) (title what : String) (stx : Syntax) :
    Lsp.Range :=
  match text.lspRangeOfStx? stx with
  | some range => range
  | none => panic! s!"TOC {what} syntax has no LSP range for '{title}': {repr stx}"

meta partial def mergeInto (sym : DocumentSymbol) (existing : Array DocumentSymbol) : Array DocumentSymbol := Id.run do
  let ⟨sym⟩ := sym
  for h : i in [0:existing.size] do
    let ⟨e⟩ := existing[i]
    have : i < existing.size := by get_elem_tactic
    let children := e.children?.getD #[]

    -- the symbol to be inserted belongs before the current symbol
    if sym.range.end ≤ e.range.start then
      return existing.insertIdx i ⟨sym⟩
    -- the symbol to be inserted intersects the current symbol but neither contains the other
    else if sym.range.start < e.range.start && sym.range.end ≤ e.range.end then
      return existing.insertIdx i ⟨sym⟩
    else if sym.range.start ≥ e.range.start && sym.range.start < e.range.end && sym.range.end > e.range.end then
      return existing.insertIdx (i + 1) ⟨sym⟩
    -- The symbol to be inserted is inside the existing one
    else if sym.range.start ≥ e.range.start && sym.range.end ≤ e.range.end then
      return existing.set i ⟨{e with children? := some (mergeInto ⟨sym⟩ children)}⟩
    -- The symbol to be inserted encompasses the existing one
    else if sym.range.start ≤ e.range.start && sym.range.end ≥ e.range.end then
      let (inside, outside) := existing.partition (fun ⟨e⟩ => sym.range.start ≤ e.range.start && sym.range.end ≥ e.range.end)
      let (pre, post) := outside.partition (fun ⟨e⟩ => sym.range.end ≤ e.range.start)
      return pre ++ inside.foldr (init := #[⟨sym⟩]) mergeInto ++ post
    -- The symbol to be inserted is after the existing one
    else
      continue
  -- If we got through the loop, then the new symbol belongs at the end
  return existing.push ⟨sym⟩

meta def mergeManyInto (syms : Array DocumentSymbol) (existing : Array DocumentSymbol) : Array DocumentSymbol :=
  syms.foldr (init := existing) mergeInto

/--
The Lean VS Code mode can't deal with symbols whose names are "falsy" - this recovers more
robustly, removing empty strings and arrays.
-/
meta partial def removeFalsy (sym : DocumentSymbol) : DocumentSymbol :=
  match sym with
  | ⟨sym'⟩ =>
    ⟨{sym' with
        name := if sym'.name.trimAscii.isEmpty then "<no name>" else sym'.name,
        detail? := do
          let detail ← sym'.detail?
          if detail.trimAscii.isEmpty then
            none
          else
            pure detail
        children? :=
          match sym'.children? with
          | none | some #[] => none
          | some more => some (more.map removeFalsy)
      }⟩

open Lean Server Lsp RequestM in
meta def mergeResponses (docTask : RequestTask α) (leanTask : RequestTask β) (f : Option α → Option β → γ) : RequestM (RequestTask γ) := do
  pure <| docTask.bindCostly fun
  | .ok docResult =>
    leanTask.bindCostly fun
    | .ok leanResult =>
      .mk <| .pure <| pure <| f (some docResult) (some leanResult)
    | .error _ => .mk <| .pure <| pure <| f (some docResult) none
  | .error _ =>
    leanTask.bindCostly fun
    | .ok leanResult => .mk <| .pure <| pure <| f none (some leanResult)
    | .error e => .pure <| throw e

-- In Lean 4.18.0, this function has type IO, but we need a BaseIO version here. TODO: modify the
-- type upstream, then delete this shim.
meta def findSimpleDocStringCompat? (env : Environment) (declName : Name) : BaseIO (Option String) :=
  pure <| docStringExt.find? env declName

open Lean Server Lsp RequestM in
meta partial def handleSyms (_params : DocumentSymbolParams) (prev : RequestTask DocumentSymbolResult) : RequestM (RequestTask DocumentSymbolResult) := do
  let doc ← readDoc
  let t := doc.cmdSnaps.waitAll
  bindTaskCostly t fun (snaps, _) => do
    let text := doc.meta.text
    let syms : DocumentSymbolResult := { syms := ← getSections text snaps }
    let syms' : DocumentSymbolResult := { syms := ofInterest text snaps }
    let out ← mergeResponses (.pure <| combineAnswers' syms syms') prev combineAnswers
    pure <| out.mapCostly (·.map fun ⟨vs⟩ => ⟨vs.map removeFalsy⟩)

  where
    combineAnswers (x y : Option DocumentSymbolResult) : DocumentSymbolResult :=
      ⟨mergeManyInto (x.getD ⟨{}⟩).syms (y.getD ⟨{}⟩).syms⟩
    combineAnswers' (x y : DocumentSymbolResult) : DocumentSymbolResult :=
      ⟨mergeManyInto x.syms y.syms⟩
    tocSym (env) (text : FileMap) : TOC → BaseIO (Option DocumentSymbol)
      | .mk title rangeStx selectionStx endPos children => do
        let ⟨start, _⟩ := requireTOCLspRange text title "range" rangeStx
        let selRange := requireTOCLspRange text title "selection" selectionStx
        let mut kids := #[]
        for c in children do
          if let some s ← tocSym env text c then kids := kids.push s
        let range : Range := ⟨start, text.utf8PosToLspPos endPos⟩
        return some <| DocumentSymbol.mk {
          name := title,
          kind := SymbolKind.string,
          range := range,
          selectionRange := selRange,
          children? := kids
        }
      | .included name => do
        let title := (← findSimpleDocStringCompat? env name.getId).getD (toString <| Verso.Doc.unDocName name.getId)
        let some rng := name.raw.lspRange text
          | return none
        return some <| DocumentSymbol.mk {
          name := title,
          kind := SymbolKind.property,
          range := rng,
          selectionRange := rng,
          detail? := some s!"Included from {name.getId}"
        }
    getSections text (ss : List Snapshots.Snapshot) : BaseIO (Array DocumentSymbol) := do
      let mut syms : Array DocumentSymbol := #[]
      for snap in ss do
        let info := snap.infoTree.deepestNodes fun _ctxt info _arr =>
          match info with
          | .ofCustomInfo ⟨_stx, data⟩ =>
            data.get? TOC
          | _ => none
        for i in info do
          if let some x ← tocSym snap.env text i then syms := syms.push x
      pure syms
    ofInterest (text : FileMap) (ss : List Snapshots.Snapshot) : Array DocumentSymbol := Id.run do
      let mut syms := #[]
      for snap in ss do
        let info := snap.infoTree.deepestNodes fun _ctxt info _arr =>
          match info with
          | .ofCustomInfo ⟨stx, data⟩ =>
            data.get? PointOfInterest |>.map (stx, ·)
          | _ => none
        for (stx, {title, selectionRange, kind, detail?}) in info do
          if let some rng := text.lspRangeOfStx? stx then
            let selectionRange := selectionRange.map text.utf8RangeToLspRange |>.getD rng
            let sym := .mk {
              name := title,
              range := rng,
              selectionRange := selectionRange,
              detail?,
              kind
            }
            -- mergeInto is needed here to keep the tree invariant
            syms := mergeInto sym syms
      pure syms

open Lean Server in
/--
The innermost node of the embedded Lean syntax at `pos` whose kind is a declaration for which `f`
returns a value, together with that value.
-/
meta def embeddedSyntaxAt (snap : Snapshots.Snapshot) (pos : String.Pos.Raw)
    (f : Name → RequestM (Option α)) : RequestM (Option (Syntax × α)) := do
  let env := snap.cmdState.env
  for stx in EmbeddedLeanSyntax.collected env do
    unless stx.getRange?.any (·.contains pos) do continue
    let some stack := stx.findStack? (·.getRange?.any (·.contains pos)) | continue
    for (s, _) in stack do
      if let .node _ kind _ := s then
        if env.contains kind then
          if let some x ← f kind then return some (s, x)
  return none

open Lean Server Lsp RequestM in
meta def handleDef (params : TextDocumentPositionParams) (prev : RequestTask (Array LeanLocationLink)) : RequestM (RequestTask (Array LeanLocationLink)) := do
  let doc ← readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos params.position
  bindWaitFindSnap doc (·.endPos + ' ' >= pos) (notFoundX := pure prev) fun snap => do
    let here := docRefsAt snap pos
    if here.isEmpty then return prev
    withFallbackAs (fun _ => true) prev <| do
      let origin := here[0]?.bind (·.1.lspRange text)
      let mut locs : Array LeanLocationLink := #[]
      for (labelStx, r) in ← relatedDocRefs snap here do
        unless r.isDef do continue
        let some target := labelStx.lspRange text
          | continue
        locs := locs.push {
          originSelectionRange? := origin,
          targetRange := target,
          targetUri := params.textDocument.uri,
          targetSelectionRange := target,
          -- Because this is `none`, the watchdog will not keep this up to date as files are
          -- edited. This seems to be OK, because this feature is currently only used for
          -- references valid the current file. Adding the field would be useful in the future,
          -- but it would require actually defining each footnote/link ref as its own name in the
          -- environment and tracking this in Verso.
          ident? := none,
          isDefault := false
        }
      pure locs

open Lean Server Lsp RequestM in
@[code_action_provider]
public meta def renumberLists : CodeActionProvider := fun params snap => do
  let doc ← readDoc
  let text := doc.meta.text
  let startPos := text.lspPosToUtf8Pos params.range.start
  let endPos := text.lspPosToUtf8Pos params.range.end
  let lists :=
    Verso.foldCustomInfoIn DocListInfo snap.cmdState.infoState startPos endPos (init := #[])
    fun stx listInfo result => Id.run do
      let (some head, some tail) := (stx.getPos? true, stx.getTailPos? true) | result
      unless head ≤ endPos && startPos ≤ tail do return result
      result.push listInfo
  pure <| lists.map fun ⟨bulletStxs, _⟩ => {
      eager := {
        title := "Number from 1",
        kind? := some "quickfix",
        edit? := some <| .ofTextDocumentEdit {
          textDocument := doc.versionedIdentifier,
          edits := Id.run do
            let mut counter := 1
            let mut edits := #[]
            for stx in bulletStxs do
              let some r := stx.lspRange text | continue
              edits := edits.push {range := r, newText := s!"{counter}."}
              counter := counter + 1
            edits
        }
      }
    }

meta partial def directiveResizings
    (startPos endPos : String.Pos.Raw)
    (startLine endLine : Nat)
    (text : FileMap)
    (parents : Array (Syntax × Syntax))
    (subject : Syntax) :
    StateM (Array (Bool × Syntax × Syntax × TextEditBatch)) Unit := do
  if let some v := DirectiveView.of ⟨subject⟩ then
    let (opener, closer, contents) := (v.opener.raw, v.closer.raw, v.content.map (·.raw))
    let parents := parents.push (opener, closer)
    if onLine opener || onLine closer then
      if let some edit := parents.flatMapM getIncreases then
        modify (·.push (true, opener, closer, edit))
      if let some edit := getDecreases (opener, closer) contents then
        modify (·.push (false, opener, closer, edit))
    else
      for s in contents do directiveResizings startPos endPos startLine endLine text parents s
  else if let .node _ _ contents := subject then
    if inRange subject then
      for s in contents do
        directiveResizings startPos endPos startLine endLine text parents s
  else pure ()
where
  onLine (stx : Syntax) : Bool := Id.run do
    if startLine != endLine then return false
    let some stxPos := stx.getPos?
      | false
    let some stxTailPos := stx.getTailPos?
      | false
    let ⟨{line := stxStartLine, ..}, {line := stxEndLine, ..}⟩ :=
      text.utf8RangeToLspRange ⟨stxPos, stxTailPos⟩
    if stxStartLine != stxEndLine then return false
    startLine == stxStartLine
  inRange (stx : Syntax) : Bool :=
    if let some ⟨stxStart, stxEnd⟩ := stx.getRange? then
      -- if the syntax starts before the selection, then it should end after the selection begins
      if stxStart ≤ startPos then stxEnd ≥ startPos
      -- otherwise there's only an overlap if it starts within the selection
      else stxStart ≤ endPos
    else false

  getIncreases (stxs : Syntax × Syntax) : Option TextEditBatch := do
    return #[← getIncrease stxs.1, ← getIncrease stxs.2]
  getIncrease : Syntax → Option TextEdit
  | stx@(.atom _ colons) =>
    if let some r := stx.lspRange text then
      some {range := r, newText := colons.push ':'}
    else none
  | _ => none

  getDecreases (stxs : Syntax × Syntax) (children : Array Syntax) : Option TextEditBatch := do
    let outer := #[← getDecrease stxs.1, ← getDecrease stxs.2]
    let inner ← children.flatMapM getDecreasesIn
    pure (outer ++ inner)

  getDecreasesIn (stx : Syntax) : Option TextEditBatch :=
    if let some v := DirectiveView.of ⟨stx⟩ then
      getDecreases (v.opener.raw, v.closer.raw) (v.content.map (·.raw))
    else if let .node _ _ children := stx then children.flatMapM getDecreasesIn
    else pure #[]

  getDecrease : Syntax → Option TextEdit
  | stx@(.atom _ colons) => do
    if let some r := stx.lspRange text then
      if colons.length > 3 then
        return { range := r, newText := colons.drop 1 |>.copy }
    failure
  | _ => none


open Lean Server Lsp RequestM in
@[code_action_provider]
public meta def resizeDirectives : CodeActionProvider := fun params snap => do
  let doc ← readDoc
  let text := doc.meta.text
  let startPos := text.lspPosToUtf8Pos params.range.start
  let endPos := text.lspPosToUtf8Pos params.range.end
  let ((), directives) :=
    (directiveResizings startPos endPos
      params.range.start.line params.range.end.line
      text #[] snap.stx).run #[]
  pure <| directives.map fun (which, _, _, edits) => {
    eager := {
      title := (if which then "More" else "Less") ++ " Colons",
      kind? := some "refactor.rewrite",
      isPreferred? := some true,
      edit? :=
        some <| .ofTextDocumentEdit {
          textDocument := doc.versionedIdentifier,
          edits := edits
        }
    }
  }


meta section
deriving instance FromJson for FoldingRangeKind
deriving instance FromJson for FoldingRange
end

open Lean Server Lsp RequestM in
meta partial def handleFolding (_params : FoldingRangeParams) (prev : RequestTask (Array FoldingRange)) : RequestM (RequestTask (Array FoldingRange)) := do
  let doc ← readDoc
  let text := doc.meta.text
  -- bad: we have to wait on elaboration of the entire file before we can report folding
  let t := doc.cmdSnaps.waitAll
  let folds := t.mapCostly fun (snaps, _) =>
    pure <| getSections text snaps ++ getSyntactic text snaps ++ getLists text snaps
  combine folds prev
where
    combine := (mergeResponses · · (·.getD #[] ++ ·.getD #[]))
    getLists (text : FileMap) (ss : List Snapshots.Snapshot) : Array FoldingRange := Id.run do
      let mut lists := #[]
      for snap in ss do
        let snapLists := snap.infoTree.foldInfo (init := #[]) fun _ctx info result => Id.run do
          let .ofCustomInfo ⟨_stx, data⟩ := info | result
          let some listInfo := data.get? DocListInfo | result
          if h : listInfo.items.size > 0 then
            let some {start := {line := startLine, ..}, ..} := text.lspRangeOfStx? listInfo.items[0]
              | result
            let some {«end» := {line := endLine, ..}, ..} := text.lspRangeOfStx? listInfo.items.back!
              | result
            result.push {startLine := startLine, endLine := endLine}
          else result
        lists := lists ++ snapLists
      pure lists

    getSyntactic text ss : Array FoldingRange :=
      ss.foldl (init := #[]) (· ++ getFromSyntax text ·.stx)

    getFromSyntax text (stx : Syntax) : Array FoldingRange :=
      match stx with
      | .node _ k children =>
        let here :=
          if isFoldable k then
            if let some {start := {line:=startLine, ..}, «end» := {line := endLine, ..}} := text.lspRangeOfStx? stx then
              #[{startLine, endLine}]
            else #[]
          else #[]
        children.flatMap (getFromSyntax text) ++ here
      | _ => #[]
    isFoldable : Name → Bool
      | ``Parser.Block.codeblock | ``Parser.Block.directive
      | ``Parser.Block.metadata_block | ``Parser.Block.blockquote
      | ``Parser.Block.ol | ``Parser.Block.ul | ``Parser.Block.dl => true
      | _ => false
    getSections (text : FileMap) (ss : List Snapshots.Snapshot) : Array FoldingRange := Id.run do
      let mut regions := #[]
      for snap in ss do
        let mut info := snap.infoTree.deepestNodes fun _ctxt info _arr =>
          match info with
          | .ofCustomInfo ⟨_stx, data⟩ =>
            data.get? TOC
          | _ => none
        repeat
          match info with
          | .included _  :: more =>
            info := more
          | (.mk title rangeStx _selectionStx endPos children) :: more =>
            let {start := {line := startLine, ..}, ..} := requireTOCLspRange text title "range" rangeStx
            let {line := endLine, ..} := text.utf8PosToLspPos endPos
            if endLine - 1 > startLine then
              regions := regions.push {startLine := startLine, endLine := endLine - 1}
            info := children.toList ++ more
          | [] => break
      pure regions

open Lean Lsp in
/--
The hover whose range is innermost, with earlier hovers winning ties. A hover without a range is
outermost.
-/
meta def innermost (hovers : List Hover) : Option Hover :=
  hovers.foldl (init := none) fun
    | none, h => some h
    | some best, h =>
      match best.range?, h.range? with
      | none, some _ => some h
      | some outer, some inner => if rangeContains outer inner then some h else some best
      | _, _ => some best

open Lean Server Lsp RequestM in
meta def handleHover (params : HoverParams) (prev : RequestTask (Option Hover)) : RequestM (RequestTask (Option Hover)) := do
  let doc ← readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos params.position
  bindWaitFindSnap doc (·.endPos + ' ' >= pos) (notFoundX := pure prev) fun snap => do
    let hover (stx : Syntax) (value : String) : Hover :=
      { contents := { kind := .markdown, value }, range? := stx.lspRange text }
    let custom := customInfoAt CustomHover snap pos |>.toList.map fun (stx, h) => hover stx h.markedString
    let syntaxDoc ← embeddedSyntaxAt snap pos fun kind => findDocString? snap.cmdState.env kind
    let syntaxDoc := (syntaxDoc.map fun (stx, doc) => hover stx doc).toList
    RequestM.bindTaskCheap prev fun lean =>
      let lean := match lean with | .ok (some h) => [h] | _ => []
      -- Custom hovers win ties with Lean's hover, which wins ties with syntax docstrings.
      pure <| .pure <| innermost (custom ++ lean ++ syntaxDoc)

open Lean Server FileWorker in
/--
The syntax-based semantic tokens of the embedded Lean code in `env` that overlaps the range from
`beginPos` to `endPos?`.
-/
meta def embeddedLeanTokens (text : FileMap) (beginPos : String.Pos.Raw)
    (endPos? : Option String.Pos.Raw) (env : Environment) : Array LeanSemanticToken :=
  EmbeddedLeanSyntax.collected env |>.foldl (init := #[]) fun toks stx =>
    match stx.getRange? with
    | some r =>
      if beginPos < r.stop && endPos?.all (r.start < ·) then
        toks ++ collectSyntaxBasedSemanticTokens text stx
      else toks
    | none => toks

open Lean Server Lsp in
/--
Adds Verso's semantic tokens to `response`, the response of Lean's semantic token handler for the
range from `beginPos` to `endPos?`.
-/
meta def addVersoSemanticTokens (text : FileMap) (beginPos : String.Pos.Raw)
    (endPos? : Option String.Pos.Raw) (snaps : List Snapshots.Snapshot)
    (response : SemanticTokens) : SemanticTokens :=
  match snaps.getLast? with
  | none => response
  | some snap =>
    let toks := embeddedLeanTokens text beginPos endPos? snap.env
    addSemanticTokens text beginPos endPos? toks response

open Lean Server Lsp FileWorker RequestM in
/-- Adds Verso's semantic tokens to the response of Lean's handler for a full request. -/
meta def handleSemanticTokensFull (_ : SemanticTokensParams) (prev : LspResponse SemanticTokens)
    (st : SemanticTokensState) : RequestM (LspResponse SemanticTokens × SemanticTokensState) := do
  let doc ← readDoc
  let (snaps, _, _) ← doc.cmdSnaps.getFinishedPrefix
  let response := addVersoSemanticTokens doc.meta.text 0 none snaps prev.response
  return ({ prev with response }, st)

open Lean Server Lsp RequestM in
/-- Adds Verso's semantic tokens to the response of Lean's handler for a range request. -/
meta def handleSemanticTokensRange (p : SemanticTokensRangeParams)
    (prev : RequestTask SemanticTokens) : RequestM (RequestTask SemanticTokens) := do
  let doc ← readDoc
  let text := doc.meta.text
  let beginPos := text.lspPosToUtf8Pos p.range.start
  let endPos := text.lspPosToUtf8Pos p.range.end
  let snaps := doc.cmdSnaps.waitUntil (·.endPos ≥ endPos)
  bindTaskCheap prev fun
    | .error e => throw e
    | .ok prev => mapTaskCostly snaps fun (snaps, _) =>
      pure <| addVersoSemanticTokens text beginPos endPos snaps prev

section handlers

open Lean Server Lsp

open Lean Server Lsp in
meta initialize
  chainLspRequestHandler "textDocument/definition" TextDocumentPositionParams (Array LeanLocationLink) handleDef
  -- chainLspRequestHandler "textDocument/references" ReferenceParams (Array Location) handleRefs -- TODO make this work - right now it goes through the watchdog so we can't chain it
  chainLspRequestHandler "textDocument/documentHighlight" DocumentHighlightParams DocumentHighlightResult handleHl
  chainLspRequestHandler "textDocument/documentSymbol" DocumentSymbolParams DocumentSymbolResult handleSyms
  chainLspRequestHandler "textDocument/foldingRange" FoldingRangeParams (Array FoldingRange) handleFolding
  chainLspRequestHandler "textDocument/hover" HoverParams (Option Hover) handleHover
  chainLspRequestHandler "textDocument/semanticTokens/range" SemanticTokensRangeParams
    SemanticTokens handleSemanticTokensRange
  chainStatefulLspRequestHandler "textDocument/semanticTokens/full" SemanticTokensParams
    SemanticTokens FileWorker.SemanticTokensState handleSemanticTokensFull (fun _ => pure ())

end handlers
