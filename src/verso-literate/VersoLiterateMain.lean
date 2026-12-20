/-
Copyright (c) 2023-2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import SubVerso.Compat
public import SubVerso.Module
public import SubVerso.Highlighting.Export
public import MD4Lean
public import Lean.DocString.Syntax
public import Lean.DocString.Extension
public import Lean.Elab.Frontend
public import Lean.Elab.InfoTree.Util
public import Lean.Server.References

public import VersoLiterate
import Verso.Code.Highlighted
public import Verso.SyntaxUtils
import Verso.Output.Html.Markdown

public section

open Lean Elab Frontend
open Lean.Elab.Command hiding Context
open SubVerso Module
open SubVerso.Highlighting (Highlighted highlight highlightMany)
open VersoLiterate
open Verso.Doc
open Verso.Output.Html


def helpText : String :=
"Extract a module's highlighted representation as JSON

Usage: verso-literate [OPTS] MOD [OUT]

MOD is the name of a Lean module, and OUT is the destination of the JSON.
If OUT is not specified, the JSON is emitted to standard output.

OPTS may be:
  --suppress-namespace NS
    Suppress the showing of namespace NS in metadata

  --suppress-namespaces FILE
    Suppress the showing of the whitespace-delimited list of namespaces in FILE

  --setup FILE
    Load imported modules from the artifacts listed in FILE, a Lake module setup
"

/--
Extends the last token's trailing whitespace to include the rest of the file.
-/
partial def wholeFile (contents : String) (stx : Syntax) : Syntax :=
  wholeFile' stx |>.getD stx
where
  wholeFile' : Syntax → Option Syntax
  | Syntax.atom info val => pure <| Syntax.atom (wholeFileInfo info) val
  | Syntax.ident info rawVal val pre => pure <| Syntax.ident (wholeFileInfo info) rawVal val pre
  | Syntax.node info k args => do
    for i in [0:args.size - 1] do
      let j := args.size - (i + 1)
      if let some s := wholeFile' args[j]! then
        let args := args.set! j s
        return Syntax.node info k args
    none
  | .missing => none

  wholeFileInfo : SourceInfo → SourceInfo
    | .original l l' t _ => .original l l' t contents.rawEndPos
    | i => i

section
open SubVerso.Highlighting
open Lean.Parser.Command


structure ExtractState where
  nextId : Nat := 0
  versoComments : Std.HashMap Nat Syntax := {}

def spanInfo (stx1 stx2 : Syntax) : SourceInfo :=
  match stx1.getHeadInfo, stx2.getTailInfo with
  | .original leading start _ _, .original _ _ trailing endPos =>
    .original leading start trailing endPos
  | .synthetic start _ _, .original _ _ _ endPos
  | .synthetic start _ _, .synthetic _ endPos _
  | .original _ start _ _, .synthetic _ endPos _ =>
    .synthetic start endPos
  | .none, _ | _, .none =>
    .none

def commentEndToken (commentInfo : SourceInfo) : Syntax :=
  let info :=
    match commentInfo with
    | .original leading _ trailing endPos =>
      let startPos := ⟨endPos.byteIdx - 2⟩
      .original { leading with startPos := startPos, stopPos := startPos } startPos trailing endPos
    | .synthetic _ endPos canonical =>
      let startPos := ⟨endPos.byteIdx - 2⟩
      .synthetic startPos endPos canonical
    | .none => .none
  .atom info "-/"


/--
Returns all stacks of syntax nodes satisfying `visit`, starting with such a node that also fulfills
`accept` (default "is leaf"), and ending with the root.
-/
partial def findStacks (root : Syntax) (visit : Syntax → Bool) (accept : Syntax → Bool := fun stx => !stx.hasArgs) : Array Syntax.Stack :=
  if visit root then (go [] root).run #[] |>.2 else #[]
where
  go (stack : Syntax.Stack) (stx : Syntax) : StateM (Array Syntax.Stack) Unit := do
    if accept stx then
      modify (·.push <| (stx, 0) :: stack)  -- the first index is arbitrary as there is no preceding element
    for i in *...stx.getNumArgs do
      if visit stx[i] then go ((stx, i) :: stack) stx[i]

@[specialize] partial def replaceStackM [Monad m] (stx : Syntax) (fn : Syntax.Stack → Syntax → m (Option Syntax)) : m Syntax :=
  go stx []
where
  go : Syntax → Syntax.Stack → m Syntax
  | stx@(.node info kind args), stk => do
    match (← fn stk stx) with
    | some stx =>
      return stx
    | none =>
      return .node info kind (← args.mapIdxM (fun i s => go s ((stx, i) :: stk)))
  | stx, stk => do
    let o ← fn stk stx
    return o.getD stx

def findHighestM [Monad m] (stx : Syntax) (fn : Syntax → Option α) : m (Array α) := do
  let mut next : Array Syntax := #[stx] -- Syntax to check at the next depth
  while !next.isEmpty do
    let here := next
    next := #[]

    let ok := here.filterMap fn
    if !ok.isEmpty then return ok

    for s in here do
      if let .node _ _ args := s then next := next ++ args

  return #[]

/--
Finds the definition sites of each constant in an info tree, and replaces each docstring with a
reference to the definition for later substitution.
-/
partial def findDocstringDefs (stx : Syntax) (t : InfoTree) : TermElabM Syntax := do
  -- `#guard_msgs` takes the messages it expects as a doc comment, but it's not really
  -- documentation. It must not be attached to the declaration in the command that `#guard_msgs`
  -- wraps.
  if stx.isOfKind ``Lean.guardMsgsCmd then
    return stx.setArg 4 (← findDocstringDefs stx[4] t)
  -- Find the definition sites of all constants in this info tree
  let defSites := t.deepestNodes fun _ i _ =>
    match i with
    | .ofTermInfo ti =>
      if ti.isBinder then
        match ti.expr with
        | .const x _ => some (x, ti.stx)
        | _ => none
      else none
    | _ => none
  let defSites ← defSites.filterM fun x => do
    return (← findInternalDocString? (← getEnv) x.1) |>.isSome
  -- An attribute can define a further constant, as in `@[to_additive foo /-- ... -/] def bar`. The
  -- declaration's modifiers hold `foo`'s definition site and `bar`'s doc comment, while `bar`'s
  -- definition site lies outside them, so attributes are handled first and the definition sites
  -- that they claim take no further part.
  let (stx, defSites) ← (rewriteAttrComments stx).run defSites
  -- Now find the largest syntax object that contains just one of these definition sites and replace
  -- all doc comments with a placeholder token
  let stx ← stx.replaceM fun s => do
    if let some range := s.getRange? then
      let includes := defSites.filter (·.2.getRange?.map (range.includes · true true) |>.getD false)
      if let [(x, _)] := includes then
        some <$> s.replaceM fun s' => do
          if s'.isOfKind ``docComment then
            rewriteComment x s'
          else pure none
      else pure none
    else pure none
  -- That worked for most cases, but not for inductive datatypes or structures, which have further
  -- nested declarations with docstrings. These, and things like them, will be caught by the
  -- following heuristic: any remaining unprocessed doc comments are associated with the unique
  -- highest definition site that they share a closest ancestor with.
  let stx ← replaceStackM stx fun stk stx => do
    if stx.isOfKind ``docComment && (stx[1].isOfKind ``commentBody || stx[1].isOfKind ``versoCommentBody) then
      for (parent, i) in stk do
        let defs ← findHighestM parent fun x =>
          if x.isIdent then defSites.find? (fun y => identMatch y.2 x) |>.map (·.1) else none
        if defs.size = 0 then continue
        else if h : defs.size = 1 then
          let x := defs[0]
          let indentColumn := (← getFileMap).utf8PosToLspPos stx.getHeadInfo.getPos! |>.character
          return ← rewriteComment x stx
        else -- abort
          return none
      return none
    else pure none
  return stx
where
  -- Finds the attributes of `@[...]` that define a constant, such as `to_additive foo`, and rewrites
  -- their doc comments as placeholders for that constant. The state is a list of definition sites. A
  -- definition site pairs a constant's name with the syntax that the info tree records as the binding
  -- occurrence of that constant, such as `foo` in `to_additive foo`. An attribute counts as defining a
  -- constant when the sites in the list that lie inside it all name that one constant. The constant's
  -- sites are then removed from the list, so the enclosing attributes and the later passes over the
  -- declaration don't assign further doc comments to it. Nested attributes are processed first.
  -- Most attributes contain no definition sites and are left unchanged.
  rewriteAttrComments (stx : Syntax) : StateT (List (Name × Syntax)) TermElabM Syntax := do
    let .node info kind args := stx | return stx
    let new := Syntax.node info kind (← args.mapM rewriteAttrComments)
    if kind != ``Lean.Parser.Term.attrInstance then return new
    let some range := stx.getRange? | return new
    let inside := (← get).filter fun (_, site) =>
      site.getRange?.map (range.includes · true true) |>.getD false
    let [x] := inside.map (·.1) |>.eraseDups | return new
    modify (·.filter (·.1 != x))
    new.replaceM fun s => do
      if s.isOfKind ``docComment then some <$> rewriteComment x s else pure none

  -- For `structure A.B.C`, the binder's syntax is `C` with the source range of `A.B.C`, so the
  -- identifiers are also compared by their source range.
  identMatch (stx1 stx2 : Syntax) : Bool :=
    let stx1 := normIdent stx1
    let stx2 := normIdent stx2
    stx1 == stx2 || stx1.hasSameRange stx2

  normIdent (stx : Syntax) : Syntax :=
    if stx.getKind == ``declId then stx[0] else stx

  rewriteComment (x : Name) (stx : Syntax) : TermElabM Syntax := do
    let indentColumn := (← getFileMap).utf8PosToLspPos stx.getHeadInfo.getPos! |>.character
    let info := if stx[1].isOfKind ``commentBody then spanInfo stx[1] stx[1] else spanInfo stx stx
    return .node .none `replacedDoc #[.atom info s!"▼{indentColumn}◄{x}▲"]


/--
A message positioned inside a doc comment, with its byte ranges in the source file.

Messages inside doc comments come from code embedded in documentation. For example, `lean` code
blocks log the diagnostics of their commands at the code's position in the docstring. The doc
comment produces no code tokens, so these messages cannot be attached to the command's highlighted
code. Instead, {name}`relocateDocMessages` re-attaches them to the highlighted code that docstring
handlers produce.
-/
structure DocMessage where
  message : AliasedMessage
  /-- The start of the message in the source file. -/
  start : String.Pos.Raw
  /-- The end of the message in the source file. -/
  stop : String.Pos.Raw
  /-- The start of the doc comment that contains the message. -/
  commentStart : String.Pos.Raw
  /-- The end of the doc comment that contains the message. -/
  commentStop : String.Pos.Raw

/-- Collects the source ranges of the doc comments and module docstrings in `stx`. -/
partial def docCommentRanges (stx : Syntax) : Array (String.Pos.Raw × String.Pos.Raw) :=
  go stx #[]
where
  go (stx : Syntax) (acc : Array (String.Pos.Raw × String.Pos.Raw)) :
      Array (String.Pos.Raw × String.Pos.Raw) :=
    if stx.isOfKind ``docComment || stx.isOfKind ``moduleDoc then
      match stx.getPos?, stx.getTailPos? with
      | some b, some e => acc.push (b, e)
      | _, _ => acc
    else if let .node _ _ args := stx then
      args.foldl (fun acc a => go a acc) acc
    else acc

/-- Splits a command's messages into those positioned inside one of its doc comments and the rest. -/
def splitDocMessages (text : FileMap) (stx : Syntax) (msgs : Array AliasedMessage) :
    Array DocMessage × Array AliasedMessage := Id.run do
  let ranges := docCommentRanges stx
  if ranges.isEmpty then return (#[], msgs)
  let mut inDoc := #[]
  let mut rest := #[]
  for msg in msgs do
    let start := text.ofPosition msg.message.pos
    let stop := msg.message.endPos.map text.ofPosition |>.getD start
    if let some (b, e) := ranges.find? fun (b, e) => b ≤ start && stop ≤ e then
      inDoc := inDoc.push ⟨msg, start, stop, b, e⟩
    else
      rest := rest.push msg
  return (inDoc, rest)

/-- Returns the text of highlighted code that is a single token or text run. -/
private def atomText : Highlighted → String
  | .token ⟨_, s⟩ => s
  | .text s => s
  | _ => ""

/--
Flattens highlighted code into an array of single tokens and text runs. Returns `none` if the code
contains anything else, such as an existing message span.
-/
private partial def flatAtoms? : Highlighted → Option (Array Highlighted)
  | .seq xs => xs.foldlM (fun acc x => (acc ++ ·) <$> flatAtoms? x) #[]
  | t@(.token _) => some #[t]
  | t@(.text _) => some #[t]
  | _ => none

/--
Wraps regions of `atoms` (single tokens and text runs) in message spans. Each span is a byte range
relative to the concatenated text of `atoms`, with the message to attach.

The atoms are traversed once, tracking the current byte position. A span opens at the atom that
contains its start and closes at the end of the first atom that reaches its end, so spans cover
whole atoms. A message that starts while a span is open is merged into it.
-/
private def wrapSpans (atoms : Array Highlighted)
    (spans : Array (Nat × Nat × Highlighted.Span.Kind × Highlighted.MessageContents Highlighted)) :
    Highlighted := Id.run do
  let sorted := spans.qsort fun (s1, _) (s2, _) => s1 < s2
  let mut result := Highlighted.empty
  -- The contents of the currently open span, with its end position and messages
  let mut acc := Highlighted.empty
  let mut current? : Option (Nat × Array (Highlighted.Span.Kind × Highlighted.MessageContents Highlighted)) := none
  let mut next := 0
  let mut pos := 0
  for a in atoms do
    let stop := pos + (atomText a).utf8ByteSize
    while h : next < sorted.size do
      let (s, e, k, c) := sorted[next]
      if s ≥ stop then break
      current? :=
        match current? with
        | none => some (e, #[(k, c)])
        | some (e', infos) => some (max e e', infos.push (k, c))
      next := next + 1
    match current? with
    | none => result := result ++ a
    | some (e, infos) =>
      acc := acc ++ a
      if e ≤ stop then
        result := result ++ .span infos acc
        acc := Highlighted.empty
        current? := none
    pos := stop
  if let some (_, infos) := current? then
    result := result ++ .span infos acc
  return result

/--
Attaches messages from code embedded in docstrings to the highlighted code that docstring handlers
produce.

Docstring data payloads such as {name}`Lean.Doc.Data.LeanBlock` contain highlighted code without
source positions, but their text reproduces a region of the doc comment verbatim. Each message is
matched to an occurrence of the highlighted code's text that contains the message's source range,
which recovers the message's position within the code.
-/
def relocateDocMessages (docMsgs : Array DocMessage) (hl : Highlighted) : HighlightM Highlighted := do
  if docMsgs.isEmpty then return hl
  let some atoms := flatAtoms? hl | return hl
  let code := atoms.foldl (fun s a => s ++ atomText a) ""
  if code.isEmpty then return hl
  let src := (← getFileMap).source
  let mut spans : Array (Nat × Nat × Highlighted.Span.Kind × Highlighted.MessageContents Highlighted) := #[]
  for dm in docMsgs do
    let comment := String.Pos.Raw.extract src dm.commentStart dm.commentStop
    let mut offset := dm.commentStart
    for piece in (comment.splitOn code).dropLast do
      let b := offset + piece
      let e := b + code
      if b ≤ dm.start && dm.stop ≤ e then
        spans := spans.push (dm.start.byteIdx - b.byteIdx, dm.stop.byteIdx - b.byteIdx,
          .ofSeverity dm.message.message.severity,
          ← messageContents dm.message.message |>.run dm.message.aliases)
        break
      offset := e
  if spans.isEmpty then return hl
  return wrapSpans atoms spans

/--
The monad for converting elaborated docstrings to their literate representation. The reader
context carries the messages positioned inside the current command's doc comments, so that they
can be re-attached to the rendered code. See {name}`DocMessage`.
-/
abbrev ToLitM := ReaderT (Array DocMessage) HighlightM

open Verso.Code in
/--
Highlights a sequence of syntaxes, each with its own info tree. Typically used for highlighting a
module, where each command has its own corresponding tree.

Each command has its own alias table. Section variables that several commands elaborate share their
variable IDs across those commands.
-/
partial def highlightFrontendResult' (result : Compat.Frontend.FrontendResult)
    (suppressNamespaces : List Name := []) :
    TermElabM (Array (Array Code)) := do
  let fileMap ← getFileMap
  let env ← getEnv
  let itemTrees : Array (Array AliasedInfoTree) := Id.run <| StateT.run' (s := ({} : BinderIds)) do
    result.items.mapM fun item => do
      let trees := item.info.toArray
      let aliasedEnv ← AliasedEnv.ofTrees fileMap env trees
      return trees.map fun tree => { tree, aliasedEnv }
  let infoTable : InfoTable := .ofInfoTrees itemTrees.flatten

  let ctx ← mkHighlightingContext (definitionsPossible := true)
    (suppressNamespaces := sortSuppress suppressNamespaces)

  let mut code : Array (Array Code) := #[]

  let ((), headerSt) ← highlight' #[] result.headerSyntax true |>.run ctx |>.run infoTable |>.run (← HighlightState.ofMessages result.headerSyntax #[])
  code := code.push #[.highlighted <| Highlighted.fromOutput headerSt.output]

  for cmd in result.items, trees in itemTrees do
    -- Messages positioned inside doc comments are re-attached to the rendered docstring's code
    -- rather than to the command's own tokens. See `DocMessage`.
    let aliases := trees[0]?.map (·.aliasedEnv.aliases) |>.getD {}
    let msgs := Compat.messageLogArray cmd.messages |>.map fun message => ({ message, aliases } : AliasedMessage)
    let (docMsgs, cmdMsgs) := splitDocMessages fileMap cmd.commandSyntax msgs
    let st ← HighlightState.ofMessages cmd.commandSyntax cmdMsgs
    let (hl, _) ← go cmd trees docMsgs |>.run ctx |>.run infoTable |>.run st
    code := code.push hl

  return code
where

  go (res : Compat.Frontend.FrontendItem) (trees : Array AliasedInfoTree) (docMsgs : Array DocMessage) :
      HighlightM (Array Code) := do
    if res.info.size > 1 then panic! s!"Command {res.commandSyntax.getKind} has {res.info.size} info trees, expected at most 1"
    let stx ←
      if let some t := res.info[0]? then
        findDocstringDefs res.commandSyntax t
      else pure res.commandSyntax

    if stx.isOfKind ``moduleDoc then
      if let some declRange ← getDeclarationRange? stx then
        if stx[1].getKind == ``versoCommentBody then
          let doc? := getMainVersoModuleDocs (← getEnv) |>.snippets |>.findSome? fun s =>
            -- It's important to only check the leading position, because the trailing
            -- position gets updated in the very last item. This would mean that a
            -- trailing moduledoc wouldn't compare properly here.
            guard (s.declarationRange.pos == declRange.pos) *> some s
          if let some doc := doc? then
            return #[.modDoc (← toModLit doc |>.run docMsgs)]
        else if stx[1].isOfKind ``commentBody then
          if let some doc := Markdown.parse stx[1][0].getAtomVal then
            return #[.markdownModDoc doc]

    highlight' trees stx true
    let hl ← modifyGet fun (st : HighlightState) => (Highlighted.fromOutput st.output, {st with output := []})
    let hl ← hl.substM (m := HighlightM) fun str => do
      if str.endsWith "▲" then
        let str := str.dropWhile (· ≠ '▼' : Char → Bool) |>.drop 1 |>.dropEnd 1
        let indentStr := str.takeWhile (· ≠ '◄' : Char → Bool)
        let str := str.drop (indentStr.chars.length + 1)
        let declName := str.toName
        let i := indentStr.toNat!
        if let some v ← findInternalDocString? (← getEnv) declName then
          some <$> do match v with
          | .inl x =>
            let some md := Markdown.parse x
              | pure (Code.markdown i (some declName) ⟨#[.code #[] #[] none #["Failed to parse Markdown:\n", x]]⟩)
            pure (Code.markdown i (some declName) md)
          | .inr x =>
            let x ← toLit x |>.run docMsgs
            pure <| Code.verso i (some declName) x
        else pure none
      else pure none
    let code := hl.map fun
      | .inl hl => Code.highlighted hl
      | .inr c => c
    -- Extract any remaining doc-comment tokens (from anonymous declarations like `example`)
    -- as separate .markdown entries
    pure <| code.flatMap extractDocComments

  /--
  Splits a `Code.highlighted` at doc-comment tokens, extracting them as `.markdown` entries.
  Non-highlighted code entries pass through unchanged.
  -/
  extractDocComments (c : Code) : Array Code :=
    match c with
    | .highlighted hl => extractFromHighlighted hl
    | other => #[other]

  /-- Parses a raw docstring comment text (including `/--` and `-/` delimiters) into markdown. -/
  parseDocComment (text : String) : Code :=
    let docText := (text.dropPrefix "/-- " |>.toString |>.dropSuffix " -/"
          |>.dropSuffix "\n-/" |>.dropSuffix "-/").trimAsciiEnd.toString
    match Markdown.parse docText with
    | some md => .markdown 0 none md
    | none => .markdown 0 none ⟨#[.code #[] #[] none #[docText]]⟩

  /--
  Walks a `Highlighted` tree and splits out doc-comment tokens as `.markdown` code entries.

  The doc comment of `#guard_msgs` holds the messages that it expects, so it stays in the code as
  written.
  -/
  extractFromHighlighted (hl : Highlighted) : Array Code := Id.run do
    match hl with
    | .seq xs =>
      let mut result : Array Code := #[]
      let mut pending : Array Highlighted := #[]
      for h : i in 0...xs.size do
        match xs[i] with
        | .token ⟨.docComment, text⟩ =>
          if startsGuardMsgs (xs.extract (i + 1)) then
            pending := pending.push xs[i]
          else
            if !pending.isEmpty then result := result.push (.highlighted (.seq pending))
            result := result.push (parseDocComment text)
            pending := #[]
        | other => pending := pending.push other
      if !pending.isEmpty then result := result.push (.highlighted (.seq pending))
      return result
    | .token ⟨.docComment, text⟩ => #[parseDocComment text]
    | _ => #[Code.highlighted hl]

  /--
  Whether the first token in some highlighted code, after whitespace and comments, is `#guard_msgs`.
  -/
  startsGuardMsgs (xs : Array Highlighted) : Bool :=
    match firstToken? xs with
    | some ⟨.keyword (some name) _ _, _⟩ => name == ``Lean.guardMsgsCmd
    | _ => false

  /-- The first token in some highlighted code, after whitespace and comments. -/
  firstToken? (xs : Array Highlighted) : Option Token := Id.run do
    for x in xs do
      match x with
      | .token tok => if tok.kind.isComment then continue else return some tok
      | .text s => if s.all Char.isWhitespace then continue else return none
      | .seq ys => if let some tok := firstToken? ys then return some tok
      | .span _ content | .tactics _ _ _ content =>
        if let some tok := firstToken? #[content] then return some tok
      | _ => return none
    return none

  toLit (doc : VersoDocString) : ToLitM (LitVersoDocString) := do
    pure { text := ← doc.text.mapM blockToLit, subsections := ← doc.subsections.mapM partToLit }

  toModLit (doc : VersoModuleDocs.Snippet) : ToLitM (LitVersoModuleDocs.Snippet) := do
    pure { text := ← doc.text.mapM blockToLit, sections := ← doc.sections.mapM fun (l, _, p) => (l, ·) <$> partToLit p }

  /--
  Re-attaches messages from code embedded in the docstring to a handler's result, if the result is
  highlighted code.
  -/
  relocateInline : Lean.Doc.Inline Ext → ToLitM (Lean.Doc.Inline Ext)
    | .other (.highlighted hl) content => do
      pure <| .other (.highlighted (← relocateDocMessages (← read) hl)) content
    | i => pure i

  /--
  Re-attaches messages from code embedded in the docstring to a handler's result, if the result is
  highlighted code.
  -/
  relocateBlock : Lean.Doc.Block Ext Ext → ToLitM (Lean.Doc.Block Ext Ext)
    | .other (.highlighted hl) content => do
      pure <| .other (.highlighted (← relocateDocMessages (← read) hl)) content
    | b => pure b

  inlineToLit : Lean.Doc.Inline ElabInline → ToLitM (Lean.Doc.Inline Ext)
    | .text s => pure <| .text s
    | .linebreak s => pure <| .linebreak s
    | .concat xs => .concat <$> xs.mapM inlineToLit
    | .emph xs => .emph <$> xs.mapM inlineToLit
    | .bold xs => .bold <$> xs.mapM inlineToLit
    | .code s => pure <| .code s
    | .math m s => pure <| .math m s
    | .link txt url => (.link · url) <$> txt.mapM inlineToLit
    | .image alt url => pure <| .image alt url
    | .footnote name xs => .footnote name <$> xs.mapM inlineToLit
    | .other (.deferred _) xs =>
      -- TODO deferred checks need a solution here
      .concat <$> xs.mapM inlineToLit
    | .other (.custom val) xs => do
      let xs ← xs.mapM inlineToLit
      let handlers ← getInlineToLiterate
      for h in handlers do
        if let some v ← h val xs then
          return ← relocateInline v
      logWarning m!"No inline handler for {val.typeName}; using fallback content"
      return .concat xs


  blockToLit : Lean.Doc.Block ElabInline ElabBlock → ToLitM (Lean.Doc.Block Ext Ext)
    | .para xs => .para <$> xs.mapM inlineToLit
    | .concat xs => .concat <$> xs.mapM blockToLit
    | .ul items => .ul <$> items.mapM fun x => ListItem.mk <$> x.contents.mapM blockToLit
    | .ol n items => .ol n <$> items.mapM fun x => ListItem.mk <$> x.contents.mapM blockToLit
    | .dl items => .dl <$> items.mapM fun x => DescItem.mk <$> x.term.mapM inlineToLit <*> x.desc.mapM blockToLit
    | .blockquote xs => .blockquote <$> xs.mapM blockToLit
    | .code s => pure <| .code s
    | .other (.deferred _) xs =>
      -- TODO deferred checks need a solution here
      .concat <$> xs.mapM blockToLit
    | .other (.custom val) xs => do
      let xs ← xs.mapM blockToLit
      let handlers ← getBlockToLiterate
      for h in handlers do
        if let some v ← h val xs then
          return ← relocateBlock v
      logWarning m!"No block handler for {val.typeName}; using fallback content"
      return .concat xs

  partToLit (p : Lean.Doc.Part ElabInline ElabBlock Empty) : ToLitM (Lean.Doc.Part Ext Ext Empty) :=
    return { p with
      title := ← p.title.mapM inlineToLit
      content := ← p.content.mapM blockToLit
      subParts := ← p.subParts.mapM partToLit
    }

end


section ImageCollection

/-- Whether a URL string is a relative path (not absolute and not a protocol URL). -/
private def isRelativeImagePath (url : String) : Bool :=
  !url.startsWith "/" && (url.splitOn "://").length <= 1

open MD4Lean in
/-- Collects relative image paths from an MD4Lean document. -/
private partial def collectMdImages (doc : Document) : Array String :=
  doc.blocks.foldl (fun acc b => acc ++ collectBlock b) #[]
where
  collectBlock : Block → Array String
    | .p txt => collectTexts txt
    | .ul _ _ items => items.foldl (fun acc ⟨_, _, _, bs⟩ => acc ++ bs.foldl (fun a b => a ++ collectBlock b) #[]) #[]
    | .ol _ _ _ items => items.foldl (fun acc ⟨_, _, _, bs⟩ => acc ++ bs.foldl (fun a b => a ++ collectBlock b) #[]) #[]
    | .table hd rows =>
      hd.foldl (fun acc ts => acc ++ collectTexts ts) #[]
      ++ rows.foldl (fun acc r => acc ++ r.foldl (fun a ts => a ++ collectTexts ts) #[]) #[]
    | .header _ title => collectTexts title
    | .blockquote bs => bs.foldl (fun acc b => acc ++ collectBlock b) #[]
    | .hr | .html _ | .code _ _ _ _ => #[]

  collectText : Text → Array String
    | .img src _title _alt =>
      let s := Markdown.attrText src
      if isRelativeImagePath s then #[s] else #[]
    | .a _ _ _ xs | .em xs | .strong xs | .del xs | .u xs | .wikiLink _ xs => collectTexts xs
    | .normal _ | .nullchar | .br _ | .softbr _ | .code _ | .entity _ | .latexMath _ | .latexMathDisplay _ | .html _ => #[]

  collectTexts (xs : Array Text) : Array String :=
    xs.foldl (fun acc t => acc ++ collectText t) #[]

open Lean.Doc in
/-- Collects relative image paths from Verso inline content. -/
private partial def collectVersoInlineImages (i : Inline Ext) : Array String :=
  match i with
  | .image _alt url => if isRelativeImagePath url then #[url] else #[]
  | .concat xs | .emph xs | .bold xs => xs.foldl (fun acc x => acc ++ collectVersoInlineImages x) #[]
  | .link xs _ => xs.foldl (fun acc x => acc ++ collectVersoInlineImages x) #[]
  | .footnote _ xs | .other _ xs => xs.foldl (fun acc x => acc ++ collectVersoInlineImages x) #[]
  | .text _ | .linebreak _ | .code _ | .math _ _ => #[]

open Lean.Doc in
/-- Collects relative image paths from a Verso block. -/
private partial def collectVersoBlockImages (b : Block Ext Ext) : Array String :=
  match b with
  | .para xs => xs.foldl (fun acc x => acc ++ collectVersoInlineImages x) #[]
  | .ul items => items.foldl (fun acc i => acc ++ i.contents.foldl (fun a b => a ++ collectVersoBlockImages b) #[]) #[]
  | .ol _ items => items.foldl (fun acc i => acc ++ i.contents.foldl (fun a b => a ++ collectVersoBlockImages b) #[]) #[]
  | .dl items => items.foldl (fun acc i =>
      acc ++ i.term.foldl (fun a t => a ++ collectVersoInlineImages t) #[]
          ++ i.desc.foldl (fun a b => a ++ collectVersoBlockImages b) #[]) #[]
  | .blockquote xs | .concat xs => xs.foldl (fun acc x => acc ++ collectVersoBlockImages x) #[]
  | .other _ xs => xs.foldl (fun acc x => acc ++ collectVersoBlockImages x) #[]
  | .code _ => #[]

open Lean.Doc in
/-- Collects relative image paths from a Verso part. -/
private partial def collectVersoPartImages (p : Part Ext Ext Empty) : Array String :=
  p.title.foldl (fun acc x => acc ++ collectVersoInlineImages x) #[]
  ++ p.content.foldl (fun acc x => acc ++ collectVersoBlockImages x) #[]
  ++ p.subParts.foldl (fun acc x => acc ++ collectVersoPartImages x) #[]

/-- Collects relative image paths from a single `Code` item. -/
private def collectCodeImages : Code → Array String
  | .markdown _ _ doc | .markdownModDoc doc => collectMdImages doc
  | .verso _ _ doc =>
    doc.text.foldl (fun acc b => acc ++ collectVersoBlockImages b) #[]
    ++ doc.subsections.foldl (fun acc p => acc ++ collectVersoPartImages p) #[]
  | .modDoc doc =>
    doc.text.foldl (fun acc b => acc ++ collectVersoBlockImages b) #[]
    ++ doc.sections.foldl (fun acc (_, p) => acc ++ collectVersoPartImages p) #[]
  | .highlighted _ => #[]

/-- Collects all unique relative image paths from module items. -/
private def collectItemImages (items : Array ModuleItem') : Array String :=
  let all := items.foldl (fun acc item =>
    acc ++ item.code.foldl (fun a c => a ++ collectCodeImages c) #[]) #[]
  all.toList.eraseDups.toArray

end ImageCollection

unsafe def go (suppressedNamespaces : Array Name) (extraImports : Array Name) (mod : String) (leanOptions : Options) (importArts : NameMap ImportArtifacts) (out : IO.FS.Stream) : IO UInt32 := do
  try
    initSearchPath (← findSysroot)
    let modName := mod.toName

    let sp ← Compat.initSrcSearchPath
    let sp : SearchPath := (sp : List System.FilePath) ++ [("." : System.FilePath)]
    let fname ← do
      if let some fname ← sp.findModuleWithExt "lean" modName then
        pure fname
      else
        throw <| IO.userError s!"Failed to load {modName} from {sp}"
    let contents ← IO.FS.readFile fname
    let fm := FileMap.ofString contents
    let ictx := Parser.mkInputContext contents fname.toString
    let (headerStx, parserState, msgs) ← Parser.parseHeader ictx
    let imports := headerToImports headerStx
    enableInitializersExecution
    let level := if HeaderSyntax.isModule headerStx then .server else .private
    let env ← importModules (extraImports.map ({module := ·}) ++ imports) {} (loadExts := true) (level := level) (arts := importArts)
    -- Rewrite `weak.` options based on the definitions discovered during imports
    let leanOptions ← Lean.Language.Lean.reparseOptions leanOptions
    let pctx : Frontend.Context := {inputCtx := ictx}

    let opts := leanOptions.mergeBy (fun _ _ v => v) (maxHeartbeats.set {} 10000000)
    let scopes := [{header := "", opts}]
    let commandState := { env, maxRecDepth := defaultMaxRecDepth, messages := msgs, scopes }
    let cmdPos := parserState.pos
    let cmdSt ← IO.mkRef {commandState, parserState, cmdPos}

    let res ← Compat.Frontend.processCommands headerStx pctx cmdSt
    let res := res.updateLeading contents

    -- Report messages resulting from docstring conversion explicitly and separately. This ensures
    -- that warnings from e.g. missing handlers surface as they should, without double-reporting all
    -- messages from the original.
    let savedMsgs ← cmdSt.modifyGet fun s =>
      (s.commandState.messages, { s with commandState.messages := .empty })
    let hls ← try
      let hls ← (Frontend.runCommandElabM <| liftTermElabM <| highlightFrontendResult' res (suppressNamespaces := suppressedNamespaces.toList)) pctx cmdSt
      pure hls
    finally
      let innerMsgs ← cmdSt.modifyGet fun s =>
        (s.commandState.messages, { s with commandState.messages := .empty })
      for m in innerMsgs.toArray do
        IO.eprint (← m.toString)
      cmdSt.modify ({ · with commandState.messages := savedMsgs ++ innerMsgs })

    let env := (← cmdSt.get).commandState.env

    let items : Array ModuleItem' := hls.zip (res.syntax) |>.map fun (hl, stx) => {
      defines := hl.foldl (init := #[]) fun
        | out, .highlighted h => out ++ h.definedNames.toArray
        | out, _ => out,
      kind := stx.getKind,
      range := stx.getRange?.map fun ⟨s, e⟩ => (fm.toPosition s, fm.toPosition e),
      code := hl,
    }

    let images := collectItemImages items
    let items := exportItems items

    out.putStrLn (json%{"module": $mod, "items": $(toJson items), "images": $(toJson images)}).compress

    return (0 : UInt32)

  catch e =>
    IO.eprintln s!"error finding highlighted code: {toString e}"
    return 2

structure Config where
  suppressedNamespaces : Array Name := #[]
  mod : String
  outFile : Option String := none
  extraImports : Array Name := #[]
  leanOptions : Options := {}
  importArts : NameMap ImportArtifacts := {}

/--
Parses a `-Dname=value` flag into a Lean option, registering it in `opts`.  A registered option's
value is parsed according to its declaration. Other options are stored as strings, to be parsed
after their declarations have been imported.
-/
private def parseDOption (arg : String) (opts : Options) : IO Options := do
  let arg := arg.drop 2  -- drop "-D"
  let parts := arg.split "=" |>.toList
  match parts with
  | [name, value] =>
    let name := String.toName name.copy
    let value := value.copy
    if let some decl := (← getOptionDecls).find? name then
      match decl.defValue with
      | .ofBool _ =>
        match value with
        | "true" => return opts.setBool name true
        | "false" => return opts.setBool name false
        | _ => throw <| .userError s!"Invalid boolean value for option {name}: {value}"
      | .ofNat _ =>
        if let some n := value.toNat? then
          return opts.insert name (DataValue.ofNat n)
        else
          throw <| .userError s!"Invalid natural number value for option {name}: {value}"
      | .ofInt _ =>
        if let some n := value.toInt? then
          return opts.insert name (DataValue.ofInt n)
        else
          throw <| .userError s!"Invalid integer value for option {name}: {value}"
      | .ofString _ =>
        -- No quote removal needed: the shell removes quotes and interprets escapes before we see the
        -- value
        return opts.insert name (DataValue.ofString value)
      | .ofName _ =>
        return opts.insert name (DataValue.ofName (String.toName value))
      | .ofSyntax _ =>
        throw <| .userError s!"Cannot set syntax-valued option {name} via -D flag"
    else
      return opts.insert name (DataValue.ofString value)
  | _ => throw <| .userError s!"Invalid -D option: {arg}"

def Config.fromArgs (args : List String) : IO Config := go {mod := ""} args
where
  go (cfg : Config) : List String → IO Config
    | "--suppress-namespace" :: more =>
      if let ns :: more := more then
        go { cfg with suppressedNamespaces := cfg.suppressedNamespaces.push ns.toName } more
      else
        throw <| .userError "No namespace given after --suppress-namespace"
    | "--suppress-namespaces" :: more => do
      if let file :: more := more then
        let contents ← IO.FS.readFile file
        let nss' := contents.splitToList (·.isWhitespace) |>.filter (!·.isEmpty) |>.map (·.toName)
        go { cfg with suppressedNamespaces := cfg.suppressedNamespaces ++ nss' } more
      else
        throw <| .userError "No namespace file given after --suppress-namespaces"
    | "--setup" :: more => do
      if let file :: more := more then
        let setup ← ModuleSetup.load file
        go { cfg with importArts := setup.importArts } more
      else
        throw <| .userError "No setup file given after --setup"
    | "--import" :: more => do
      if let mod :: more := more then
        go { cfg with extraImports := cfg.extraImports.push mod.toName } more
      else
        throw <| .userError "No import given after --import"
    | arg :: more => do
      if arg.startsWith "-D" then
        let opts ← parseDOption arg cfg.leanOptions
        go { cfg with leanOptions := opts } more
      else if cfg.mod.isEmpty then
        go { cfg with mod := arg } more
      else if cfg.outFile.isNone then
        go { cfg with outFile := some arg } more
      else
        throw <| .userError s!"Didn't understand remaining arguments: {arg :: more}"
    | [] =>
      if cfg.mod.isEmpty then
        throw <| .userError "No module provided"
      else
        pure cfg

unsafe def main (args : List String) : IO UInt32 := do
  try
    let {suppressedNamespaces, mod, outFile, extraImports, leanOptions, importArts} ← Config.fromArgs args
    if mod.isEmpty then throw <| .userError s!"No import module provided"
    match outFile with
    | none =>
      go suppressedNamespaces extraImports mod leanOptions importArts (← IO.getStdout)
    | some outFile =>
      if let some p := (outFile : System.FilePath).parent then
        IO.FS.createDirAll p
      IO.FS.withFile outFile .write fun h =>
        go suppressedNamespaces extraImports mod leanOptions importArts (.ofHandle h)
  catch e =>
    IO.eprintln e
    IO.println helpText
    pure 1
