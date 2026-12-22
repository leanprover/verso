/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Command
public import Lean.DocString.Syntax
public import Lean.Fmt.FmtM.Main
import all Lean.Fmt.FmtM.Main
import Lean.Fmt.FmtM.Basic
import Lean.Fmt.FmtM.Comments
import Lean.Fmt.FmtM.LineInfo
public import VersoStem.InlineLean.LongLines

/-!
Formatting of the Lean code in a `lean` code block with Lean's formatter, at a given width.
-/

namespace Verso.Stem.InlineLean

open Lean Fmt Elab Command

/--
Rebuilds `d` with costs that render at the width `w` and the optimality cutoff width `W`.

The result has the sharing of `d`: a node that `d` reaches along several paths becomes one node of
the result. The formatter's caches are keyed on pointers, so they see this sharing.
-/
public partial def Doc.withWidth (w W : Nat) (d : Doc FmtCost) : Doc (DefaultCost w W) :=
  goMemoized d |>.run' {}
where
  goMemoized (d : Doc FmtCost) :
      StateM (Std.HashMap (PtrKey (Doc FmtCost)) (Doc (DefaultCost w W)))
        (Doc (DefaultCost w W)) := do
    let key := unsafe PtrKey.ofKey d
    if let some d' := (← get).get? key then
      return d'
    let d' ← go d
    modify (·.insert key d')
    return d'
  go : Doc FmtCost →
      StateM (Std.HashMap (PtrKey (Doc FmtCost)) (Doc (DefaultCost w W))) (Doc (DefaultCost w W))
    | .failure => return .failure
    | .newline f => return .newline f
    | .text s => return .text s
    | .tagged id d => return .tagged id (← goMemoized d)
    | .flattened d => return .flattened (← goMemoized d)
    | .unflattenable d => return .unflattenable (← goMemoized d)
    | .indented n isCumulative d => return .indented n isCumulative (← goMemoized d)
    | .aligned d => return .aligned (← goMemoized d)
    | .unindented onlyNonCumulative d => return .unindented onlyNonCumulative (← goMemoized d)
    | .final d => return .final (← goMemoized d)
    | .initial d => return .initial (← goMemoized d)
    | .free d => return .free (← goMemoized d)
    | .guarded p d => return .guarded p (← goMemoized d)
    | .costing c d =>
      let c' : DefaultCost w W := {
        failureFallbackPenalty := c.failureFallbackPenalty
        overflowCost := c.overflowCost
        overflowFallbackPenalty := c.overflowFallbackPenalty
        heightCost := c.heightCost
        heightFallbackPenalty := c.heightFallbackPenalty
      }
      return .costing c' (← goMemoized d)
    | .either a b => return .either (← goMemoized a) (← goMemoized b)
    | .append a b => return .append (← goMemoized a) (← goMemoized b)

/--
Formats the command `stx` at the width `width`, as `Lean.Fmt.commandMain` does at width 100. The
result is `none` when the formatter fails.
-/
public def formatCommand (ctx : Fmt.Context) (width : Nat) (stx : Syntax) :
    Except Fmt.Error (Option CommandRendering) := do
  try
    let stx := resolveChoiceNodes ctx stx
    let comments ←
      collectComments ctx.env ctx.opts (getCommentCollectors ctx.env) ctx.lineInfos stx
    let r ←
      FmtM.run ctx do
        let leading ← fmtLeadingWithRetainedNewlinesAndComments stx
        let doc ← fmt stx
        let trailing ← fmtTrailingWithRetainedNewlinesAndComments stx
        return leading ++ doc ++ trailing
    let (doc, syntaxToTags) := tryInsertingComments r.value.doc comments r.freshTagId r.tags
    let doc := Doc.withWidth width (max 200 (2 * width)) doc
    let output ←
      format? width (max 200 (2 * width)) doc (taintedResolution := false)
        |>.mapError (Error.ofFormattingError stx)
    let syntaxToRendered := connectTags syntaxToTags output.tags
    let protectedRanges :=
      syntaxToRendered.fold (init := #[]) fun ranges range (_, kind) =>
        if kind matches .text | .raw then ranges.push range else ranges
    let (syntaxToRenderedNodes, syntaxToRenderedWhitespace) :=
      syntaxToRendered.partition fun _ (_, kind) => !(kind matches .whitespace)
    let syntaxToRenderedNodes := syntaxToRenderedNodes.map fun _ (ranges, _) => ranges
    let syntaxToRenderedWhitespace := syntaxToRenderedWhitespace.map fun _ (ranges, _) => ranges
    let renderedLineComments :=
      comments.fold (init := #[]) fun acc _ cs =>
        cs.foldl (init := acc) fun acc c =>
          if c.kind matches .lineComment then
            match syntaxToRenderedWhitespace.get? c.originalWhitespaceRange with
            | some subslices => acc ++ subslices.toArray.map (·.startInclusive.offset)
            | none => acc
          else
            acc
    let comments := filterAlreadyFormattedComments comments syntaxToRenderedWhitespace
    let (rendering, insertions) :=
      insertComments width output.rendering.toSlice syntaxToRenderedNodes comments protectedRanges
        renderedLineComments
    let units := renderedUnits stx syntaxToRenderedNodes insertions
    return some { rendering, units }
  catch _ =>
    return none

/--
The width that a `lean` code block is formatted at: the line length of its long-line warning, or
100 when the warning is off.
-/
public def getFormatWidth [Monad m] [MonadOptions m] : m Nat :=
  return (← getWarnLineLength).getD 100

/-- What the code action that formats a `lean` code block needs. -/
public structure LeanCodeFormatting where
  /-- The code block. -/
  code : Doc.VersoCodeBlock
  /-- The code block's commands, each with the command state before it. -/
  commands : Array (Syntax × Command.State)
  /-- The info trees of the commands. -/
  infoTrees : Array InfoTree
  /-- The width to format at. -/
  width : Nat
deriving TypeName

/--
The block's code with its indentation removed, and for the start of each line, its position in
this code and in the file `text`.
-/
def codeLines (code : Doc.VersoCodeBlock) (text : FileMap) :
    Option (String × Array (String.Pos.Raw × String.Pos.Raw)) := do
  let mut dedented := ""
  let mut starts := #[]
  for line in code.getVersoCodeBlockLines do
    let value := line.getVersoCodeLine
    let pos ← line.raw.getPos?
    -- Positions in a line map to the file by an offset only when the line is its source text.
    guard <| pos.extract text.source ⟨pos.byteIdx + value.utf8ByteSize⟩ == value
    starts := starts.push (dedented.rawEndPos, pos)
    dedented := dedented ++ value
  return (dedented, starts)

/--
Formats the code of a `lean` code block. The result replaces the block's code, from its first line
token to the end of its last line. It is `none` when the code can't be formatted or doesn't change.

The code is formatted with its indentation removed, so each command starts at column 0. A command
that the formatter fails to render, or whose rendering the parser reads differently, keeps its
source text.
-/
public def LeanCodeFormatting.format (f : LeanCodeFormatting) (text : FileMap) : Option String := do
  let (some start, some stop) := (f.code.raw.getPos?, f.code.raw.getTailPos?) | none
  let (code, starts) ← codeLines f.code text
  let indent := (text.toPosition start).column
  let ictx := Parser.mkInputContext code "<code block>"
  let codeText := ictx.fileMap
  -- The commands are parsed again from the code without its indentation.
  let mut pos : String.Pos.Raw := 0
  let mut cmds := #[]
  for (orig, cmdState) in f.commands do
    let scope := cmdState.scopes.head!
    let pmctx := {
      env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    -- Only the first command has leading text. The others start after the trailing text of the
    -- command before them.
    let before : Parser.ModuleParserState :=
      { pos, leadingStartPos? := if pos == 0 then some 0 else none }
    let (stx, after, msgs) := Parser.parseCommand ictx pmctx before .empty
    guard <| !msgs.hasErrors && !stx.hasMissing && stx.getKind == orig.getKind
    cmds := cmds.push (stx, before, after, cmdState)
    pos := after.pos
  guard <| ictx.atEnd pos
  let lineInfos := collectSyntaxLineInfos (mkNullNode (cmds.map (·.1)))
  let resolveChoiceNode (range : Syntax.Range) := do
    let start := mapPos starts range.start (isStop := false)
    let stop := mapPos starts range.stop (isStop := true)
    f.infoTrees.findSome? (findChoiceResolution? · ⟨start, stop⟩)
  let mut rendered := ""
  for (stx, before, after, cmdState) in cmds do
    let scope := cmdState.scopes.head!
    let ctx : Fmt.Context := {
      env := cmdState.env, text := codeText, resolveChoiceNode, opts := scope.opts, lineInfos }
    let raw (_ : Unit) :=
      (commandRaw ctx stx).toOption.getD (before.pos.extract code after.pos)
    let piece :=
      if stx.isOfKind ``Parser.Command.eoi then raw ()
      else match formatCommand ctx f.width stx with
        | .ok (some rendering) =>
          let cmdData := ⟨stx, after, cmdState⟩
          let prevCmdData := ⟨.missing, before, cmdState⟩
          match reparseRendering ictx cmdData prevCmdData rendering.rendering with
          | some reparsed =>
            if (checkReparse reparsed rendering).isSome then raw () else rendering.rendering
          | none => rendering.rendering
        | _ => raw ()
    rendered := rendered ++ piece
  let formatted := indentLines indent (normalize rendered)
  guard <| formatted != start.extract text.source stop
  return formatted
where
  /--
  The position in the file of the position `pos` in the code, where `starts` has the starts of the
  code's lines. The end of a line maps to the end of the line in the file when `isStop`.
  -/
  mapPos (starts : Array (String.Pos.Raw × String.Pos.Raw)) (pos : String.Pos.Raw)
      (isStop : Bool) : String.Pos.Raw := Id.run do
    let mut result := pos
    for (codePos, filePos) in starts do
      if codePos < pos || (codePos == pos && !isStop) then
        result := ⟨filePos.byteIdx + pos.byteIdx - codePos.byteIdx⟩
    return result
  /-- Indents each non-empty line of `s` after the first by `indent` spaces. -/
  indentLines (indent : Nat) (s : String) : String :=
    let pad := "".pushn ' ' indent
    s.foldl (init := ("", false)) (fun (out, atLineStart) c =>
      let out := if atLineStart && c != '\n' then out ++ pad else out
      (out.push c, c == '\n')) |>.1
