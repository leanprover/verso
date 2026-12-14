/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Jason Reed
-/
module
public import SubVerso.Highlighting
import Verso.Method
public import Verso.Output.TeX
public import Verso.Doc.TeX
public import Verso.Code.Highlighted

open SubVerso.Highlighting
open Verso.Doc.TeX (escapeForVerbatim verbatimInline GenreTeX TeXT)
open Verso.Output
open Lean (Json ToJson FromJson Quote)
open Std (HashMap)


namespace SubVerso.Highlighting

/--
Given an already escaped-for-verbatim string, and a token kind,
returns TeX to display that token appropriately syntax-highlighted.
-/
public def highlightToken : String → Token.Kind → TeX
| c, .keyword _ _ _ => .raw s!"\\textbf\{{c}}"
| c, .const .. => .raw c
| c, .anonCtor .. => .raw c
| c, .option _ _ _ => .raw c
| c, .var .. => .raw s!"\\textit\{{c}}"
| c, .str _ _ => .raw c
| c, .docComment => .raw c
| c, .sort _ => .raw c
| c, .levelVar _ => .raw c
| c, .levelConst _ => .raw c
| c, .moduleName _ => .raw c
| c, .levelOp _ => .raw c
| c, .withType _ => .raw c
| c, .delim .. => .raw c
| c, .wildcard .. => .raw c
| c, .num .. => .raw c
| c, .char .. => .raw c
| c, .lineComment => .raw c
| c, .blockComment => .raw c
| c, .commentDelim => .raw c
| c, .operator .. => .raw c
| c, .bracket .. => .raw c
| c, .separator .. => .raw c
| c, .unknown => .raw c

defmethod Highlighting.Token.toVerbatimTeX (t : Highlighting.Token) (lineBreaks : Bool := false) : Verso.Output.TeX :=
  highlightToken (escapeForVerbatim t.content lineBreaks) t.kind

/--
Renders each line of `str` with `line`, ending the open message decorations before each line break
and resuming them after the next line's indentation.

`decorations` contains the commands that open the enclosing decorations, outermost first. Blank
lines and indentation are outside the decorations.
-/
private def linesToVerbatimTeX (decorations : Array String) (str : String)
    (line : String → Verso.Output.TeX) : Verso.Output.TeX := Id.run do
  let lines := (str.splitOn "\n").toArray
  let render (l : String) : Verso.Output.TeX := if l.isEmpty then .seq #[] else line l
  let mut out : Array Verso.Output.TeX := #[render lines[0]!]
  -- Whether the decorations are open at the end of the output so far
  let mut isOpen := true
  for h : i in 1...lines.size do
    let l := lines[i]
    if isOpen then out := out.push (.raw ("".pushn '}' decorations.size))
    let indent := l.takeWhile (· == ' ') |>.copy
    let rest := l.drop indent.length |>.copy
    out := out.push (.raw ("\n" ++ indent))
    if rest.isEmpty && i + 1 < lines.size then
      isOpen := false
    else
      out := out ++ decorations.map .raw
      out := out.push (render rest)
      isOpen := true
  return .seq out

open Verso.Output.TeX in
/--
Renders highlighted code inside the message decorations whose opening commands are `decorations`.
-/
private def toVerbatimTeXIn (lineBreaks : Bool) (decorations : Array String) :
    Highlighted → Verso.Output.TeX
  | .token t =>
    linesToVerbatimTeX decorations t.content fun l => highlightToken (escapeForVerbatim l lineBreaks) t.kind
  | .text str => linesToVerbatimTeX decorations str (.raw <| escapeForVerbatim · lineBreaks)
  | .seq hts => .seq <| hts.map (toVerbatimTeXIn lineBreaks decorations)
  | .span info content =>
     if h : info.size > 0 then
       let decoration := s!"\\{info[0].1.toString}Decorate\{"
       .seq #[.raw decoration, toVerbatimTeXIn lineBreaks (decorations.push decoration) content, .raw "}"]
     else toVerbatimTeXIn lineBreaks decorations content
  | .tactics _info _start _end content => toVerbatimTeXIn lineBreaks decorations content
  | .point _kind _info => \TeX{"[Point]"}
  | .unparsed str => linesToVerbatimTeX decorations str (.raw <| escapeForVerbatim · lineBreaks)

/--
Returns TeX that is appropriate for the content of a `\Verb` environment (from package `fancyvrb`)
with command characters `\`, `{`, and `}`.

When `lineBreaks` is true, inserts line break opportunities in identifiers.
-/
public defmethod Highlighted.toVerbatimTeX (h : Highlighted) (lineBreaks : Bool := false) : Verso.Output.TeX :=
  toVerbatimTeXIn lineBreaks #[] h

def verbatimBlock (t : Verso.Output.TeX) : Verso.Output.TeX :=
  .seq #[.raw "\\begin{LeanVerbatim}\n", t, .raw "\n\\end{LeanVerbatim}\n"]

public defmethod Highlighting.Token.toTeX [Monad m] [GenreTeX g m] (t : Highlighting.Token) :
    TeXT g m Verso.Output.TeX :=
  verbatimInline (t.toVerbatimTeX (lineBreaks := true))

public defmethod Highlighted.toTeX [Monad m] [GenreTeX g m] (t : Highlighted) :
    TeXT g m Verso.Output.TeX :=
  let strip := t.trimOneTrailingNl.trimOneLeadingNl
  if strip.isEmpty then
    pure .empty
  else if strip.containsNewline then
    pure <| verbatimBlock (strip.toVerbatimTeX (lineBreaks := false))
  else
    verbatimInline (strip.toVerbatimTeX (lineBreaks := true))


open Verso.Output.TeX in
public defmethod Highlighted.Goal.toTeX [Monad m] [GenreTeX g m] (h : Highlighted.Goal Highlighted) : TeXT g m Verso.Output.TeX := do
  let {name, goalPrefix, hypotheses, conclusion, ..} := h
  let mut rows : Array TeX := #[]
  let verbatim (t : Verso.Output.TeX) : Verso.Output.TeX :=
    .seq #[.raw "\\LeanVerb|", t, .raw "|"]
  if let some n := name then
    rows := rows ++ #[\TeX{\textbf{"case"} " " \Lean{n}}]

  let toRow (h : Highlighted.Hypothesis Highlighted) : TeXT g m Verso.Output.TeX  := do
    let namesTeX := (← h.names.mapM (·.toTeX)).toList.intersperse (.text " ")
    pure <| .seq #[namesTeX, .text " : ", (← h.typeAndVal.toTeX)]
  rows := rows ++ (← hypotheses.mapM toRow)
  rows := rows ++ #[verbatim (goalPrefix) ++ (← conclusion.toTeX)]
  pure \TeX{\begin{tabular}{"l"} \Lean{rows.map (· ++ .raw r#"\\"#)} \end{tabular}}

open Verso.Output.TeX in
partial def messageContentsToVerbatimTeX [Monad m] [GenreTeX g m] (h : Highlighted.MessageContents Highlighted) (expandTraces : List Lean.Name := []): TeXT g m Verso.Output.TeX :=
  match h with
  | .text str => pure str
  | .goal g => pure g.toString
  | .term t => pure t.toVerbatimTeX
  | .trace cls msg children collapsed => do
    let thisMsg ← messageContentsToVerbatimTeX msg
    if !collapsed || cls ∈ expandTraces then
      return \TeX{
        \begin{expandedtrace}{\Lean{thisMsg}}
          \Lean{← children.mapM messageContentsToVerbatimTeX}
        \end{expandedtrace}
      }
    else
      return \TeX{
        \begin{collapsedtrace}{\Lean{thisMsg}}
        \end{collapsedtrace}
      }

  | .append mcs => do
      -- We are doing this two-step dance only because lean can't see termination
      -- when we directly call mcs.mapM messageContentsToVerbatimTeX. This probably
      -- wouldn't be necessary if there were appropriate @[wf_preprocess] lemmas for mapM.
      let contentsM := mcs.map messageContentsToVerbatimTeX
      let contents ← contentsM.mapM id
      pure (.seq contents)

public defmethod Highlighted.Message.toTeX [Monad m] [GenreTeX g m] (h : Highlighted.Message) (expandTraces : List Lean.Name := []) : TeXT g m Verso.Output.TeX := do
  let {severity, contents} := h
  -- These colors are defined in our standard LaTeX preamble as `errorColor`, `warningColor`, and `infoColor`
  let rulecolor := s!"{severity}Color"
  let body ← messageContentsToVerbatimTeX contents expandTraces
  pure <| .seq #[
    .raw s!"\\begin\{LeanVerbatim}[formatcom=\\color\{{rulecolor}}, framesep=2mm, vspace=0pt, framerule=1.25mm, frame=leftline]\n",
    body,
    .raw "\n\\end{LeanVerbatim}\n"
  ]

public defmethod Highlighted.Message.toTeXInlinePlain [Monad m] [GenreTeX g m] (h : Highlighted.Message) (expandTraces : List Lean.Name := []) : TeXT g m Verso.Output.TeX := do
  pure <| .seq #[
    .raw r#"\LeanVerb|"#,
    escapeForVerbatim <| h.contents.toString expandTraces,
    .raw "|"
  ]
