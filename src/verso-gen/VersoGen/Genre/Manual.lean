/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Genre.Basic

set_option doc.verso true

namespace VersoGen.Genre

open VersoGen.Doc.SurfaceDoc VersoGen.Random VersoGen.Text Plausible

/-- A Lean name that ends with random hexadecimal digits. -/
private def leanName : LoremGen String := do
  let w := bareWord (← Lorem.word) |>.toLower
  let w := if w.isEmpty then "lorem" else w
  let n := (← Gen.choose Nat 0 (2 ^ 32 - 1) (Nat.zero_le _)).val
  return s!"{w}_{(BitVec.ofNat 32 n).toHex}"

/-- The tactics that close the goals of generated theorems. -/
def closingTactics : List String := ["decide", "omega", "simp", "rfl"]

/-- Generates a Lean command, as lines. -/
private def leanCommand (params : Params) : LoremGen (Array String) := do
  let a := (← Gen.choose Nat 0 50 (by decide)).val
  let b := (← Gen.choose Nat 0 50 (by decide)).val
  match (← Gen.choose Nat 0 2 (by decide)).val with
  | 0 => return #[s!"def {← leanName} : Nat := {a}"]
  | 1 =>
    let sleep := if params.proofWeight > 0 then #[s!"  sleep {params.proofWeight}"] else #[]
    return #[s!"theorem {← leanName} : {a} + {b} = {a + b} := by"] ++ sleep ++
      #["  " ++ (← Gen.elements closingTactics (by decide))]
  | _ => return #[s!"example : {a} < {a + b + 1} := by decide"]

/-- A command in some Lean code, with the text of its first and last lines. -/
structure LeanCommand where
  /-- The index of the command's first line in the code. -/
  start : Nat
  /-- The number of lines of the command. -/
  lineCount : Nat
  firstLine : String
  lastLine : String

/--
The commands of some Lean code.

Commands are separated by blank lines.
-/
def leanCommands (lines : Array String) : Array LeanCommand := Id.run do
  let mut out := #[]
  let mut current? : Option LeanCommand := none
  for (l, i) in lines.zipIdx do
    if l.isEmpty then
      if let some cmd := current? then out := out.push cmd
      current? := none
    else
      current? := match current? with
        | some cmd => some { cmd with lineCount := cmd.lineCount + 1, lastLine := l }
        | none => some { start := i, lineCount := 1, firstLine := l, lastLine := l }
  if let some cmd := current? then out := out.push cmd
  return out

/--
The declaration, the statement and the text after {lit}`by` of the first line of a generated theorem
or example, or {name}`none` for a line of another form.
-/
def proofHeader? (line : String) : Option (String × String × String) :=
  match line.splitOn " : " with
  | [decl, rest] =>
    match rest.splitOn " := by" with
    | [statement, afterBy] => some (decl, statement, afterBy)
    | _ => none
  | _ => none

/--
The proof state sites of a generated theorem or example whose lines are {name}`cmdLines`, starting
at line {name}`start` of the code.

A theorem has a site at the end of its first line and at the start and end of each tactic. An
example has a site after {lit}`by` and at the start and end of its tactic. Before the closing
tactic, the proof state has one goal, the statement, and after it the proof state has no goals.
Other commands have no sites, and neither do theorems and examples whose lines differ from those
made by the generator.
-/
def commandProofStates (start : Nat) (cmdLines : Array String) : Array ProofStateSite := Id.run do
  let some first := cmdLines[0]? | return #[]
  let some (decl, statement, afterBy) := proofHeader? first | return #[]
  -- The proof state before the closing tactic
  let goal := #["⊢ " ++ statement]
  let closes (tactic : String) := closingTactics.contains tactic
  if decl.startsWith "theorem " && afterBy.isEmpty then
    let tactics := cmdLines.extract 1
    let some last := tactics.back? | return #[]
    unless tactics.pop.all (·.startsWith "  sleep ") && last.startsWith "  " &&
        closes (last.drop 2).copy do
      return #[]
    let mut sites := #[{ line := start, pos := first.rawEndPos, goals := goal }]
    for (tactic, i) in tactics.zipIdx do
      let after := if i + 1 == tactics.size then #[] else goal
      sites := sites ++ #[{ line := start + 1 + i, pos := ⟨2⟩, goals := goal },
        { line := start + 1 + i, pos := tactic.rawEndPos, goals := after }]
    return sites
  else if decl == "example" && cmdLines.size == 1 && afterBy.startsWith " " &&
      closes (afterBy.drop 1).copy then
    let byEnd : String.Pos.Raw := ⟨first.utf8ByteSize - afterBy.utf8ByteSize⟩
    return #[{ line := start, pos := byEnd, goals := goal },
      { line := start, pos := byEnd.increaseBy 1, goals := goal },
      { line := start, pos := first.rawEndPos, goals := #[] }]
  else return #[]

/--
Contents that are Lean commands separated by blank lines: definitions, examples and theorems. Each
theorem's proof sleeps for {name}`Params.proofWeight` milliseconds. Commands may be added or
removed, and proof steps may change.
-/
def leanContent : CodeBlockContent where
  generate params := do
    let mut out := #[]
    for i in 0...(← Gen.choose Nat 1 3 (by decide)).val do
      out := out ++ (if i > 0 then #[""] else #[]) ++ (← leanCommand params)
    return out
  edits params lines :=
    let cmds := leanCommands lines
    [ do
        let cmd ← leanCommand params
        if h : 0 < cmds.size then
          let ⟨i, _, hi⟩ ← Gen.chooseNatLt 0 cmds.size h
          let s := cmds[i].start
          return some {
            label := "add command", start := s, count := 0,
            lines := (cmd ++ #[""]).map Unidentified.Line.mk
          }
        else
          return some {
            label := "add command", start := lines.size, count := 0,
            lines := cmd.map Unidentified.Line.mk
          },
      do
        if h : 1 < cmds.size then
          let ⟨i, _, hi⟩ ← Gen.chooseNatLt 0 cmds.size (by grind)
          let { start := s, lineCount := n, .. } := cmds[i]
          -- The command goes with the blank line that follows it, or else the one before it.
          if s + n < lines.size then
            return some { label := "remove command", start := s, count := n + 1, lines := #[] }
          else
            return some { label := "remove command", start := s - 1, count := n + 1, lines := #[] }
        else return none,
      do
        let proofs := cmds.filter fun cmd =>
          cmd.lineCount ≥ 2 && cmd.firstLine.startsWith "theorem"
        if h : 0 < proofs.size then
          let ⟨i, _, hi⟩ ← Gen.chooseNatLt 0 proofs.size h
          let proof := proofs[i]
          let last := proof.start + proof.lineCount - 1
          let current := proof.lastLine.trimAscii
          let others := closingTactics.filter (·.toSlice != current)
          if h : 0 < others.length then
            let tac ← Gen.elements others h
            return some {
              label := "change proof step", start := last, count := 1,
              lines := #[Unidentified.Line.mk ("  " ++ tac)]
            }
          else return none
        else return none
    ]
  -- Theorems and examples are proofs, and their headers end on their first lines.
  proofs lines :=
    (leanCommands lines).filterMap fun cmd =>
      if cmd.firstLine.startsWith "theorem" || cmd.firstLine.startsWith "example" then
        some (cmd.start, cmd.start + cmd.lineCount - 1)
      else none
  proofStates lines :=
    (leanCommands lines).flatMap fun cmd =>
      commandProofStates cmd.start (lines.extract cmd.start (cmd.start + cmd.lineCount))

/--
The manual genre profile: the {lit}`Manual` genre with {lit}`verso-manual`'s directives, roles and
metadata.
-/
public def manualProfile : GenreProfile where
  name := "manual"
  imports := ["VersoManual"]
  opens := ["Verso.Genre", "Manual", "Verso.Stem", "Verso.Stem.InlineLean"]
  genre := "Manual"
  directives := [
    { name := "paragraph", contains := [.para, .ul, .ol, .code] },
    { name := "draft",
      contains := BlockKind.exceptDefinitions }
  ]
  codeBlocks :=
    [{ name := "lean", args := Gen.elements ["", "-show"] (by decide), content := leanContent }]
  commands :=
    [{ name := "docstring",
       args := Gen.elements ["Nat.add", "List.map", "Array.push", "Option.map"] (by decide) }]
  roles := [
    { name := "draft" },
    { name := "margin" },
    { name := "lean", inlineContent := false,
      code := Gen.elements ["1 + 1", "Nat.succ 2", "[1, 2, 3]", "(3 : Nat)"] (by decide) },
    { name := "name", inlineContent := false,
      code := Gen.elements ["Nat", "List.map", "Nat.add", "Array"] (by decide) }
  ]
  metadata := [
    { name := "tag", value := quoted Lorem.label },
    { name := "shortTitle", value := quoted Lorem.title },
    { name := "number", value := Gen.elements ["true", "false"] (by decide) },
    { name := "draft", value := Gen.elements ["true", "false"] (by decide) }
  ]
