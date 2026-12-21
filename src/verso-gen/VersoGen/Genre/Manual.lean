/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Genre.Basic
import VersoGen.Genre.Minimal

set_option doc.verso true

namespace VersoGen.Genre

open VersoGen.Doc.SurfaceDoc VersoGen.Random VersoGen.Text Plausible

/-- A Lean name that ends with random hexadecimal digits. -/
private def leanName : LoremGen String := do
  let w := bareWord (← Lorem.word) |>.toLower
  let w := if w.isEmpty then "lorem" else w
  let n := (← Gen.choose Nat 0 (2 ^ 32 - 1) (Nat.zero_le _)).val
  return s!"{w}_{(BitVec.ofNat 32 n).toHex}"

/-- The tactics that close the goals of generated theorems about sums of numerals. -/
def closingTactics : List String := ["decide", "omega", "simp", "rfl"]

/-- The proofs of a generated hypothesis of type {lit}`True`. -/
def trueProofs : List String := ["trivial", "True.intro"]

/-- The number of spaces at the start of {name}`line`. -/
def indentation (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length

/--
A tactic line, indented by {name}`indent`, that adds the hypothesis {name}`name` of type
{lit}`True` with the proof {name}`proof`.
-/
def trueHave (indent : Nat) (name proof : String) : String :=
  "".pushn ' ' indent ++ s!"have {name} : True := {proof}"

/--
The proof of the hypothesis of a line made by {name}`trueHave`, or {name}`none` for a line of
another form.
-/
def trueHaveProof? (line : String) : Option String := do
  let [have_, proof] := (line.drop (indentation line)).copy.splitOn " := " | none
  guard (have_.startsWith "have " && have_.endsWith " : True" && trueProofs.contains proof)
  return proof

/--
Generates a Lean command of the kind {name}`kind`, as lines: a definition, an example, or a theorem.
A theorem is about a sum of numerals, or it introduces a variable, has hypotheses, proves a
{lit}`have` or splits a conjunction into bullets. Each theorem's proof sleeps for
{name}`Params.proofWeight` milliseconds. From kind 3 on, the command is a theorem about a variable.
-/
private def leanCommandOf (params : Params) (kind : Nat) : LoremGen (Array String) := do
  let a := (← Gen.choose Nat 0 50 (by decide)).val
  let b := (← Gen.choose Nat 0 50 (by decide)).val
  let sleep := if params.proofWeight > 0 then #[s!"  sleep {params.proofWeight}"] else #[]
  match kind with
  | 0 => return #[s!"def {← leanName} : Nat := {a}"]
  | 1 =>
    return #[s!"theorem {← leanName} : {a} + {b} = {a + b} := by"] ++ sleep ++
      #["  " ++ (← Gen.elements closingTactics (by decide))]
  | 2 => return #[s!"example : {a} < {a + b + 1} := by decide"]
  | 3 =>
    return #[s!"theorem {← leanName} : ∀ (x : Nat), x + {a} = {a} + x := by", "  intro x",
      trueHave 2 (← leanName) "trivial"] ++ sleep ++ #["  omega"]
  | 4 =>
    return #[s!"theorem {← leanName} (x : Nat) (h : {a} < x) : {a} < x + {b} := by",
      s!"  have h2 : {a} < x + {b} := by", "    omega"] ++ sleep ++ #["  exact h2"]
  | _ =>
    return #[s!"theorem {← leanName} (x : Nat) : x + {a} = {a} + x ∧ {a} ≤ x + {a} := by"] ++
      sleep ++ #["  constructor", "  · omega", "  · omega"]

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

/-- A goal of a generated proof. -/
structure ProofGoal where
  /-- The goal's case name, if it has one. -/
  case? : Option String := none
  /-- The hypotheses, in order, each as its name and its type. -/
  hyps : Array (String × String) := #[]
  target : String

/--
The goal as a response to {lit}`$/lean/plainGoal` shows it: its case name, its hypotheses on lines
of their own, and its target after {lit}`⊢ `. Consecutive hypotheses of the same type share a line.
-/
def ProofGoal.show (g : ProofGoal) : String :=
  let groups := g.hyps.foldl (init := (#[] : Array (Array String × String))) fun acc (n, t) =>
    match acc.back? with
    | some (ns, t') => if t' == t then acc.pop.push (ns.push n, t) else acc.push (#[n], t)
    | none => acc.push (#[n], t)
  let hyps := groups.toList.map fun (ns, t) => s!"{" ".intercalate ns.toList} : {t}"
  "\n".intercalate ((g.case?.map (s!"case {·}")).toList ++ hyps ++ [s!"⊢ {g.target}"])

/--
The name and type of {lit}`name : type`, as in a binder or in a {lit}`have`, or {name}`none` for
text of another form.
-/
def nameAndType? (text : String) : Option (String × String) :=
  match text.splitOn " : " with
  | [name, type] => some (name, type)
  | _ => none

/--
The hypotheses and the statement of the first line of a generated theorem,
{lit}`theorem name binders : statement := by`, or {name}`none` for a line of another form. Each
binder is a hypothesis.
-/
def theoremHeader? (line : String) : Option (Array (String × String) × String) := do
  let rest ← (line.dropPrefix? "theorem ").map (·.copy)
  let rest ← (rest.dropSuffix? " := by").map (·.copy)
  match rest.splitOn " " with
  | _ :: ":" :: statement => return (#[], " ".intercalate statement)
  | _ :: binders =>
    let [binders, statement] := (" ".intercalate binders).splitOn ") : " | none
    let binders ← (binders.dropPrefix? "(").map (·.copy)
    return ((← (binders.splitOn ") (").toArray.mapM nameAndType?), statement)
  | [] => none

/--
The closing tactics that fail on every goal that the generator makes about the variable {lit}`x`,
which Lean's {lit}`omega` proves.
-/
def failingClosingTactics : List String := ["decide", "rfl"]

/-- What a generated tactic does when it runs. -/
inductive TacticOutcome where
  /-- The tactic succeeds and leaves the goals {name}`goals`. -/
  | goals (goals : List ProofGoal)
  /-- The tactic fails with an error. -/
  | fails

/--
The outcome of the generated tactic {name}`tactic` on {name}`goals`, or {name}`none` for a tactic
that the generator doesn't make or that doesn't apply to the first goal. A closing tactic of
{name}`failingClosingTactics` fails on a goal with the hypothesis {lit}`x`. The tactic
{lit}`exact h` closes the goal when {lit}`h` is a hypothesis of it, and it fails when the goal has
no hypothesis named {lit}`h`.
-/
def afterTactic (tactic : String) (goals : List ProofGoal) : Option TacticOutcome := do
  let g :: rest := goals | none
  if tactic.startsWith "sleep " then return .goals goals
  if closingTactics.contains tactic then
    if tactic == "omega" || !g.hyps.any (·.1 == "x") then return .goals rest
    if failingClosingTactics.contains tactic then return .fails
    none
  if let some name := (tactic.dropPrefix? "exact ").map (·.copy) then
    if g.hyps.contains (name, g.target) then return .goals rest
    if !g.hyps.any (·.1 == name) then return .fails
    none
  if tactic == "intro x" then
    let target ← (g.target.dropPrefix? "∀ (x : Nat), ").map (·.copy)
    return .goals ({ g with hyps := g.hyps.push ("x", "Nat"), target } :: rest)
  if tactic == "constructor" then
    let [left, right] := g.target.splitOn " ∧ " | none
    return .goals ({ g with case? := some "left", target := left } ::
      { g with case? := some "right", target := right } :: rest)
  let [have_, proof] := tactic.splitOn " := " | none
  unless trueProofs.contains proof do none
  let hyp ← nameAndType? (← (have_.dropPrefix? "have ").map (·.copy))
  return .goals ({ g with hyps := g.hyps.push hyp } :: rest)

/-- What Lean does with a block of generated tactic lines. -/
structure TacticRun where
  /-- The proof state sites of the block's tactics. -/
  sites : Array ProofStateSite := #[]
  /-- The lines of the errors in the block, counted from 0 in the code, in order. -/
  errors : Array Nat := #[]
  /-- The goals after the block, which are empty after a tactic of the block failed. -/
  goals : List ProofGoal := []
  /-- The index of the line after the block. -/
  next : Nat

/-- The index of the first line from index {name}`i` on that is indented less than {name}`indent`. -/
def blockEnd (lines : Array String) (i indent : Nat) : Nat :=
  ((lines.extract i).findIdx? (indentation · < indent)).map (i + ·) |>.getD lines.size

/--
What Lean does with the block of generated tactic lines that starts at index {name}`i` of
{name}`lines`. The block's lines are indented by {name}`indent`, and its tactics run on
{name}`goals`. Each index of {name}`lines` is a line of the code counted from {name}`start`. The
result is {name}`none` at a line that the generator doesn't make.

Each tactic has a site at its start, with the goals before it, and at the end of its line, with the
goals after it. A bullet has a site after {lit}`· ` with the goal that it focuses on, and no goals
at the end of its line. At the end of a line that ends with {lit}`:= by`, a {lit}`have`'s proof
has its one goal.

A failing tactic has an error on its line, and the block's tactics after it don't run. A bullet
whose tactic fails gives up its goal, and so does the proof of a {lit}`have`. A {lit}`have` whose
proof leaves goals has an error on its line. In both cases, the tactics after them run.
-/
partial def tacticBlock (lines : Array String) (start i indent : Nat) (goals : List ProofGoal) :
    Option TacticRun := do
  let some line := lines[i]? | return { goals, next := i }
  if indentation line < indent then return { goals, next := i }
  unless indentation line == indent do none
  let tactic := (line.drop indent).copy
  let site (pos : Nat) (gs : List ProofGoal) : ProofStateSite :=
    { line := start + i, pos := ⟨pos⟩, goals := gs.toArray.map (·.show) }
  let atStart := site indent goals
  let g :: rest := goals | none
  if let some focused := (tactic.dropPrefix? "· ").map (·.copy) then
    let errors ← match ← afterTactic focused [g] with
      | .goals [] => pure #[]
      | .goals _ => none
      | .fails => pure #[start + i]
    let r ← tacticBlock lines start (i + 1) indent rest
    -- At the end of the line, the proof state is the bullet's, which its tactic leaves empty.
    return { r with
      sites := #[atStart, site (indent + "· ".utf8ByteSize) [g], site line.utf8ByteSize []] ++
        r.sites
      errors := errors ++ r.errors }
  if let some have_ := (tactic.dropSuffix? " := by").map (·.copy) then
    let (name, type) ← nameAndType? (← (have_.dropPrefix? "have ").map (·.copy))
    let goal : ProofGoal := { hyps := g.hyps, target := type }
    let proof ← tacticBlock lines start (i + 1) (indent + 2) [goal]
    let unsolved := if proof.goals.isEmpty then #[] else #[start + i]
    let r ← tacticBlock lines start proof.next indent
      ({ g with hyps := g.hyps.push (name, type) } :: rest)
    return { r with
      sites := #[atStart, site line.utf8ByteSize [goal]] ++ proof.sites ++ r.sites
      errors := unsolved ++ proof.errors ++ r.errors }
  match ← afterTactic tactic goals with
  | .goals next =>
    let r ← tacticBlock lines start (i + 1) indent next
    return { r with sites := #[atStart, site line.utf8ByteSize next] ++ r.sites }
  | .fails =>
    return { sites := #[atStart], errors := #[start + i], next := blockEnd lines (i + 1) indent }

/--
The proof state sites and the errors of a generated theorem or example whose lines are
{name}`cmdLines`, starting at line {name}`start` of the code, with the lines counted from 0 in the
code.

A theorem has a site at the end of its first line, with the statement as its goal and the binders
as its hypotheses, and the sites of {name}`tacticBlock` for its tactics. An example has a site after
{lit}`by` and at the start and end of its tactic. Before the closing tactic, the proof state has
one goal, the statement, and after it the proof state has no goals.

A theorem whose tactics leave goals has an error on its first line. The sites from the first line
with an error of {name}`tacticBlock` on aren't given. Other commands have neither sites nor errors,
and neither do theorems without a tactic and theorems and examples whose lines differ from those
made by the generator.
-/
def commandRun (start : Nat) (cmdLines : Array String) :
    Array ProofStateSite × Array Nat := Id.run do
  let some first := cmdLines[0]? | return (#[], #[])
  if let some (hyps, statement) := theoremHeader? first then
    let goal : ProofGoal := { hyps, target := statement }
    let some r := tacticBlock cmdLines start 1 2 [goal] | return (#[], #[])
    unless 1 < r.next && r.next == cmdLines.size do return (#[], #[])
    let unsolved := if r.goals.isEmpty then #[] else #[start]
    let sites := #[{ line := start, pos := first.rawEndPos, goals := #[goal.show] }] ++ r.sites
    let sites := match r.errors[0]? with
      | some broken => sites.filter (·.line < broken)
      | none => sites
    return (sites, unsolved ++ r.errors)
  let some (decl, statement, afterBy) := proofHeader? first | return (#[], #[])
  let goal := #["⊢ " ++ statement]
  let closes (tactic : String) := closingTactics.contains tactic
  if decl == "example" && cmdLines.size == 1 && afterBy.startsWith " " &&
      closes (afterBy.drop 1).copy then
    let byEnd : String.Pos.Raw := ⟨first.utf8ByteSize - afterBy.utf8ByteSize⟩
    return (#[{ line := start, pos := byEnd, goals := goal },
      { line := start, pos := byEnd.increaseBy 1, goals := goal },
      { line := start, pos := first.rawEndPos, goals := #[] }], #[])
  else return (#[], #[])

/-- The proof state sites and the errors of the commands of the code {name}`lines`. -/
def codeRun (lines : Array String) : Array ProofStateSite × Array Nat :=
  (leanCommands lines).foldl (init := (#[], #[])) fun (sites, errors) cmd =>
    let (s, e) := commandRun cmd.start (lines.extract cmd.start (cmd.start + cmd.lineCount))
    (sites ++ s, errors ++ e)

/--
The line that a generated tactic line {name}`line` becomes when its tactic, after the indentation
and a bullet, is replaced by {name}`tactic`.
-/
def withTactic (line tactic : String) : String :=
  let indent := indentation line
  let rest := (line.drop indent).copy
  let bullet := if rest.startsWith "· " then "· " else ""
  "".pushn ' ' indent ++ bullet ++ tactic

/-- The tactic of a generated tactic line, after the indentation and a bullet. -/
def tacticOf (line : String) : String :=
  let rest := (line.drop (indentation line)).copy
  ((rest.dropPrefix? "· ").map (·.copy)).getD rest

/-- A misspelling of the hypothesis name {name}`name`, with its first character doubled. -/
def misspelled (name : String) : String :=
  (name.take 1).copy ++ name

/-- Applies the line edit {name}`e` to the lines {name}`lines`. -/
def applyLineEdit (lines : Array String) (e : LineEdit Unit) : Array String :=
  lines.extract 0 e.start ++ e.lines.map (·.text) ++ lines.extract (e.start + e.count)

/--
Breaks the generated tactic line {name}`line`: {lit}`exact h` gets a misspelled hypothesis name, and
another tactic becomes {name}`failing`, a closing tactic of {name}`failingClosingTactics`.
-/
def breakLine (failing line : String) : String :=
  match ((tacticOf line).dropPrefix? "exact ").map (·.copy) with
  | some name => withTactic line s!"exact {misspelled name}"
  | none => withTactic line failing

/-- Whether the first line of a generated command is that of a theorem about a variable. -/
def aboutVariable (firstLine : String) : Bool :=
  (theoremHeader? firstLine).any fun (hyps, statement) => !hyps.isEmpty || statement.startsWith "∀"

/--
The edit that repairs the first error of the command {name}`cmd` of the code {name}`lines`, if the
command has an error. A failing closing tactic or {lit}`exact` becomes {lit}`omega`. When the
command's tactics leave goals, lines that close them with {lit}`omega` are added after it.
-/
def repairEdit (lines : Array String) (cmd : LeanCommand) : Option (LineEdit Unit) := do
  let (hyps, statement) ← theoremHeader? cmd.firstLine
  let cmdLines := lines.extract cmd.start (cmd.start + cmd.lineCount)
  let r ← tacticBlock cmdLines cmd.start 1 2 [{ hyps, target := statement }]
  guard (r.next == cmdLines.size)
  match r.errors[0]? with
  | some l =>
    let line ← lines[l]?
    let tactic := tacticOf line
    guard (closingTactics.contains tactic || tactic.startsWith "exact ")
    return { label := "repair proof step", start := l, count := 1,
             lines := #[Unidentified.Line.mk (withTactic line "omega")] }
  | none =>
    guard (!r.goals.isEmpty)
    let closing := match r.goals with
      | [_] => #["  omega"]
      | goals => goals.toArray.map fun _ => "  · omega"
    return { label := "close proof", start := cmd.start + cmd.lineCount, count := 0,
             lines := closing.map Unidentified.Line.mk }

/-- Generates a theorem about a variable whose last line {name}`breakLine` breaks. -/
private def brokenCommand (params : Params) : LoremGen (Array String) := do
  let cmd ← leanCommandOf params (← Gen.choose Nat 3 5 (by decide)).val
  let failing ← Gen.elements failingClosingTactics (by decide)
  return cmd.modify (cmd.size - 1) (breakLine failing)

/--
Generates a Lean command: one of the six kinds of {name}`leanCommandOf` or a theorem of
{name}`brokenCommand`, each with the same chance.
-/
private def leanCommand (params : Params) : LoremGen (Array String) := do
  let kind := (← Gen.choose Nat 0 6 (by decide)).val
  if kind < 6 then leanCommandOf params kind else brokenCommand params

/--
Chooses a number from {name}`lo` to below {name}`hi`, the later of two chosen uniformly. Edits of
Lean code choose their places with it, so that they tend to have more commands before them.
-/
def chooseLater (lo hi : Nat) (h : lo < hi) : Gen {a // lo ≤ a ∧ a < hi} := do
  let ⟨a, ha⟩ ← Gen.chooseNatLt lo hi h
  let ⟨b, hb⟩ ← Gen.chooseNatLt lo hi h
  return ⟨max a b, by omega⟩

/--
Contents that are Lean commands separated by blank lines: definitions, examples and theorems, as
{name}`leanCommand` makes them, so that some proofs are broken from the start. Each edit keeps the
code valid as Lean syntax. A command may be added
before another or at the end, removed, or changed. A tactic may be added before a tactic of a
theorem, and a {lit}`have` of {lit}`True` may be removed or proved otherwise. A theorem about a sum
of numerals may get another closing tactic.

Some edits break a proof, and others repair it: {name}`breakLine` breaks a tactic line of a theorem
about a variable, a theorem may lose its last tactic, and {name}`repairEdit` repairs a broken
theorem. The errors and the proof state sites are those of {name}`codeRun`. Each edit chooses its
place with {name}`chooseLater`.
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
          let ⟨i, _, hi⟩ ← chooseLater 0 cmds.size h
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
          let ⟨i, _, hi⟩ ← chooseLater 0 cmds.size (by grind)
          let { start := s, lineCount := n, .. } := cmds[i]
          -- The command goes with the blank line that follows it, or else the one before it.
          if s + n < lines.size then
            return some { label := "remove command", start := s, count := n + 1, lines := #[] }
          else
            return some { label := "remove command", start := s - 1, count := n + 1, lines := #[] }
        else return none,
      do
        let blank := if lines.isEmpty then #[] else #[""]
        return some {
          label := "add command at end", start := lines.size, count := 0,
          lines := (blank ++ (← leanCommand params)).map Unidentified.Line.mk
        },
      do
        let defs := cmds.extract 1 |>.filter (·.firstLine.startsWith "def ")
        if h : 0 < defs.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 defs.size h
          let [decl, _] := defs[i].firstLine.splitOn " := " | return none
          let value := (← Gen.choose Nat 0 50 (by decide)).val
          return some {
            label := "change command", start := defs[i].start, count := 1,
            lines := #[Unidentified.Line.mk s!"{decl} := {value}"]
          }
        else return none,
      do
        -- The lines of theorems' tactics, before each of which a tactic may be added.
        let tacticLines := cmds.filter (·.firstLine.startsWith "theorem ") |>.flatMap fun cmd =>
          (lines.zipIdx.extract (cmd.start + 1) (cmd.start + cmd.lineCount))
        if h : 0 < tacticLines.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 tacticLines.size h
          let (line, l) := tacticLines[i]
          return some {
            label := "add tactic", start := l, count := 0,
            lines := #[Unidentified.Line.mk (trueHave (indentation line) (← leanName) "trivial")]
          }
        else return none,
      do
        let haves := lines.zipIdx.filterMap fun (line, l) =>
          (trueHaveProof? line).map fun proof => (line, l, proof)
        if h : 0 < haves.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 haves.size h
          let (line, l, proof) := haves[i]
          if (← Gen.choose Nat 0 1 (by decide)).val == 0 then
            return some { label := "remove tactic", start := l, count := 1, lines := #[] }
          else
            let others := trueProofs.filter (· != proof)
            if h : 0 < others.length then
              let changed := line.replace s!":= {proof}" s!":= {← Gen.elements others h}"
              return some {
                label := "change tactic", start := l, count := 1,
                lines := #[Unidentified.Line.mk changed]
              }
            else return none
        else return none,
      do
        -- Theorems about sums of numerals, which every closing tactic proves.
        let proofs := cmds.filter fun cmd =>
          cmd.lineCount ≥ 2 && (theoremHeader? cmd.firstLine).any fun (hyps, statement) =>
            hyps.isEmpty && !statement.startsWith "∀"
        if h : 0 < proofs.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 proofs.size h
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
        else return none,
      do
        -- The lines of theorems about a variable that `breakLine` breaks.
        let breakable := cmds.filter (aboutVariable ·.firstLine) |>.flatMap fun cmd =>
          (lines.zipIdx.extract (cmd.start + 1) (cmd.start + cmd.lineCount)).filter fun (line, _) =>
            tacticOf line == "omega" || (tacticOf line).startsWith "exact "
        if h : 0 < breakable.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 breakable.size h
          let (line, l) := breakable[i]
          return some {
            label := "break proof step", start := l, count := 1,
            lines := #[Unidentified.Line.mk
              (breakLine (← Gen.elements failingClosingTactics (by decide)) line)]
          }
        else return none,
      do
        -- Theorems with two tactic lines or more whose last line is at the top level of the proof
        let proofs := cmds.filter fun cmd =>
          cmd.firstLine.startsWith "theorem " && cmd.lineCount ≥ 3 && indentation cmd.lastLine == 2
        if h : 0 < proofs.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 proofs.size h
          let proof := proofs[i]
          return some {
            label := "remove proof step", start := proof.start + proof.lineCount - 1, count := 1,
            lines := #[]
          }
        else return none,
      do
        let repairs := cmds.filterMap (repairEdit lines)
        if h : 0 < repairs.size then
          let ⟨i, _, hi⟩ ← chooseLater 0 repairs.size h
          return some repairs[i]
        else return none
    ]
  -- Theorems and examples are proofs, and their headers end on their first lines.
  proofs lines :=
    (leanCommands lines).filterMap fun cmd =>
      if cmd.firstLine.startsWith "theorem" || cmd.firstLine.startsWith "example" then
        some (cmd.start, cmd.start + cmd.lineCount - 1)
      else none
  proofStates lines := (codeRun lines).1
  errors lines := (codeRun lines).2

/--
Contents of a {lit}`lean` code block that expects an error with {lit}`+error`: those of
{name}`leanContent` followed by a theorem of {name}`brokenCommand`. Each edit of
{name}`leanContent` that leaves an error is an edit of these contents. The block reports the errors
as warnings, so the document has no errors.
-/
def errorLeanContent : CodeBlockContent where
  generate params := do
    let lines ← leanContent.generate params
    return lines ++ #[""] ++ (← brokenCommand params)
  edits params lines := (leanContent.edits params lines).map fun g => do
    let some e ← g | return none
    if (codeRun (applyLineEdit lines e)).2.isEmpty then return none else return some e
  proofs := leanContent.proofs
  proofStates lines := (codeRun lines).1

/-- The arguments of the generated {lit}`lean` code blocks that don't expect an error. -/
def leanArgs : List String := ["", "-show"]

/-- The arguments of the generated {lit}`lean` code blocks that expect an error. -/
def errorLeanArgs : List String := ["+error", "-show +error"]

/--
The manual genre profile: the {lit}`Manual` genre with {lit}`verso-manual`'s directives, roles and
metadata.
-/
public def manualProfile : GenreProfile where
  name := "manual"
  imports := ["VersoManual", "VersoGen.Genre.Test"]
  opens := ["Verso.Genre", "Manual", "Verso.Stem", "Verso.Stem.InlineLean", "VersoGen.Genre.Harvest"]
  genre := "Manual"
  directives := [
    { name := "paragraph", contains := [.para, .ul, .ol, .code] },
    { name := "draft",
      contains := BlockKind.exceptDefinitions },
    harvestDirective (weight := 2)
  ]
  codeBlocks := [
    { name := "lean", args := Gen.elements leanArgs (by decide), accepts := (leanArgs.contains ·),
      content := leanContent, weight := 9, editWeight := 6 },
    { name := "lean", args := Gen.elements errorLeanArgs (by decide),
      accepts := (errorLeanArgs.contains ·), content := errorLeanContent, editWeight := 6 },
    sowingCodeBlock
  ]
  commands :=
    [{ name := "docstring",
       args := Gen.elements ["Nat.add", "List.map", "Array.push", "Option.map"] (by decide) }]
  roles := [
    { name := "draft" },
    { name := "margin" },
    { name := "lean", inlineContent := false,
      code := Gen.elements ["1 + 1", "Nat.succ 2", "[1, 2, 3]", "(3 : Nat)"] (by decide) },
    { name := "name", inlineContent := false,
      code := Gen.elements ["Nat", "List.map", "Nat.add", "Array"] (by decide) },
    cropRole
  ]
  metadata := [
    { name := "tag", value := quoted Lorem.label },
    { name := "shortTitle", value := quoted Lorem.title },
    { name := "number", value := Gen.elements ["true", "false"] (by decide) },
    { name := "draft", value := Gen.elements ["true", "false"] (by decide) }
  ]
