/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoStem.BibTeX

set_option doc.verso true

/-!
Compares {lit}`VersoStem.BibTeX` with BibTeX itself.

Run with {lit}`lake run versoMain scripts/bibtex-oracle/Oracle.lean` from the root of the
repository. The driver needs {lit}`bibtex`, {lit}`kpsewhich` and {lit}`curl`. See
{lit}`README.md` in this directory.
-/

open Lean (Json ToJson toJson)
open Verso.Stem.BibTeX

/-- The directory of the oracle. -/
def oracleDir : System.FilePath := "scripts" / "bibtex-oracle"

/-- The directory for downloads and BibTeX's output. Git ignores it. -/
def workDir : System.FilePath := oracleDir / "work"

/-- The prefix of the names that the generated style defines. -/
def internal : String := "zz.oracle."

/-- The fields of names that the oracle splits. -/
def nameFields : List String := ["author", "editor"]

/-! # Finding the files of a corpus set -/

/-- Runs a command and returns its output. -/
def run (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd, env }

/-- A file name for a downloaded URL. -/
def downloadName (url : String) : String :=
  let name := url.map fun c => if c.isAlphanum || c == '.' || c == '-' then c else '_'
  name.replace "https___" ""

/--
Finds one file of a corpus set.

A file is an {lit}`https` URL, a path in the repository, or the name of a file that
{lit}`kpsewhich` finds.
-/
def resolve (file : String) : IO System.FilePath := do
  if file.startsWith "https://" then
    let target := workDir / "downloads" / downloadName file
    unless ← target.pathExists do
      IO.FS.createDirAll (workDir / "downloads")
      let out ← run "curl" #["-sSfL", "-o", target.toString, file]
      unless out.exitCode == 0 do
        throw <| .userError s!"can't download {file}: {out.stderr}"
    return target
  else if ← System.FilePath.pathExists file then
    return file
  else
    let out ← run "kpsewhich" #[file]
    unless out.exitCode == 0 do
      throw <| .userError s!"can't find {file} in the repository or with kpsewhich"
    return out.stdout.trimAscii.toString

/-- Reads the corpus sets. Each line of the file is one set. -/
def readCorpus : IO (Array (Array String)) := do
  let lines := (← IO.FS.readFile (oracleDir / "corpus.txt")).splitOn "\n"
  return lines.toArray.filterMap fun line =>
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then none
    else some (line.splitOn "," |>.map (·.trimAscii.toString) |>.toArray)

/-- Decodes bytes as UTF-8, or as Latin-1 when {name}`latin1` is set. -/
def decode (latin1 : Bool) (bytes : ByteArray) : String :=
  if latin1 then String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  else (String.fromUTF8? bytes).getD ""

/-! # Generating the style -/

/-- Collects each maximal run of identifier characters that satisfies {name}`keep`. -/
def identifiersWhere (chars : Array Char) (keep : (start stop : Nat) → Bool) : Array String :=
  Id.run do
    let mut out := #[]
    let mut i := 0
    while i < chars.size do
      if isIdChar chars[i]! then
        let start := i
        while i < chars.size && isIdChar chars[i]! do i := i + 1
        if keep start i then
          out := out.push (String.ofList (chars.extract start i).toList).toLower
      else
        i := i + 1
    return out

/-- Skips whitespace forwards from {name}`i` and returns the character after it. -/
def charAfter (chars : Array Char) (i : Nat) : Option Char := Id.run do
  let mut i := i
  while i < chars.size && isWhitespace chars[i]! do i := i + 1
  chars[i]?

/--
Every identifier that follows an {lit}`@`.

This is a superset of the entry types.
-/
def scanTypes (contents : String) : Array String := Id.run do
  let chars := contents.toList.toArray
  let mut out := #[]
  for h : i in [0:chars.size] do
    if chars[i] == '@' then
      let mut start := i + 1
      while start < chars.size && isWhitespace chars[start]! do start := start + 1
      let mut stop := start
      while stop < chars.size && isIdChar chars[stop]! do stop := stop + 1
      out := out.push (String.ofList (chars.extract start stop).toList).toLower
  return out

/--
Every identifier that precedes an {lit}`=`.

This is a superset of the field names.
-/
def scanFields (contents : String) : Array String :=
  let chars := contents.toList.toArray
  identifiersWhere chars fun _ stop => charAfter chars stop == some '='

/-- Removes duplicates and sorts. -/
def dedup (names : Array String) : Array String :=
  let sorted := names.qsort (· < ·)
  sorted.foldl (init := #[]) fun out name => if out.back? == some name then out else out.push name

/-- Checks whether a style can declare a name. -/
def declarable (name : String) : Bool :=
  !name.isEmpty && !(name.front?.any Char.isDigit) && !name.endsWith "$" &&
    !name.startsWith internal && !name.contains '\\' && name.toList.all (·.val < 128)

/-- The names that a generated style declares. -/
structure Style where
  types : Array String
  fields : Array String

/-- Chooses the entry types and fields for a corpus set. -/
def Style.ofContents (contents : Array String) : Style :=
  let reserved := ["comment", "preamble", "string", "crossref", "default.type"] ++
    defaultMacros.toList.map (·.1)
  let types := dedup (contents.flatMap scanTypes) |>.filter fun t =>
    declarable t && !reserved.contains t
  let fields := dedup (contents.flatMap scanFields) |>.filter fun f =>
    declarable f && !reserved.contains f && !types.contains f
  { types, fields }

/-- The text of the style that dumps a database. -/
def Style.bst (style : Style) : String := Id.run do
  -- BibTeX warns about a style that declares no fields, so the style always declares one.
  let mut out := s!"ENTRY\n  \{\n    {internal}unused\n"
  for f in style.fields do
    out := out ++ s!"    {f}\n"
  out := out ++ "  }\n  {}\n  {}\n\n"
  out := out ++ s!"INTEGERS \{ {internal}i {internal}n }\n\n"
  for (name, value) in defaultMacros do
    out := out ++ s!"MACRO \{{name}} \{\"{value}\"}\n"
  out := out ++ s!"
FUNCTION \{{internal}field}
\{ duplicate$ missing$
    \{ pop$ pop$ }
    \{ swap$ \"F \" write$ write$ newline$
      \"<\" write$ write$ \">\" write$ newline$
    }
  if$
}

FUNCTION \{{internal}part}
\{ format.name$ write$ \">\" write$ newline$ }

FUNCTION \{{internal}names}
\{ duplicate$ missing$
    \{ pop$ pop$ }
    \{ swap$ \"N \" write$ write$ newline$
      duplicate$ num.names$ '{internal}n :=
      #1 '{internal}i :=
      \{ {internal}i {internal}n #1 + < }
        \{ \"f<\" write$ duplicate$ {internal}i \"\{ff\{|}}\" {internal}part
          \"v<\" write$ duplicate$ {internal}i \"\{vv\{|}}\" {internal}part
          \"l<\" write$ duplicate$ {internal}i \"\{ll\{|}}\" {internal}part
          \"j<\" write$ duplicate$ {internal}i \"\{jj\{|}}\" {internal}part
          {internal}i #1 + '{internal}i :=
        }
      while$
      pop$
    }
  if$
}
"
  -- Functions have a limited size, so the fields are dumped in chunks.
  let allFields := #["crossref"] ++ style.fields
  let chunkSize := 10
  let chunks := (allFields.size + chunkSize - 1) / chunkSize
  for c in [0:chunks] do
    out := out ++ s!"\nFUNCTION \{{internal}fields.{c}}\n\{\n"
    for f in allFields.extract (c * chunkSize) ((c + 1) * chunkSize) do
      out := out ++ s!"  \"{f}\" {f} {internal}field\n"
    out := out ++ "}\n"
  out := out ++ s!"\nFUNCTION \{{internal}entry}\n\{ \"E<\" write$ cite$ write$ \">\" write$ newline$\n"
  out := out ++ "  \"T<\" write$ type$ write$ \">\" write$ newline$\n"
  for c in [0:chunks] do
    out := out ++ s!"  {internal}fields.{c}\n"
  for f in nameFields do
    if style.fields.contains f then
      out := out ++ s!"  \"{f}\" {f} {internal}names\n"
  out := out ++ "  \"X\" write$ newline$\n}\n\n"
  for t in style.types.push "default.type" do
    out := out ++ s!"FUNCTION \{{t}} \{ {internal}entry }\n"
  out := out ++ s!"\nFUNCTION \{{internal}begin}\n\{ \"P<\" write$ preamble$ write$ \">\" write$ newline$ }\n\n"
  out := out ++ s!"READ\nEXECUTE \{{internal}begin}\nITERATE \{call.type$}\n"
  return out

/-! # Reading BibTeX's output -/

/-- A name as BibTeX splits it. Each part is a list of tokens. -/
structure OracleName where
  first : Array String := #[]
  von : Array String := #[]
  last : Array String := #[]
  jr : Array String := #[]
deriving BEq, Repr, ToJson

/-- An entry as BibTeX reads it. -/
structure OracleEntry where
  key : String := ""
  type : String := ""
  fields : Array (String × String) := #[]
  names : Array (String × Array OracleName) := #[]
deriving ToJson

/-- A database as BibTeX reads it. -/
structure OracleDatabase where
  preamble : String := ""
  entries : Array OracleEntry := #[]
  errors : Nat := 0
  warnings : Nat := 0
deriving ToJson

/-- The text between the frame characters of a dumped line. -/
def unframe (line : String) (skip : Nat) : String :=
  (line.drop skip).dropEnd 1 |>.toString

/-- The tokens of a dumped name part. -/
def partTokens (line : String) : Array String :=
  let text := unframe line 2
  if text.isEmpty then #[] else (text.splitOn "|").toArray

/-- Reads the records that the generated style writes. -/
def readDump (bbl : String) : Except String OracleDatabase := do
  -- BibTeX breaks a line that is longer than `max_print_line` at a space and indents the rest.
  let lines := (bbl.splitOn "\n").foldl (init := #[]) fun (lines : Array String) line =>
    if line.startsWith "  " && !lines.isEmpty then
      lines.modify (lines.size - 1) (· ++ " " ++ (line.drop 2).toString)
    else lines.push line
  let mut db : OracleDatabase := {}
  let mut entry : OracleEntry := {}
  let mut i := 0
  while i < lines.size do
    let line := lines[i]!
    if line.startsWith "P<" then
      db := { db with preamble := unframe line 2 }
    else if line.startsWith "E<" then
      entry := { key := unframe line 2 }
    else if line.startsWith "T<" then
      entry := { entry with type := unframe line 2 }
    else if line.startsWith "F " then
      let value := unframe lines[i + 1]! 1
      entry := { entry with fields := entry.fields.push ((line.drop 2).toString, value) }
      i := i + 1
    else if line.startsWith "N " then
      let mut names := #[]
      while (lines[i + 1]?.getD "").startsWith "f<" do
        names := names.push {
          first := partTokens lines[i + 1]!, von := partTokens lines[i + 2]!
          last := partTokens lines[i + 3]!, jr := partTokens lines[i + 4]! }
        i := i + 4
      entry := { entry with names := entry.names.push ((line.drop 2).toString, names) }
    else if line == "X" then
      db := { db with entries := db.entries.push entry }
    else if !line.isEmpty then
      throw s!"unexpected line {i + 1} in BibTeX's output: {line}"
    i := i + 1
  return db

/-- Counts the lines that contain {name}`needle`. -/
def countLines (text : String) (needle : String) : Nat :=
  (text.splitOn "\n").filter (fun line => (line.splitOn needle).length > 1) |>.length

/-! # Comparing -/

/-- The parts of a name as lists of tokens. -/
def tokensOf (name : Name) : OracleName where
  first := Name.tokens name.first
  von := Name.tokens name.von
  last := Name.tokens name.last
  jr := Name.tokens name.jr

/-- The names of a field as BibTeX counts them, with {lit}`others` as a name. -/
def allNames (list : NameList) : Array Name :=
  if list.others then list.names.push { last := "others" } else list.names

/-- Compares a database with BibTeX's and returns the differences. -/
def compare (style : Style) (oracle : OracleDatabase) (db : Database)
    (messages : Array Message) : Array String := Id.run do
  let mut diffs := #[]
  if oracle.preamble != db.preamble then
    diffs := diffs.push s!"preamble: BibTeX has {repr oracle.preamble}, Verso has {repr db.preamble}"
  let errors := messages.filter (·.severity == .error) |>.size
  let warnings := messages.filter (·.severity == .warning) |>.size
  if oracle.errors != errors then
    diffs := diffs.push s!"errors: BibTeX reports {oracle.errors}, Verso reports {errors}"
  if oracle.warnings != warnings then
    diffs := diffs.push s!"warnings: BibTeX reports {oracle.warnings}, Verso reports {warnings}"
  if oracle.entries.size != db.entries.size then
    diffs := diffs.push
      s!"entries: BibTeX has {oracle.entries.size}, Verso has {db.entries.size}"
  for expected in oracle.entries, actual in db.entries do
    if expected.key != actual.key then
      diffs := diffs.push s!"key: BibTeX has {repr expected.key}, Verso has {repr actual.key}"
      continue
    let key := expected.key
    if expected.type != actual.type then
      diffs := diffs.push s!"{key}: type: BibTeX has {expected.type}, Verso has {actual.type}"
    for (name, value) in actual.fields do
      unless name == "crossref" || style.fields.contains name do
        -- BibTeX can't show a field that the style doesn't declare.
        continue
      match expected.fields.find? (·.1 == name) with
      | none => diffs := diffs.push s!"{key}: {name}: only Verso has it: {repr value}"
      | some (_, value') =>
        if value != value' then
          diffs := diffs.push s!"{key}: {name}: BibTeX has {repr value'}, Verso has {repr value}"
    for (name, value) in expected.fields do
      if (actual.field? name).isNone then
        diffs := diffs.push s!"{key}: {name}: only BibTeX has it: {repr value}"
    for (field, names) in expected.names do
      let some list := actual.names? field | continue
      let mine := allNames list
      if names.size != mine.size then
        diffs := diffs.push
          s!"{key}: {field}: BibTeX has {names.size} names, Verso has {mine.size}"
        continue
      for name in names, name' in mine do
        -- The von test covers Unicode letters, so names with such letters can differ.
        let ascii := (name'.first ++ name'.von ++ name'.last ++ name'.jr).toList.all (·.val < 128)
        if ascii && name != tokensOf name' then
          diffs := diffs.push
            s!"{key}: {field}: BibTeX has {repr name}, Verso has {repr (tokensOf name')}"
  return diffs

/-- Runs BibTeX on a corpus set and compares. Returns the number of differences. -/
def checkSet (index : Nat) (files : Array String) : IO Nat := do
  let label := ", ".intercalate files.toList
  let paths ← files.mapM resolve
  let bytes ← paths.mapM IO.FS.readBinFile
  let latin1 := bytes.any fun b => (String.fromUTF8? b).isNone
  let contents := bytes.map (decode latin1)
  let dir := workDir / s!"set-{index}"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  -- BibTeX reads copies with plain names, because it can't read every path.
  let names := (Array.range files.size).map fun i => s!"f{i}"
  for name in names, b in bytes do
    IO.FS.writeBinFile (dir / s!"{name}.bib") b
  let style := Style.ofContents contents
  IO.FS.writeFile (dir / "dump.bst") style.bst
  IO.FS.writeFile (dir / "oracle.aux")
    ("\\relax\n\\citation{*}\n\\bibdata{" ++ ",".intercalate names.toList ++ "}\n\\bibstyle{dump}\n")
  let out ← run "bibtex" #["oracle"] (cwd := dir)
    (env := #[("max_print_line", some "19999"), ("BIBINPUTS", some "."), ("BSTINPUTS", some ".")])
  let blg := decode true (← IO.FS.readBinFile (dir / "oracle.blg"))
  unless ← (dir / "oracle.bbl").pathExists do
    IO.println s!"✗ {label}\n    BibTeX wrote no output:\n{out.stdout}"
    return 1
  if countLines blg "of file dump.bst" > 0 && countLines blg "while executing" == 0 then
    IO.println s!"✗ {label}\n    BibTeX rejects the generated style; see {dir / "oracle.blg"}"
    return 1
  let bbl := decode latin1 (← IO.FS.readBinFile (dir / "oracle.bbl"))
  let oracle ← match readDump bbl with
    | .ok db => pure db
    | .error e =>
      IO.println s!"✗ {label}\n    {e}"
      return 1
  let oracle := { oracle with
    errors := countLines blg "I'm skipping whatever remains of this" +
      countLines blg "A bad cross reference-"
    warnings := (blg.splitOn "\n").filter (·.startsWith "Warning--") |>.length }
  IO.FS.writeFile (dir / "oracle.json") (toJson oracle).pretty
  let (db, messages) := Database.ofFiles (names.zipWith (fun n c => (s!"{n}.bib", c)) contents)
  IO.FS.writeFile (dir / "verso.json") (toJson db).pretty
  IO.FS.writeFile (dir / "verso-messages.txt") ("\n".intercalate (messages.map toString).toList)
  let diffs := compare style oracle db messages
  if diffs.isEmpty then
    IO.println s!"✓ {label}: {db.entries.size} entries, {oracle.errors} errors, {oracle.warnings} warnings"
  else
    IO.println s!"✗ {label}: {diffs.size} differences; see {dir}"
    for d in diffs.extract 0 20 do
      IO.println s!"    {d}"
    if diffs.size > 20 then IO.println s!"    … and {diffs.size - 20} more"
  return diffs.size

def main (args : List String) : IO UInt32 := do
  let corpus ← readCorpus
  let mut failed := 0
  for h : i in [0:corpus.size] do
    -- Arguments select the sets whose files contain one of them.
    unless args.isEmpty || args.any (fun a => corpus[i].any fun f => (f.splitOn a).length > 1) do
      continue
    try
      if (← checkSet i corpus[i]) > 0 then failed := failed + 1
    catch e =>
      IO.println s!"✗ {", ".intercalate corpus[i].toList}\n    {e}"
      failed := failed + 1
  if failed > 0 then
    IO.println s!"{failed} corpus sets differ"
    return 1
  IO.println "No differences"
  return 0
