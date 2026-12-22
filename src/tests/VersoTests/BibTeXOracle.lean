/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.BibTeX
import Errata

open Verso.Stem.BibTeX Errata
open Lean (Json ToJson toJson)

set_option doc.verso true

/-!
Compares the BibTeX parser with BibTeX itself.

Each test loads a set of {lit}`.bib` files with {lit}`bibtex` and with {name}`Database.ofFiles`, and
fails if they read the files differently. The tests run with the test option {lit}`--check-bibtex`,
which needs {lit}`bibtex` and {lit}`kpsewhich` from TeX Live.

{lit}`bibtex` shows a database only through a style. Each test generates a style that declares
every entry type and field in its files, and writes one record per entry: its key, its type, every
field that isn't missing, and the parts of each name in {lit}`author` and {lit}`editor` as
{lit}`format.name$` splits them. The style also writes the preamble. The comparison covers the
preamble, the number and order of entries, their keys and types, the field values after macro
expansion and {lit}`crossref` inheritance, the tokens of each name part, and the numbers of errors
and warnings.

Some of what the parser reads can't be observed through a style:
* the order of an entry's fields, and the value of a duplicate field that BibTeX discards,
* {lit}`@string` definitions, apart from their effect on field values,
* field values before {lit}`crossref` inheritance,
* a field whose name is also an entry type, a built-in function or a month macro in the same set,
* the character that separates two tokens of a name part.

Names with non-ASCII letters aren't compared, because BibTeX tests letter case on bytes and the
parser tests it on Unicode letters, so the von part of such a name can differ. A set with a file
that isn't valid UTF-8 is read as Latin-1 on both sides.
-/

/-- The prefix of the names that the generated style defines. -/
def internal : String := "zz.oracle."

/-- The fields whose names are compared. -/
def nameFields : List String := ["author", "editor"]

/-- The directory of the corpus files that are written for these tests. -/
def oracleCorpus : System.FilePath := "src" / "tests" / "bibtex-oracle"

/-! # Finding the files -/

/-- Finds a file that {lit}`kpsewhich` knows, or fails. -/
def kpsewhich (name : String) : TestM System.FilePath := do
  let out ← IO.Process.output { cmd := "kpsewhich", args := #[name] }
  unless out.exitCode == 0 do
    fail s!"kpsewhich can't find {name}"
  return out.stdout.trimAscii.toString

/-- Decodes bytes as UTF-8, or as Latin-1 when {name}`latin1` is set. -/
def decode (latin1 : Bool) (bytes : ByteArray) : String :=
  if latin1 then
    String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  else
    (String.fromUTF8? bytes).getD ""

/-! # Generating the style -/

/-- Collects each maximal run of identifier characters that satisfies {name}`keep`. -/
def identifiersWhere (chars : Array Char) (keep : (start stop : Nat) → Bool)
    : Array String := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < chars.size do
    if isIdChar chars[i]! then
      let start := i
      while i < chars.size && isIdChar chars[i]! do
        i := i + 1
      if keep start i then
        out := out.push (String.ofList (chars.extract start i).toList).toLower
    else
      i := i + 1
  return out

/-- Skips whitespace forwards from {name}`i` and returns the character after it. -/
def charAfter (chars : Array Char) (i : Nat) : Option Char := Id.run do
  let mut i := i
  while i < chars.size && isWhitespace chars[i]! do
    i := i + 1
  chars[i]?

/-- Every identifier that follows an {lit}`@`, which includes every entry type. -/
def scanTypes (contents : String) : Array String := Id.run do
  let chars := contents.toList.toArray
  let mut out := #[]
  for h : i in 0...chars.size do
    if chars[i] == '@' then
      let mut start := i + 1
      while start < chars.size && isWhitespace chars[start]! do
        start := start + 1
      let mut stop := start
      while stop < chars.size && isIdChar chars[stop]! do
        stop := stop + 1
      out := out.push (String.ofList (chars.extract start stop).toList).toLower
  return out

/-- Every identifier that precedes an {lit}`=`, which includes every field name. -/
def scanFields (contents : String) : Array String :=
  let chars := contents.toList.toArray
  identifiersWhere chars fun _ stop => charAfter chars stop == some '='

/-- Removes duplicates and sorts. -/
def dedup (names : Array String) : Array String :=
  let sorted := names.qsort (· < ·)
  sorted.foldl (init := #[]) fun out name => if out.back? == some name then out else out.push name

/-- Checks whether a style can declare a name. -/
def declarable (name : String) : Bool :=
  !name.isEmpty && !(name.front?.any Char.isDigit) && ! name.endsWith "$"
    && ! name.startsWith internal && ! name.contains '\\' && name.toList.all (·.val < 128)

/-- The names that a generated style declares. -/
structure Style where
  types : Array String
  fields : Array String

/-- Chooses the entry types and fields for a set of files. -/
def Style.ofContents (contents : Array String) : Style :=
  let reserved :=
    ["comment", "preamble", "string", "crossref", "default.type"] ++ defaultMacros.toList.map (·.1)
  let types :=
    dedup (contents.flatMap scanTypes) |>.filter fun t => declarable t && ! reserved.contains t
  let fields :=
    dedup (contents.flatMap scanFields)
      |>.filter fun f => declarable f && ! reserved.contains f && ! types.contains f
  { types, fields }

/-- The text of the style that dumps a database. -/
def Style.bst (style : Style) : String := Id.run do
  -- BibTeX warns about a style that declares no fields, so the style always declares one.
  let mut out :=
    s!"ENTRY\
      \n  \{\
      \n    {internal}unused\n"
  for f in style.fields do
    out := out ++ s!"    {f}\n"
  out :=
    out ++ "  }\
      \n  {}\
      \n  {}\n\n"
  out := out ++ s!"INTEGERS \{ {internal}i {internal}n }\n\n"
  for (name, value) in defaultMacros do
    out := out ++ s!"MACRO \{{name}} \{\"{value}\"}\n"
  out :=
    out ++ s!"\nFUNCTION \{{internal}field}\
      \n\{ duplicate$ missing$\
      \n    \{ pop$ pop$ }\
      \n    \{ swap$ \"F \" write$ write$ newline$\
      \n      \"<\" write$ write$ \">\" write$ newline$\
      \n    }\
      \n  if$\
      \n}\
      \n\
      \nFUNCTION \{{internal}part}\
      \n\{ format.name$ write$ \">\" write$ newline$ }\
      \n\
      \nFUNCTION \{{internal}names}\
      \n\{ duplicate$ missing$\
      \n    \{ pop$ pop$ }\
      \n    \{ swap$ \"N \" write$ write$ newline$\
      \n      duplicate$ num.names$ '{internal}n :=\
      \n      #1 '{internal}i :=\
      \n      \{ {internal}i {internal}n #1 + < }\
      \n        \{ \"f<\" write$ duplicate$ {internal}i \"\{ff\{|}}\" {internal}part\
      \n          \"v<\" write$ duplicate$ {internal}i \"\{vv\{|}}\" {internal}part\
      \n          \"l<\" write$ duplicate$ {internal}i \"\{ll\{|}}\" {internal}part\
      \n          \"j<\" write$ duplicate$ {internal}i \"\{jj\{|}}\" {internal}part\
      \n          {internal}i #1 + '{internal}i :=\
      \n        }\
      \n      while$\
      \n      pop$\
      \n    }\
      \n  if$\
      \n}\n"
  -- Functions have a limited size, so the fields are dumped in chunks.
  let allFields := #["crossref"] ++ style.fields
  let chunkSize := 10
  let chunks := (allFields.size + chunkSize - 1) / chunkSize
  for c in 0...chunks do
    out :=
      out ++ s!"\nFUNCTION \{{internal}fields.{c}}\
        \n\{\n"
    for f in allFields.extract (c * chunkSize) ((c + 1) * chunkSize) do
      out := out ++ s!"  \"{f}\" {f} {internal}field\n"
    out := out ++ "}\n"
  out :=
    out ++ s!"\nFUNCTION \{{internal}entry}\
      \n\{ \"E<\" write$ cite$ write$ \">\" write$ newline$\n"
  out := out ++ "  \"T<\" write$ type$ write$ \">\" write$ newline$\n"
  for c in 0...chunks do
    out := out ++ s!"  {internal}fields.{c}\n"
  for f in nameFields do
    if style.fields.contains f then
      out := out ++ s!"  \"{f}\" {f} {internal}names\n"
  out :=
    out ++ "  \"X\" write$ newline$\
      \n}\n\n"
  for t in style.types.push "default.type" do
    out := out ++ s!"FUNCTION \{{t}} \{ {internal}entry }\n"
  out :=
    out ++ s!"\nFUNCTION \{{internal}begin}\
      \n\{ \"P<\" write$ preamble$ write$ \">\" write$ newline$ }\n\n"
  out :=
    out ++ s!"READ\
      \nEXECUTE \{{internal}begin}\
      \nITERATE \{call.type$}\n"
  return out

/-! # Reading BibTeX's output -/

/-- A name as BibTeX splits it. Each part is a list of tokens. -/
structure OracleName where
  first : Array String := #[]
  von : Array String := #[]
  last : Array String := #[]
  jr : Array String := #[]
deriving BEq, Repr

/-- An entry as BibTeX reads it. -/
structure OracleEntry where
  key : String := ""
  type : String := ""
  fields : Array (String × String) := #[]
  names : Array (String × Array OracleName) := #[]

/-- A database as BibTeX reads it. -/
structure OracleDatabase where
  preamble : String := ""
  entries : Array OracleEntry := #[]
  errors : Nat := 0
  warnings : Nat := 0

/-- The text between the frame characters of a dumped line. -/
def unframe (line : String) (skip : Nat) : String := (line.drop skip).dropEnd 1 |>.toString

/-- The tokens of a dumped name part. -/
def partTokens (line : String) : Array String :=
  let text := unframe line 2
  if text.isEmpty then #[] else (text.splitOn "|").toArray

/-- Reads the records that the generated style writes. -/
def readDump (bbl : String) : Except String OracleDatabase := do
  -- BibTeX breaks a line that is longer than `max_print_line` at a space and indents the rest.
  let lines :=
    (bbl.splitOn "\n").foldl (init := #[]) fun (lines : Array String) line =>
      if line.startsWith "  " && !lines.isEmpty then
        lines.modify (lines.size - 1) (· ++ " " ++ (line.drop 2).toString)
      else
        lines.push line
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
        names :=
          names.push {
            first := partTokens lines[i + 1]!
            von := partTokens lines[i + 2]!
            last := partTokens lines[i + 3]!
            jr := partTokens lines[i + 4]!
          }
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
def compare (style : Style) (oracle : OracleDatabase) (db : Database) (messages : Array Message)
    : Array String := Id.run do
  let mut diffs := #[]
  if oracle.preamble != db.preamble then
    diffs :=
      diffs.push s!"preamble: BibTeX has {repr oracle.preamble}, Verso has {repr db.preamble}"
  let errors := messages.filter (·.severity == .error) |>.size
  let warnings := messages.filter (·.severity == .warning) |>.size
  if oracle.errors != errors then
    diffs := diffs.push s!"errors: BibTeX reports {oracle.errors}, Verso reports {errors}"
  if oracle.warnings != warnings then
    diffs := diffs.push s!"warnings: BibTeX reports {oracle.warnings}, Verso reports {warnings}"
  if oracle.entries.size != db.entries.size then
    diffs := diffs.push s!"entries: BibTeX has {oracle.entries.size}, Verso has {db.entries.size}"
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
      let some list := actual.names? field
        | continue
      let mine := allNames list
      if names.size != mine.size then
        diffs := diffs.push s!"{key}: {field}: BibTeX has {names.size} names, Verso has {mine.size}"
        continue
      for name in names, name' in mine do
        let ascii := (name'.first ++ name'.von ++ name'.last ++ name'.jr).toList.all (·.val < 128)
        if ascii && name != tokensOf name' then
          diffs :=
            diffs.push s!"{key}: {field}: BibTeX has {repr name}, Verso has {repr (tokensOf name')}"
  return diffs

/-! # Running BibTeX -/

/--
Loads a set of files with {lit}`bibtex` and with the parser, and fails if they differ.

Later files of the set see the {lit}`@string` definitions of earlier ones. The test does nothing
unless the test option {lit}`--check-bibtex` is given.
-/
def checkSet (paths : TestM (Array System.FilePath)) : Test := do
  unless ← flag "check-bibtex" do
    return
  let paths ← paths
  let bytes ← paths.mapM fun p => (IO.FS.readBinFile p : IO _)
  let latin1 := bytes.any fun b => (String.fromUTF8? b).isNone
  let contents := bytes.map (decode latin1)
  let style := Style.ofContents contents
  -- BibTeX reads copies with plain names, because it can't read every path.
  let names := (Array.range paths.size).map fun i => s!"f{i}"
  IO.FS.withTempDir fun dir => do
    for name in names, b in bytes do
      IO.FS.writeBinFile (dir / s!"{name}.bib") b
    IO.FS.writeFile (dir / "dump.bst") style.bst
    IO.FS.writeFile (dir / "oracle.aux")
      ("\\relax\
          \n\\citation{*}\
          \n\\bibdata{"
        ++ ",".intercalate names.toList
        ++ "}\
          \n\\bibstyle{dump}\n")
    let out ←
      IO.Process.output {
        cmd := "bibtex"
        args := #["oracle"]
        cwd := dir
        env := #[
          ("max_print_line", some "19999"), ("BIBINPUTS", some "."),
          ("BSTINPUTS", some ".")
        ]
      }
    let blgFile := dir / "oracle.blg"
    let blg ← if ← blgFile.pathExists then decode true <$> IO.FS.readBinFile blgFile else pure ""
    unless ← (dir / "oracle.bbl").pathExists do
      fail "BibTeX wrote no output"
        (detail? :=
          some s!"{out.stdout}\
            \n{blg}")
    if countLines blg "of file dump.bst" > 0 && countLines blg "while executing" == 0 then
      fail "BibTeX rejects the generated style" (detail? := some blg)
    let bbl := decode latin1 (← IO.FS.readBinFile (dir / "oracle.bbl"))
    let oracle ←
      match readDump bbl with
      | .ok db => pure db
      | .error e => fail e
    let oracle := {
      oracle with
      errors :=
        countLines blg "I'm skipping whatever remains of this"
          + countLines blg "A bad cross reference-"
      warnings := (blg.splitOn "\n").filter (·.startsWith "Warning--") |>.length
    }
    let (db, messages) := Database.ofFiles (names.zipWith (fun n c => (s!"{n}.bib", c)) contents)
    let diffs := compare style oracle db messages
    unless diffs.isEmpty do
      let shown := diffs.extract 0 20 |>.toList
      let more := if diffs.size > 20 then [s!"… and {diffs.size - 20} more"] else []
      fail s!"BibTeX and the parser read the files differently in {diffs.size} ways"
        (detail? := some ("\n".intercalate (shown ++ more)))

/-- Files of the repository's BibTeX corpus. -/
def repoFiles (files : Array System.FilePath) : TestM (Array System.FilePath) := pure files

/-- Files that {lit}`kpsewhich` finds in TeX Live. -/
def texLiveFiles (files : Array String) : TestM (Array System.FilePath) := files.mapM kpsewhich

/-! # The corpus -/

/-- The parser's fixture of tricky BibTeX reads as BibTeX reads it. -/
@[test]
def oracleTricky : Test := checkSet <| repoFiles #["src" / "tests" / "bibtex" / "tricky.bib"]

/-- Syntax errors and their recovery read as BibTeX reads them. -/
@[test]
def oracleErrors : Test := checkSet <| repoFiles #[oracleCorpus / "errors.bib"]

/-- Unusual names split as BibTeX splits them. -/
@[test]
def oracleNames : Test := checkSet <| repoFiles #[oracleCorpus / "names.bib"]

/-- A file that starts with a byte order mark reads as BibTeX reads it. -/
@[test]
def oracleBom : Test := checkSet <| repoFiles #[oracleCorpus / "bom.bib"]

/-- A Latin-1 file reads as BibTeX reads it. -/
@[test]
def oracleLatin1 : Test := checkSet <| repoFiles #[oracleCorpus / "latin1.bib"]

/-- A field that is longer than BibTeX's output lines reads as BibTeX reads it. -/
@[test]
def oracleLongLine : Test := checkSet <| repoFiles #[oracleCorpus / "longline.bib"]

/-- Field names with underscores read as BibTeX reads them. -/
@[test]
def oracleFieldNames : Test := checkSet <| repoFiles #[oracleCorpus / "fieldnames.bib"]

/--
A chain of cross-references, with keys in different letter cases and strings from an earlier file,
reads as BibTeX reads it.
-/
@[test]
def oracleCrossref : Test :=
  checkSet <| repoFiles #[oracleCorpus / "crossref-strings.bib", oracleCorpus / "crossref.bib"]

/-- BibTeX's own example database reads as BibTeX reads it. -/
@[test]
def oracleXampl : Test := checkSet <| texLiveFiles #["xampl.bib"]

/-- biblatex's example database reads as BibTeX reads it. -/
@[test]
def oracleBiblatexExamples : Test := checkSet <| texLiveFiles #["biblatex-examples.bib"]

/-- The TUGboat bibliography, with over 5000 entries, reads as BibTeX reads it. -/
@[test]
def oracleTugboat : Test := checkSet <| texLiveFiles #["tugboat.bib"]

/-- The bibliography of TeX books reads as BibTeX reads it. -/
@[test]
def oracleTexbook : Test := checkSet <| texLiveFiles #["texbook3.bib"]
