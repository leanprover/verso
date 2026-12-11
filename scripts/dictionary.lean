/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoSearch.PorterStemmer
import Verso.SmartSuggestions
import Lean.Data.EditDistance
import Lean.Data.Json
import Std.Data.HashMap
import Cli

set_option doc.verso true

/-!
An internal tool for developing Verso that queries and maintains the dictionary of Verso's technical
terms in {lit}`dictionary.jsonl`.
-/

open Lean Cli
open Verso.Search.Stemmer.Porter (porterStem)

/-- Whether an entry is awaiting review. -/
inductive Status where
  /-- The entry is awaiting review. -/
  | proposed
  /-- The entry is accepted. -/
  | approved
deriving BEq, Inhabited

/-- The name of a status in the file and in the output. -/
def Status.name : Status → String
  | .proposed => "proposed"
  | .approved => "approved"

/-- A term's meaning. -/
structure Definition where
  /-- The defining text. -/
  text : String
  /-- Extra forms of the term, such as irregular plurals or identifier spellings. -/
  forms : Array String := #[]
  /-- Abbreviations of the term. -/
  abbreviations : Array String := #[]
deriving Inhabited

/-- A term to avoid, with the term to use instead. -/
structure Rejection where
  /-- The canonical term of the definition to use instead. -/
  replacement : String
  /-- Why the term is avoided, or the empty string. -/
  reason : String := ""
deriving Inhabited

/-- What an entry says about its term. -/
inductive Content where
  /-- The term is part of Verso's vocabulary. -/
  | definition (d : Definition)
  /-- The term is avoided in favor of another. -/
  | rejection (r : Rejection)
deriving Inhabited

/-- One entry of the dictionary. -/
structure Entry where
  /-- The canonical term. -/
  term : String
  /-- The review status. -/
  status : Status := .proposed
  /-- The definition or rejection. -/
  content : Content
deriving Inhabited

/-! # Keys -/

/--
Splits a phrase into words.

Words end at whitespace and punctuation, which includes the dots and underscores of identifiers.
A lowercase letter or digit followed by an uppercase letter starts a new word, as does the last
capital of an acronym that a lowercase letter follows.
-/
def words (phrase : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for c in phrase.chars do
    if !c.isAlphanum then
      unless cur.isEmpty do out := out.push cur
      cur := ""
    else if cur.isEmpty then
      cur := c.toString
    else if c.isUpper && (cur.back.isLower || cur.back.isDigit) then
      out := out.push cur
      cur := c.toString
    else if c.isLower && cur.back.isUpper && cur.length > 1 &&
        (cur.dropEnd 1).copy.back.isUpper then
      out := out.push (cur.dropEnd 1).copy
      cur := cur.back.toString.push c
    else
      cur := cur.push c
  unless cur.isEmpty do out := out.push cur
  return out

/-- Joins strings with a separator. -/
def joinWith (sep : String) (xs : Array String) : String :=
  xs.foldl (init := "") fun acc x => if acc.isEmpty then x else acc ++ sep ++ x

/-- Normalizes a phrase to its key: the lowercased, stemmed words, separated by single spaces. -/
def key (phrase : String) : String :=
  joinWith " " ((words phrase).map (porterStem ·.toLower))

/-- info: "content secur polici" -/
#guard_msgs in
#eval key "ContentSecurityPolicy"

/-- info: "verso html parser config" -/
#guard_msgs in
#eval key "Verso.HTMLParser_configs"

/-! # Matching -/

/-- A lookup result. -/
structure Hit where
  /-- The matching entry. -/
  entry : Entry
  /-- A description of what matched, such as {lit}`term` or {lit}`abbreviation CSP`. -/
  matched : String
  /-- The edit distance between the keys, which is zero for abbreviations. -/
  distance : Nat

/-- The closest of the candidates, preferring earlier ones among equals. -/
def closest (candidates : Array (Option (Nat × String))) : Option (Nat × String) :=
  candidates.foldl (init := none) fun
    | some (d, m), some (d', m') => if d' < d then some (d', m') else some (d, m)
    | best, c => best.orElse fun _ => c

/--
Matches a phrase against an entry's term and, for a definition, its forms and abbreviations.

Terms and forms match within {name}`Verso.suggestionThreshold` of the phrase's key. Abbreviations
match when they equal the phrase after lowercasing.
-/
def matchEntry (phrase : String) (e : Entry) : Option (Nat × String) :=
  let k := key phrase
  let fuzzy (what s : String) : Option (Nat × String) :=
    let k' := key s
    (EditDistance.levenshtein k k' (Verso.suggestionThreshold k k')).map (·, what)
  let abbreviation (a : String) : Option (Nat × String) :=
    if a.toLower == phrase.toLower then some (0, s!"abbreviation {a}") else none
  match e.content with
  | .definition d =>
    closest (#[fuzzy "term" e.term] ++ d.forms.map (fun f => fuzzy s!"form {f}" f) ++
      d.abbreviations.map abbreviation)
  | .rejection _ => fuzzy "term" e.term

/--
Looks up a phrase in the entries, ranking hits by distance and then by term.

With {name}`components` set, each word of a phrase that has several words is also looked up alone.
-/
def lookup (phrase : String) (entries : Array Entry) (components := true) : Array Hit :=
  let parts := words phrase
  let parts := if components && parts.size > 1 then parts else #[]
  let hits := entries.filterMap fun e =>
    let viaParts := parts.map fun w =>
      (matchEntry w e).map fun (d, m) => (d, s!"component {w} as {m}")
    (closest (#[matchEntry phrase e] ++ viaParts)).map fun (d, m) =>
      { entry := e, matched := m, distance := d }
  hits.qsort fun a b =>
    a.distance < b.distance || (a.distance == b.distance && a.entry.term < b.entry.term)

/-- Test entries for lookups. -/
def sampleEntries : Array Entry := #[
  { term := "content security policy",
    content := .definition { text := "A policy.", abbreviations := #["CSP"] } },
  { term := "genre", content := .definition { text := "A kind of document." } }]

/-- info: #[("content security policy", "component Csp as abbreviation CSP")] -/
#guard_msgs in
#eval (lookup "CspConfig" sampleEntries).map (fun h => (h.entry.term, h.matched))

/-- info: #[("content security policy", "term")] -/
#guard_msgs in
#eval (lookup "content securty policies" sampleEntries).map (fun h => (h.entry.term, h.matched))

/-! # File format -/

/-- Renders an array of strings as a JSON array. -/
def jsonArray (xs : Array String) : String :=
  "[" ++ joinWith "," (xs.map (Json.renderString ·)) ++ "]"

/-- Encodes an entry as one line of JSON with the fields in their fixed order. -/
def Entry.encode (e : Entry) : String :=
  let field (name value : String) := s!",{Json.renderString name}:{value}"
  let str (s : String) := Json.renderString s
  let head := "{" ++ s!"{str "term"}:{str e.term}" ++ field "status" (str e.status.name)
  let rest := match e.content with
    | .definition d =>
      field "kind" (str "definition") ++ field "definition" (str d.text) ++
        (if d.forms.isEmpty then "" else field "forms" (jsonArray d.forms)) ++
        (if d.abbreviations.isEmpty then "" else field "abbreviations" (jsonArray d.abbreviations))
    | .rejection r =>
      field "kind" (str "rejection") ++ field "replacement" (str r.replacement) ++
        (if r.reason.isEmpty then "" else field "reason" (str r.reason))
  head ++ rest ++ "}"

/-- Decodes one line of JSON, failing on a field that doesn't belong to the entry's kind. -/
def Entry.decode (line : String) : Except String Entry := do
  let j ← Json.parse line
  let optional (field : String) {α} [FromJson α] (default : α) : Except String α :=
    match j.getObjVal? field with
    | .ok v => fromJson? v
    | .error _ => pure default
  let term ← j.getObjValAs? String "term"
  let status ← match ← j.getObjValAs? String "status" with
    | "proposed" => pure Status.proposed
    | "approved" => pure .approved
    | s => throw s!"unknown status {s}"
  let kind ← j.getObjValAs? String "kind"
  let (fields, content) ← match kind with
    | "definition" =>
      pure (#["definition", "forms", "abbreviations"], Content.definition {
        text := ← j.getObjValAs? String "definition",
        forms := ← optional "forms" #[],
        abbreviations := ← optional "abbreviations" #[] })
    | "rejection" =>
      pure (#["replacement", "reason"], .rejection {
        replacement := ← j.getObjValAs? String "replacement",
        reason := ← optional "reason" "" })
    | k => throw s!"unknown kind {k}"
  for (field, _) in ← j.getObj? do
    unless #["term", "status", "kind"].contains field || fields.contains field do
      throw s!"the field {field} doesn't belong to a {kind}"
  return { term, status, content }

/-- The numbered lines of a file, without the empty segment after the last newline. -/
def numberedLines (text : String) : Array (Nat × String) :=
  let segments := (text.split '\n').toArray.map (·.copy)
  let segments := if segments.back? == some "" then segments.pop else segments
  segments.mapIdx fun i s => (i + 1, s)

/-- The canonical form of a dictionary: the entries sorted by term, one encoded entry per line. -/
def canonical (entries : Array Entry) : String :=
  (entries.qsort (·.term < ·.term)).foldl (init := "") fun acc e => acc ++ e.encode ++ "\n"

/-- Reads the dictionary, which is empty when the file is missing. -/
def load (path : System.FilePath) : IO (Array Entry) := do
  unless ← path.pathExists do return #[]
  let mut entries := #[]
  for (n, line) in numberedLines (← IO.FS.readFile path) do
    match Entry.decode line with
    | .ok e => entries := entries.push e
    | .error err => throw <| .userError s!"{path}:{n}: {err}"
  return entries

/-- Describes each rejection with a replacement that isn't the term of a definition. -/
def replacementProblems (entries : Array Entry) : Array String :=
  entries.filterMap fun e => match e.content with
    | .rejection r =>
      let found := entries.any fun d => d.term == r.replacement && d.content matches .definition _
      if found then none
      else some s!"{e.term}: the replacement {r.replacement} isn't the term of a definition"
    | .definition _ => none

/--
The keys of an entry's term, forms, and abbreviations.

Abbreviations are keyed by lowercasing.
-/
def Entry.keys (e : Entry) : Array String :=
  let own := #[key e.term]
  let more := match e.content with
    | .definition d => d.forms.map key ++ d.abbreviations.map String.toLower
    | .rejection _ => #[]
  more.foldl (init := own) fun ks k => if ks.contains k then ks else ks.push k

/--
Validates the text of a dictionary file and returns a description of each problem found.

With {name}`allApproved` set, proposed entries are problems too.
-/
def checkText (text : String) (allApproved : Bool) : Array String := Id.run do
  let mut problems := #[]
  let mut entries := #[]
  let mut previous : Option String := none
  for (n, line) in numberedLines text do
    match Entry.decode line with
    | .error err => problems := problems.push s!"line {n}: {err}"
    | .ok e =>
      entries := entries.push e
      if e.encode != line then
        problems := problems.push s!"line {n}: the fields or their encoding aren't canonical"
      if previous.any (· ≥ e.term) then
        problems := problems.push s!"line {n}: {e.term} is out of order"
      previous := some e.term
  if problems.isEmpty && text != canonical entries then
    problems := problems.push "the file differs from its canonical form"
  let mut owners : Std.HashMap String String := {}
  for e in entries do
    for k in e.keys do
      if let some other := owners[k]? then
        problems := problems.push s!"{other} and {e.term} share the key \"{k}\""
      else owners := owners.insert k e.term
  problems := problems ++ replacementProblems entries
  if allApproved then
    for e in entries do
      if e.status == .proposed then problems := problems.push s!"{e.term} is proposed"
  return problems

/-! # Commands -/

/-- The dictionary file that the command line names. -/
def fileOf (p : Parsed) : System.FilePath := p.flag! "file" |>.as! String

/-- The value of an optional string flag. -/
def stringFlag? (p : Parsed) (name : String) : Option String := p.flag? name |>.map (·.as! String)

/-- The value of an optional list flag, with empty items removed. -/
def listFlag? (p : Parsed) (name : String) : Option (Array String) :=
  p.flag? name |>.map fun f => (f.as! (Array String)).filter (!·.isEmpty)

/-- Prints hits on standard error, one per line, with what matched. -/
def printNearMatches (hits : Array Hit) : IO Unit := do
  if hits.isEmpty then
    IO.eprintln "There are no near matches."
  else
    IO.eprintln "Near matches:"
    for h in hits do IO.eprintln s!"  {h.entry.term} (matched {h.matched})"

/-- Reports a term that no entry has, with the near matches. -/
def missing (entries : Array Entry) (term : String) : IO UInt32 := do
  IO.eprintln s!"error: no entry has the term {term}."
  printNearMatches (lookup term entries)
  return 1

/--
Reports whether a new term is blocked: it is already a term, or it has near matches among the
other entries and {lit}`--distinct` is absent.
-/
def blocked (p : Parsed) (term : String) (others : Array Entry) : IO Bool := do
  if others.any (·.term == term) then
    IO.eprintln s!"error: {term} is already a term."
    return true
  if p.hasFlag "distinct" then return false
  let hits := lookup term others (components := false)
  if hits.isEmpty then return false
  IO.eprintln s!"error: {term} is close to existing entries. \
    Pass --distinct if it is a separate term."
  printNearMatches hits
  return true

/--
Writes the entries in canonical form.

The write fails when a rejection's replacement isn't the term of a definition.
-/
def save (path : System.FilePath) (entries : Array Entry) : IO UInt32 := do
  let problems := replacementProblems entries
  if problems.isEmpty then
    IO.FS.writeFile path (canonical entries)
    return 0
  for problem in problems do IO.eprintln s!"error: {problem}"
  return 1

/-- Renders a hit with its term, what matched, its status, and its content. -/
def Hit.render (h : Hit) : String :=
  let e := h.entry
  let head := s!"{e.term} ({e.status.name}, matched {h.matched})"
  match e.content with
  | .definition d =>
    head ++ s!"\n  definition: {d.text}" ++
      (if d.forms.isEmpty then "" else s!"\n  forms: {joinWith ", " d.forms}") ++
      (if d.abbreviations.isEmpty then ""
        else s!"\n  abbreviations: {joinWith ", " d.abbreviations}")
  | .rejection r =>
    head ++ s!"\n  rejected: use {r.replacement}" ++
      (if r.reason.isEmpty then "" else s!"\n  reason: {r.reason}")

/-- Runs {lit}`query`. -/
def runQuery (p : Parsed) : IO UInt32 := do
  let phrase := p.positionalArg! "phrase" |>.as! String
  let hits := lookup phrase (← load (fileOf p))
  if hits.isEmpty then IO.println s!"No entries match {phrase}."
  for h in hits do IO.println h.render
  return 0

/-- Runs {lit}`define`. -/
def runDefine (p : Parsed) : IO UInt32 := do
  let entries ← load (fileOf p)
  let term := p.positionalArg! "term" |>.as! String
  if ← blocked p term entries then return 1
  save (fileOf p) <| entries.push { term, content := .definition {
    text := p.positionalArg! "definition" |>.as! String,
    forms := listFlag? p "forms" |>.getD #[],
    abbreviations := listFlag? p "abbreviations" |>.getD #[] } }

/-- Runs {lit}`reject`. -/
def runReject (p : Parsed) : IO UInt32 := do
  let entries ← load (fileOf p)
  let term := p.positionalArg! "term" |>.as! String
  let content := .rejection {
    replacement := p.positionalArg! "replacement" |>.as! String,
    reason := stringFlag? p "reason" |>.getD "" }
  match entries.findIdx? (·.term == term) with
  | some i =>
    if entries[i]!.status == .approved then
      IO.eprintln s!"error: {term} is approved. Run edit on it first to reset it to proposed."
      return 1
    save (fileOf p) <| entries.set! i { entries[i]! with content }
  | none =>
    if ← blocked p term entries then return 1
    save (fileOf p) <| entries.push { term, content }

/-- Runs {lit}`approve`. -/
def runApprove (p : Parsed) : IO UInt32 := do
  let entries ← load (fileOf p)
  let term := p.positionalArg! "term" |>.as! String
  let some i := entries.findIdx? (·.term == term) | missing entries term
  save (fileOf p) <| entries.modify i ({ · with status := .approved })

/-- Runs {lit}`edit`. -/
def runEdit (p : Parsed) : IO UInt32 := do
  let entries ← load (fileOf p)
  let term := p.positionalArg! "term" |>.as! String
  let some i := entries.findIdx? (·.term == term) | missing entries term
  let e := entries[i]!
  let (wrong, content) := match e.content with
    | .definition d => (#["replacement", "reason"], Content.definition {
        text := stringFlag? p "definition" |>.getD d.text,
        forms := listFlag? p "forms" |>.getD d.forms,
        abbreviations := listFlag? p "abbreviations" |>.getD d.abbreviations })
    | .rejection r => (#["definition", "forms", "abbreviations"], .rejection {
        replacement := stringFlag? p "replacement" |>.getD r.replacement,
        reason := stringFlag? p "reason" |>.getD r.reason })
  for field in wrong do
    if p.hasFlag field then
      IO.eprintln s!"error: --{field} doesn't apply to {term}, which has the other kind."
      return 1
  let newTerm := stringFlag? p "term" |>.getD term
  if newTerm != term then
    if ← blocked p newTerm (entries.eraseIdx! i) then return 1
  let entries := entries.set! i { term := newTerm, status := .proposed, content }
  let entries := entries.map fun other => match other.content with
    | .rejection r =>
      if r.replacement == term then
        { other with content := .rejection { r with replacement := newTerm } }
      else other
    | .definition _ => other
  save (fileOf p) entries

/-- Runs {lit}`remove`. -/
def runRemove (p : Parsed) : IO UInt32 := do
  let entries ← load (fileOf p)
  let term := p.positionalArg! "term" |>.as! String
  let some i := entries.findIdx? (·.term == term) | missing entries term
  save (fileOf p) (entries.eraseIdx! i)

/-- Runs {lit}`format`. -/
def runFormat (p : Parsed) : IO UInt32 := do
  IO.FS.writeFile (fileOf p) (canonical (← load (fileOf p)))
  return 0

/-- Runs {lit}`check`. -/
def runCheck (p : Parsed) : IO UInt32 := do
  let text ← if ← (fileOf p).pathExists then IO.FS.readFile (fileOf p) else pure ""
  let problems := checkText text (p.hasFlag "all-approved")
  for problem in problems do IO.eprintln s!"error: {problem}"
  return if problems.isEmpty then 0 else 1

/-! # Command line -/

/-- The explanation of the tool that ends the help of every command. -/
def overview : String :=
  "This is an internal tool for developing Verso. It maintains dictionary.jsonl at the repository \
  root: the dictionary of Verso's technical terms, together with rejected terms and their \
  replacements.\n\n\
  Each entry has a term, a status, and content. The status is proposed or approved. The content \
  is a definition or a rejection. A definition has the defining text, extra forms of the term, and \
  abbreviations of the term. A rejection has a replacement, which is the term of a definition, \
  and an optional reason.\n\n\
  Workflow: query the dictionary before coining a term. Propose a term with define, or record a \
  term to avoid with reject. Both add proposed entries. Leave approve to the human reviewer.\n\n\
  Lookups match fuzzily, through plurals, misspellings, abbreviations, and the words of \
  identifiers. Mutations require the canonical term exactly. A mutation that names a missing term \
  prints the near matches. A new term that is close to existing entries needs --distinct.\n\n\
  Abbreviations: prose writes a term in full at its first occurrence, and identifiers always spell \
  it out.\n\n\
  Every write produces the canonical form: one JSON object per line, sorted by term. CI runs \
  check --all-approved."

/-- The help text of a command: its own explanation, followed by the overview. -/
def explain (text : String) : Extension := longDescription s!"{text}\n\n{overview}"

/-- The {lit}`query` command. -/
def queryCmd : Cmd := `[Cli|
  query VIA runQuery; "Looks up a phrase."
  FLAGS:
    file : String; "The dictionary file."
  ARGS:
    phrase : String; "A term, a phrase, or an identifier."
  EXTENSIONS: explain "Prints each matching entry with its canonical term, what matched (term, \
    form, abbreviation, or a component word of the phrase), its status, and its content."]

/-- The {lit}`define` command. -/
def defineCmd : Cmd := `[Cli|
  define VIA runDefine; "Proposes a definition."
  FLAGS:
    file : String; "The dictionary file."
    forms : Array String; "Extra forms of the term, separated by commas."
    abbreviations : Array String; "Abbreviations of the term, separated by commas."
    distinct; "Confirms that the term is separate from its near matches."
  ARGS:
    term : String; "The new term."
    definition : String; "The defining text."
  EXTENSIONS: explain "Adds a proposed definition. It fails when the term has near matches, \
    unless --distinct confirms that the term is a separate one."]

/-- The {lit}`reject` command. -/
def rejectCmd : Cmd := `[Cli|
  reject VIA runReject; "Proposes a rejection."
  FLAGS:
    file : String; "The dictionary file."
    reason : String; "Why the term is avoided."
    distinct; "Confirms that the term is separate from its near matches."
  ARGS:
    term : String; "The term to avoid."
    replacement : String; "The canonical term of the definition to use instead."
  EXTENSIONS: explain "Adds a proposed rejection, or turns an existing proposed entry into a \
    rejection. A new term fails when it has near matches, unless --distinct confirms that it is a \
    separate one."]

/-- The {lit}`approve` command. -/
def approveCmd : Cmd := `[Cli|
  approve VIA runApprove; "Approves an entry."
  FLAGS:
    file : String; "The dictionary file."
  ARGS:
    term : String; "The canonical term."
  EXTENSIONS: explain "Sets the entry's status to approved. Approval is the human reviewer's step."]

/-- The {lit}`edit` command. -/
def editCmd : Cmd := `[Cli|
  edit VIA runEdit; "Changes fields of an entry."
  FLAGS:
    file : String; "The dictionary file."
    term : String; "A new term, which renames the entry."
    definition : String; "New defining text."
    forms : Array String; "New extra forms, separated by commas."
    abbreviations : Array String; "New abbreviations, separated by commas."
    replacement : String; "A new replacement."
    reason : String; "A new reason."
    distinct; "Confirms that a new term is separate from its near matches."
  ARGS:
    term : String; "The canonical term."
  EXTENSIONS: explain "Changes the named fields and resets the entry to proposed. A rename \
    updates the rejections that point at the old term, which keep their status. A new term fails \
    when it has near matches among the other entries, unless --distinct confirms that it is a \
    separate one."]

/-- The {lit}`remove` command. -/
def removeCmd : Cmd := `[Cli|
  remove VIA runRemove; "Deletes an entry."
  FLAGS:
    file : String; "The dictionary file."
  ARGS:
    term : String; "The canonical term."
  EXTENSIONS: explain "Deletes the entry. It fails when a rejection points at the entry."]

/-- The {lit}`format` command. -/
def formatCmd : Cmd := `[Cli|
  format VIA runFormat; "Rewrites the file in canonical form."
  FLAGS:
    file : String; "The dictionary file."
  EXTENSIONS: explain "Sorts the entries by term and writes each with the fixed field order and \
    encoding."]

/-- The {lit}`check` command. -/
def checkCmd : Cmd := `[Cli|
  check VIA runCheck; "Validates the file."
  FLAGS:
    file : String; "The dictionary file."
    "all-approved"; "Also fails on proposed entries."
  EXTENSIONS: explain "Fails on a line that doesn't decode, a file that differs from its canonical \
    form, two entries that share a key among their terms, forms, and abbreviations, and a \
    rejection with a replacement that isn't the term of a definition."]

/-- Prints the help of the tool. -/
def runRoot (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 0

/-- The command line of the tool. -/
def dictionaryCmd : Cmd := `[Cli|
  "Verso.Internal.dictionary" VIA runRoot;
    "An internal tool for developing Verso: the dictionary of Verso's technical terms."
  FLAGS:
    file : String; "The dictionary file."
  SUBCOMMANDS: queryCmd; defineCmd; rejectCmd; approveCmd; editCmd; removeCmd; formatCmd; checkCmd
  EXTENSIONS: longDescription overview]

/--
Separates the {lit}`--file` options from the other arguments, returning the last file.

The lake script passes the workspace's dictionary first, so a later {lit}`--file` wins.
-/
def splitFile (file : String) : List String → String × List String
  | "--file" :: f :: rest => splitFile f rest
  | arg :: rest =>
    if let some f := arg.dropPrefix? "--file=" then splitFile f.copy rest
    else let (f, rest) := splitFile file rest; (f, arg :: rest)
  | [] => (file, [])

/-- Runs the tool. -/
def main (args : List String) : IO UInt32 := do
  let (file, rest) := splitFile "dictionary.jsonl" args
  dictionaryCmd.validate (rest ++ ["--file", file])
