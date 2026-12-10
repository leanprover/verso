/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Command
public import Lean.Elab.InfoTree

public import Verso
public import Verso.FS
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab.Monad
public import Verso.Code
public import Verso.Instances

public import SubVerso.Highlighting
public import SubVerso.Examples

public import VersoManual.InlineLean.Scopes
public import VersoManual.InlineLean.IO.Context
public meta import VersoManual.InlineLean.IO.Context
public import VersoManual.InlineLean.Block

public section

open Verso ArgParse Doc Elab Genre.Manual Html Code Highlighted.WebAssets
open SubVerso.Highlighting Highlighted
open Lean Elab
open Lean.Doc (VersoCodeBlock)

open Lean.Elab.Tactic.GuardMsgs

open Lean.Elab.Term (mkFreshIdent)

open Verso.Genre.Manual.InlineLean.IOExample

namespace Verso.Genre.Manual.InlineLean

inductive FileType where
  | stdin | stdout | stderr
  | input (file : System.FilePath)
  | output (file : System.FilePath)
  | other (file : System.FilePath)
deriving ToJson, FromJson, Repr, BEq, DecidableEq

meta instance : Quote FileType where
  quote
    | .stdin => Syntax.mkCApp ``FileType.stdin #[]
    | .stdout => Syntax.mkCApp ``FileType.stdout #[]
    | .stderr => Syntax.mkCApp ``FileType.stderr #[]
    | .input f => Syntax.mkCApp ``FileType.input #[quote f]
    | .output f => Syntax.mkCApp ``FileType.output #[quote f]
    | .other f => Syntax.mkCApp ``FileType.other #[quote f]


def Block.exampleFile (type : FileType) : Block where
  data := ToJson.toJson type

structure ExampleFileConfig where
  type : FileType
  «show» : Bool := true

meta def FileType.parse [Monad m] [MonadError m] : ArgParse m FileType :=
    (.positional `type (literally `stdin) *> pure .stdin) <|>
    (.positional `type (literally `stdout) *> pure .stdout) <|>
    (.positional `type (literally `stderr) *> pure .stderr) <|>
    (.positional `type (literally `stderr) *> pure .stderr) <|>
    (FileType.input <$> (.positional `type (literally `input) *> .positional `filename path)) <|>
    (FileType.output <$> (.positional `type (literally `output) *> .positional `filename path)) <|>
    (FileType.other <$> (.positional `type (literally `other) *> .positional `filename path))
where
  path : ValDesc m System.FilePath := Coe.coe <$> ValDesc.string

  literally (n : Name) : ValDesc m Unit := {
    description := n
    signature := .Ident
    get := fun
      | .name x => if x.getId == n then pure () else throwErrorAt x m!"Expected '{toString n}', got '{toString x.getId}'"
      | nonName => throwError m!"Expected '{toString n}', got {repr nonName}"
  }

section

variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

meta def ExampleFileConfig.parse  : ArgParse m ExampleFileConfig :=
  ExampleFileConfig.mk <$> FileType.parse <*> (.flag `show true)

meta def IOExample.exampleFileSyntax [Monad m] [MonadQuotation m] (type : FileType) (contents : String) : m Term := do
  ``(Block.other (Block.exampleFile $(quote type)) #[Block.code $(quote contents)])

meta instance : FromArgs ExampleFileConfig m := ⟨ExampleFileConfig.parse⟩

end

@[code_block]
meta def exampleFile : CodeBlockExpanderOf ExampleFileConfig
  | config, str => do
    let s := str.getVersoCodeBlock
    if config.show then
      IOExample.exampleFileSyntax config.type s
    else
      `(Block.concat #[])


private def exampleFileCss :=
r#"
.example-file {
  white-space: normal;
  font-family: var(--verso-structure-font-family);
  margin: 1rem;
  width: fit-content;
  border: 1px solid #ddd;
  padding: 0.5rem;

  /* These are necessary for the container to behave nicely on mobile */
  overflow-x: auto;
  max-width: 100%;
  box-sizing: border-box;
}
.example-file::before {
  counter-reset: linenumber;
}
.example-file > .line {
  display: block;
  white-space: pre;
  counter-increment: linenumber;
  font-family: var(--verso-code-font-family);
}
.example-file > .line::before {
  -webkit-user-select: none;
  display: inline-block;
  content: counter(linenumber);
  border-right: 1px solid #ddd;
  width: 2em;
  padding-right: 0.25em;
  margin-right: 0.25em;
  font-family: var(--verso-code-font-family);
  text-align: right;
}
.example-file > .line::after {
  -webkit-user-select: none;
  display: inline-block;
  content: "⏎";
  opacity: 0;
}
.example-file > .line:hover::after {
  opacity: 1;
}
.example-file > .line:hover, .example-file > .line:hover::before {
  background-color: #eee;
}
.example-file > .empty {
  display: block;
  white-space: pre;
  font-family: var(--verso-code-font-family);
  font-style: italic;
}
.example-file > .empty::before {
  -webkit-user-select: none;
  display: inline-block;
  content: "";
  border-right: 1px solid #ddd;
  width: 2em;
  padding-right: 0.25em;
  margin-right: 0.25em;
  font-family: var(--verso-code-font-family);
  text-align: right;
}
"#

section
open Verso.Output Html
private def exampleFileHtmlWrapper (descr : Html) (content : Html) (static : Bool) : Html :=
  let descr := if static then html%{<p class="example-file-label">{descr}</p>} else descr
  html%{
    <div class="example-file">
      {descr}
      {content}
    </div>
  }

private def exampleFileLines (str : String) : Html :=
  if str.isEmpty || str == "\n" then
    html%{<code class="empty">{"<empty>"}</code>}
  else
    getLines str |>.map (html%{<code class="line">{show String from ·}</code>})
where
  getLines (file : String) : Array String :=
    let lines := file.splitToList (· == '\n') |>.toArray
    if lines.back? == some "" then lines.pop else lines
end

block_extension Block.exampleLeanFile (filename : String) where
  data := .str filename
  traverse _ _ _ := pure none
  toTeX :=
  open Verso.Output.TeX in
  some <| fun _ goB _ data blocks => do
    let .str filename := data
      | reportError "Failed to deserialize filename from {data.compress} (expected a string)"
        return .empty
    let descr := \TeX{\texttt{\Lean{"File: " ++ filename} } }
    pure <| .seq #[.raw "\\begin{FileVerbatim}[label={", descr, .raw "}]\n",
    (← Verso.Doc.TeX.withBlocksNotAsParagraphs <| blocks.mapM goB), .raw "\n\\end{FileVerbatim}\n" ]

  extraCss := [exampleFileCss]
  toHtml := open Verso.Output Html in
    some <| fun _ goB _ data blocks => do
      let .str filename := data
        | reportError "Failed to deserialize filename from {data.compress} (expected a string)"
          return .empty
      let static := (← Verso.Doc.Html.HtmlT.options).static
      let descr := if static then html%{File: <code>{filename}</code>} else html%{<code>{filename}</code>}
      return exampleFileHtmlWrapper descr (← blocks.mapM goB) static

@[block_extension Block.exampleFile]
def Block.exampleFile.descr : BlockDescr := withHighlighting {
  traverse _ _ _ := pure none

  toTeX :=
    open Verso.Output.TeX in
    open Verso.Doc.TeX in
    some <| fun _ _ _ data blocks => do
      match FromJson.fromJson? (α := FileType) data with
      | .error err =>
        IO.println <| "Couldn't deserialize file metadata while rendering TeX: " ++ err
        pure .empty
      | .ok type =>
        let str ←
          match blocks with
          | #[.code s] => pure s
          | other =>
            IO.println <| s!"Expected a single code block in an example file, but got {other.size} blocks"
            return .empty
        let str := str.trimAscii.copy
        let descr : Output.TeX :=
          match type with
          | .stdin => \TeX{\texttt{"stdin"} }
          | .stdout => \TeX{\texttt{"stdout"} }
          | .stderr => \TeX{\texttt{"stderr"} }
          | .input f => \TeX{\texttt{\Lean{"Input: " ++ f.toString} } }
          | .output f => \TeX{\texttt{\Lean{"Output: " ++ f.toString} } }
          | .other f => \TeX{\texttt{\Lean{"File: " ++ f.toString} } }
        pure <| .seq #[.raw "\\begin{FileVerbatim}[label={", descr, .raw "}]\n", .raw str, .raw "\n\\end{FileVerbatim}\n" ]


  extraCss := [exampleFileCss]
  toHtml :=
    open Verso.Output Html in
    some <| fun _ _ _ data blocks => do
      match FromJson.fromJson? (α := FileType) data with
      | .error err =>
        reportError <| "Couldn't deserialize file metadata while rendering HTML: " ++ err
        pure .empty
      | .ok type =>
        let str ←
          match blocks with
          | #[.code s] => pure s
          | other =>
            reportError <| s!"Expected a single code block in an example file, but got {other.size} blocks"
            return .empty
        let descr : Html :=
          match type with
          | .stdin => html%{<code>stdin</code>}
          | .stdout => html%{<code>stdout</code>}
          | .stderr => html%{<code>stderr</code>}
          | .input f => html%{Input: <code>{f.toString}</code>}
          | .output f => html%{Output: <code>{f.toString}</code>}
          | .other f => html%{File: <code>{f.toString}</code>}

        let static := (← Verso.Doc.Html.HtmlT.options).static
        let content :=
          if static then
            if str.isEmpty then html%{<p>Empty file</p>} else html%{<pre><code>{str}</code></pre>}
          else exampleFileLines str

        return exampleFileHtmlWrapper descr content static
}


namespace IOExample

private def getSubversoDir : IO System.FilePath := do
  let srcSearchPath ← getSrcSearchPath
  let libSearchPath := (← IO.getEnv "LEAN_PATH")
    |>.map System.SearchPath.parse
    |>.getD []
  let searchPath := srcSearchPath ++ libSearchPath
  let path? := searchPath.find? (·.components.contains "subverso")

  let some path := path?
    | throw <| IO.userError <|
        "Failed to load subverso package path from these candidates:\n" ++
        String.join (searchPath.map (s!" * {·}\n"))
  let p := path.normalize.components.reverse.dropWhile (· != "subverso") |>.reverse |> System.mkFilePath
  if ← p.isDir then
    pure <| (← IO.currentDir) / p
  else
    throw <| IO.userError s!"SubVerso directory {p} not found"


meta def startExample [Monad m] [MonadEnv m] [MonadError m] [MonadQuotation m] [MonadRef m] : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | some _ => throwError "Can't initialize - already in a context"
  | none =>
    let leanCodeName ← mkFreshIdent (← getRef)
    modifyEnv fun env =>
      ioExampleCtx.setState env (some {leanCodeName})

meta def saveLeanCode (src : VersoCodeBlock) : DocElabM Ident := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't set Lean code - not in an IO example"
  | some st =>
    if st.code.isNone then
      modifyEnv fun env =>
        ioExampleCtx.setState env (some {st with code := src})
      return st.leanCodeName
    else throwError "Code already specified"


meta def saveInputFile [Monad m] [MonadEnv m] [MonadError m] (name : System.FilePath) (contents : VersoCodeBlock) : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't save file - not in an IO example"
  | some st =>
    modifyEnv fun env => ioExampleCtx.setState env (some {st with inputFiles := st.inputFiles.push (name, contents)})

meta def saveOutputFile [Monad m] [MonadEnv m] [MonadError m] (name : System.FilePath) (contents : VersoCodeBlock) : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't save file - not in an IO example"
  | some st =>
    modifyEnv fun env => ioExampleCtx.setState env (some {st with outputFiles := st.outputFiles.push (name, contents)})

meta def saveStdin [Monad m] [MonadEnv m] [MonadError m] (contents : VersoCodeBlock) : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't save stdin - not in an IO example"
  | some st =>
    match st.stdin with
    | none => modifyEnv fun env => ioExampleCtx.setState env (some {st with stdin := some contents})
    | some _ => throwError "stdin already specified"

meta def saveStdout [Monad m] [MonadEnv m] [MonadError m] (contents : VersoCodeBlock) : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't save stdout - not in an IO example"
  | some st =>
    match st.stdout with
    | none => modifyEnv fun env => ioExampleCtx.setState env (some {st with stdout := some contents})
    | some _ => throwError "stdout already specified"

meta def saveStderr [Monad m] [MonadEnv m] [MonadError m] (contents : VersoCodeBlock) : m Unit := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwError "Can't save stderr - not in an IO example"
  | some st =>
    match st.stderr with
    | none => modifyEnv fun env => ioExampleCtx.setState env (some {st with stderr := some contents})
    | some _ => throwError "stderr already specified"


meta def check
    (leanCode : VersoCodeBlock) (leanCodeName : Name)
    (inputFiles outputFiles : Array (System.FilePath × VersoCodeBlock))
    (stdin stdout stderr : Option VersoCodeBlock) : DocElabM Highlighted :=
  IO.FS.withTempDir fun dirname => do
    let toolchain : String ← IO.FS.readFile "lean-toolchain"
    let leanCodeName : String :=
      match leanCodeName with
      -- | .str .anonymous n => n
      | _ => "Main"
    let out ← IO.Process.output {cmd := "lake", args := #["env", "which", "subverso-extract-mod"]}
    if out.exitCode != 0 then
      throwError
        m!"When running 'lake env which subverso-extract-mod', the exit code was {out.exitCode}\n" ++
        m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"
    let some «subverso-extract-mod» := out.stdout.splitOn "\n" |>.head?
      | throwError "No executable path found"
    let «subverso-extract-mod» ← IO.FS.realPath «subverso-extract-mod»

    -- Avoid contention during parallel builds
    let leanFileName : System.FilePath := (leanCodeName : System.FilePath).addExtension "lean"
    IO.FS.writeFile (dirname / "lean-toolchain") toolchain
    IO.FS.writeFile (dirname / leanFileName) leanCode.getVersoCodeBlock
    IO.FS.writeFile (dirname / "lakefile.toml")
      s!"name = \"example\"
  defaultTargets = [\"{leanCodeName}\"]

  [[lean_exe]]
  name = \"{leanCodeName}\"
  "
    for (f, i) in inputFiles do
      IO.FS.writeFile (dirname / f) i.getVersoCodeBlock

    let out ← IO.Process.output {cmd := "lake", args := #["clean"], cwd := some dirname}
    if out.exitCode != 0 then
      throwError
        m!"When running 'lake clean' in {dirname}, the exit code was {out.exitCode}\n" ++
        m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"

    let out ← IO.Process.output {cmd := "lake", args := #["build"], cwd := some dirname}
    if out.exitCode != 0 then
      throwError
        m!"When running 'lake build' in {dirname}, the exit code was {out.exitCode}\n" ++
        m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"
    let proc ← IO.Process.spawn {cmd := "lake", args := #["--quiet", "exe", leanCodeName], cwd := some dirname, stdin := .piped, stdout := .piped, stderr := .piped}
    let (stdinH, proc) ← proc.takeStdin
    stdinH.putStr (stdin.map (·.getVersoCodeBlock) |>.getD "")
    stdinH.flush
    let stdoutTask ← IO.asTask proc.stdout.readToEnd Task.Priority.dedicated
    let stderrOut ← proc.stderr.readToEnd
    let exitCode ← proc.wait

    let ref ← getRef
    let loc {k} (s : Option (TSyntax k)) : Syntax := s.map (·.raw) |>.getD ref

    if exitCode != 0 then
      Lean.logError s!"Running 'lake --quiet exe {leanCodeName}' failed with exit code {exitCode}."

    let stdoutOut ← IO.ofExcept stdoutTask.get
    let expectedStdout := stdout.map (·.getVersoCodeBlock) |>.getD ""
    if stdoutOut.trimAscii != expectedStdout.trimAscii then
      if let some stdoutLit := stdout then
        Verso.Doc.Suggestion.saveSuggestion stdoutLit (shorten stdoutOut) stdoutOut
      logErrorAt (loc stdout) s!"Mismatched stdout. Expected:\n{expectedStdout}\nGot:\n{stdoutOut}"

    let expectedStderr := stderr.map (·.getVersoCodeBlock) |>.getD ""
    if stderrOut.trimAscii != expectedStderr.trimAscii then
      if let some stderrLit := stderr then
        Verso.Doc.Suggestion.saveSuggestion stderrLit (shorten stderrOut) stderrOut
      logErrorAt (loc stderr) s!"Mismatched stderr. Expected:\n{stderr.map (·.getVersoCodeBlock) |>.getD ""}\nGot:{stderrOut}\n"

    for (f, o) in outputFiles do
      let f' := dirname / f
      if ← f'.pathExists then
        let contents ← IO.FS.readFile f'
        if contents.trimAscii != o.getVersoCodeBlock.trimAscii then
          Verso.Doc.Suggestion.saveSuggestion o (shorten contents) contents
          logErrorAt (loc (some o)) s!"Output file {f} mismatch. Got:\n{contents}"
      else Lean.logError s!"Output file {f} not found"

    let jsonFile := s!"{leanCodeName}.json"
    let out ← IO.Process.output {cmd := toString «subverso-extract-mod» , args := #[leanCodeName, jsonFile], cwd := some dirname}
    if out.exitCode != 0 then
      throwError
        m!"When running '{«subverso-extract-mod»} {leanCodeName} {jsonFile}' in {dirname}, the exit code was {out.exitCode}\n" ++
        m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"
    let json ← IO.FS.readFile (dirname / jsonFile)
    let json ← IO.ofExcept <| Json.parse json
    let code ← match SubVerso.Module.Module.fromJson? json with
      | .ok v => pure (v.items.map (·.code))
      | .error e => throwError m!"Failed to deserialized JSON output as highlighted Lean code. Error: {indentD e}\nJSON: {json}"
    pure <| code.foldl (init := .empty) fun hl v => hl ++ v
where
  shorten (str : String) : String :=
    if str.length < 30 then str else (str.take 30).copy ++ "…"

meta def endExample (body : TSyntax `term) : DocElabM (TSyntax `term) := do
  match ioExampleCtx.getState (← getEnv) with
  | none => throwErrorAt body "Can't end example - never started"
  | some {code, leanCodeName, inputFiles, outputFiles, stdin, stdout, stderr} => do
    modifyEnv fun env =>
      ioExampleCtx.setState env none

    let some leanCode := code
      | throwErrorAt body "No code specified"

    let hlLean ← check leanCode leanCodeName.getId inputFiles outputFiles stdin stdout stderr

    `(let $leanCodeName : Highlighted := $(quote hlLean)
      $body)

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

structure Config where
  tag : Option String := none
  «show» : Bool := true

meta def Config.parse : ArgParse m Config :=
  Config.mk <$> .named `tag .string true <*> (.flag `show true)

meta instance : FromArgs Config m := ⟨Config.parse⟩

structure FileConfig extends Config where
  name : String

meta def FileConfig.parse : ArgParse m FileConfig :=
  FileConfig.mk <$> Config.parse <*> .positional `name .string

meta instance : FromArgs FileConfig m := ⟨FileConfig.parse⟩

end

end IOExample

open IOExample in
@[code_block]
meta def inputFile : CodeBlockExpanderOf FileConfig
  | opts, str => do
    saveInputFile opts.name str
    -- The quote step here is to prevent the editor from showing document AST internals when the
    -- cursor is on the code block
    if opts.show then
      exampleFileSyntax (.input opts.name) str.getVersoCodeBlock
    else
      ``(Block.concat #[])

open IOExample in
@[code_block]
meta def outputFile : CodeBlockExpanderOf FileConfig
  | opts, str => do
    saveOutputFile opts.name str
    -- The quote step here is to prevent the editor from showing document AST internals when the
    -- cursor is on the code block
    if opts.show then
      exampleFileSyntax (.output opts.name) str.getVersoCodeBlock
    else
      ``(Block.concat #[])

open IOExample in
@[code_block]
meta def stdin : CodeBlockExpanderOf Config
  | opts, str => do
    saveStdin str
    -- The quote step here is to prevent the editor from showing document AST internals when the
    -- cursor is on the code block
    if opts.show then
      exampleFileSyntax .stdin str.getVersoCodeBlock
    else
      ``(Block.concat #[])

open IOExample in
@[code_block]
meta def stdout : CodeBlockExpanderOf Config
  | opts, str => do
    saveStdout str
    -- The quote step here is to prevent the editor from showing document AST internals when the
    -- cursor is on the code block
    if opts.show then
      exampleFileSyntax .stdout str.getVersoCodeBlock
    else
      ``(Block.concat #[])

open IOExample in
@[code_block]
meta def stderr : CodeBlockExpanderOf Config
  | opts, str => do
    saveStderr str
    -- The quote step here is to prevent the editor from showing document AST internals when the
    -- cursor is on the code block
    if opts.show then
      exampleFileSyntax .stderr str.getVersoCodeBlock
    else
      ``(Block.concat #[])


open IOExample in
@[code_block]
meta def ioLean : CodeBlockExpanderOf Config
  | opts, str => do
    let x ← saveLeanCode str
    if opts.show then
      let range := Syntax.getRange? str
      let range := range.map (← getFileMap).utf8RangeToLspRange
      ``(Block.other (Block.lean $x (some $(quote (← getFileName))) $(quote range)) #[Block.code $(quote str.getVersoCodeBlock)])
    else
      ``(Block.concat #[])

open IOExample in
@[directive ioExample]
meta def ioExample : DirectiveExpanderOf Unit
 | (), blocks => do
    startExample
    let body ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.concat #[$body,*]) >>= endExample
