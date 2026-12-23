import Lake
open Lake DSL

require subverso from git "https://github.com/leanprover/subverso"@"main"
require MD4Lean from git "https://github.com/acmepjz/md4lean"@"main"
require plausible from git "https://github.com/leanprover-community/plausible"@"main"
require illuminate from git "https://github.com/leanprover/illuminate"@"main"
require Cli from git "https://github.com/leanprover/lean4-cli"@"main"

package verso where
  restoreAllArtifacts := true

@[default_target]
lean_lib VersoUtil where
  srcDir := "src/verso-util"
  roots := #[`VersoUtil]
  precompileLibrary := true

input_dir staticWeb where
  text := true
  path := "static-web"

input_dir vendorJs where
  path := "vendored-js"

/--
Where a file goes in Verso's data files, given its path components below Verso's directory. Verso's
data files are the files that it ships for its output and doesn't embed: MathJax with the data of
its fonts for HTML output, KaTeX, and the TeX fonts that don't ship with TeX Live.
-/
def versoDataPlace : List String → Option System.FilePath
  | "vendored-js" :: "mathjax" :: "mathjax" :: rest@(_ :: _) =>
    some (System.mkFilePath ("mathjax" :: rest))
  | "vendored-js" :: "mathjax" :: "licenses" :: rest@(_ :: _) =>
    some (System.mkFilePath (["mathjax", "licenses"] ++ rest))
  | "vendored-js" :: "mathjax" :: font :: "chtml.js" :: [] =>
    some (System.mkFilePath ["mathjax", "fonts", font, "chtml.js"])
  | "vendored-js" :: "mathjax" :: font :: "chtml" :: rest@(_ :: _) =>
    some (System.mkFilePath (["mathjax", "fonts", font, "chtml"] ++ rest))
  | ["static-web", "mathjax.js"] => some (System.mkFilePath ["mathjax", "verso-mathjax.js"])
  | ["vendored-js", "katex", "katex.min.css"] => some (System.mkFilePath ["katex", "katex.css"])
  | ["vendored-js", "katex", "katex.min.js"] => some (System.mkFilePath ["katex", "katex.js"])
  | "vendored-js" :: "katex" :: "fonts" :: rest@(_ :: _) =>
    some (System.mkFilePath (["katex", "fonts"] ++ rest))
  | ["static-web", "math.js"] => some (System.mkFilePath ["katex", "math.js"])
  | "vendored-fonts" :: font :: rest@(_ :: _) => some (System.mkFilePath (["fonts", font] ++ rest))
  | _ => none

/--
Copies Verso's data files to `verso-data` in Verso's own Lean library directory, next to its
`.olean` files, and yields that directory. `Verso.dataDir` finds it through the Lean search path.
-/
target versoData pkg : System.FilePath := do
  let dest := pkg.leanLibDir / "verso-data"
  let place (file : System.FilePath) : Option System.FilePath :=
    versoDataPlace (file.components.drop pkg.dir.components.length)
  let dirJob (dir : String) := do
    let job ← inputDir (pkg.dir / dir) (text := false) (place · |>.isSome)
    return job.map (sync := true) id
  let fileJob (file : System.FilePath) := do
    let job ← inputFile (pkg.dir / file) (text := true)
    return job.map (sync := true) (#[·])
  let jobs := #[← dirJob "vendored-js", ← dirJob "vendored-fonts",
    ← fileJob ("static-web" / "mathjax.js"), ← fileJob ("static-web" / "math.js")]
  (Job.collectArray jobs).mapM fun files => do
    -- The trace covers the layout too, so that a renamed input or a changed destination rebuilds.
    let layout := files.flatten.filterMap fun file =>
      (place file).map fun rel => s!"{file.components.drop pkg.dir.components.length} -> {rel}"
    addPureTrace ("\n".intercalate (layout.qsort (· < ·)).toList) "layout"
    buildUnlessUpToDate dest (← getTrace) (System.FilePath.mk (dest.toString ++ ".trace")) do
      if ← dest.pathExists then IO.FS.removeDirAll dest
      for file in files.flatten do
        if let some rel := place file then
          let out := dest / rel
          if let some dir := out.parent then IO.FS.createDirAll dir
          IO.FS.writeBinFile out (← IO.FS.readBinFile file)
    return dest

@[default_target]
lean_lib Verso where
  srcDir := "src/verso"
  roots := #[`Verso]
  needs := #[staticWeb, vendorJs, versoData]
  precompileLibrary := true


@[default_target]
lean_lib MultiVerso where
  srcDir := "src/multi-verso"
  roots := #[`MultiVerso]
  precompileLibrary := true

@[default_target]
lean_lib VersoSearch where
  srcDir := "src/verso-search"
  -- Rebuild search when JS on disk changes
  needs := #[staticWeb]
  precompileLibrary := true

@[default_target]
lean_lib VersoBlog where
  srcDir := "src/verso-blog"
  roots := #[`VersoBlog]
  precompileLibrary := true

@[default_target]
lean_lib VersoStem where
  srcDir := "src/verso-stem"
  roots := #[`VersoStem]
  precompileLibrary := true
  needs := #[staticWeb]

@[default_target]
lean_lib VersoArticle where
  srcDir := "src/verso-article"
  roots := #[`VersoArticle]
  precompileLibrary := true
  needs := #[staticWeb, vendorJs]

@[default_target]
lean_lib VersoManual where
  srcDir := "src/verso-manual"
  roots := #[`VersoManual]
  needs := #[staticWeb, vendorJs]
  precompileLibrary := true

@[default_target]
lean_lib VersoIlluminate where
  srcDir := "src/verso-illuminate"
  roots := #[`VersoIlluminate]
  precompileLibrary := true

input_file tutorialDefaultCss where
  text := true
  path := "src/verso-tutorial/default.css"

@[default_target]
lean_lib VersoTutorial where
  srcDir := "src/verso-tutorial"
  roots := #[`VersoTutorial]
  needs := #[tutorialDefaultCss]
  precompileLibrary := true

input_file ghSetupLiteratePages where
  text := true
  path := "gh-setup/verso-literate-pages.yml"

@[default_target]
lean_exe «verso» where
  root := `VersoMain
  srcDir := "src/cli"
  needs := #[ghSetupLiteratePages]
  supportInterpreter := true

@[default_target]
lean_lib VersoServe where
  roots := #[`VersoServe]
  srcDir := "src/verso-serve"
  precompileLibrary := true

@[default_target]
lean_exe «verso-serve» where
  root := `VersoServeMain
  srcDir := "src/verso-serve"

@[default_target]
lean_lib VersoLiterate where
  roots := #[`VersoLiterate]
  srcDir := "src/verso-literate"
  precompileLibrary := true

@[default_target]
lean_exe «verso-literate» where
  root := `VersoLiterateMain
  srcDir := "src/verso-literate"
  supportInterpreter := true

@[default_target]
lean_lib VersoLiterateCode where
  srcDir := "src/verso-literate-code"
  roots := #[`VersoLiterateCode]
  precompileLibrary := true

input_file «verso-html-css» where
  text := true
  path := "src/verso-html/code.css"

@[default_target]
lean_exe «verso-html» where
  root := `VersoHtmlMain
  srcDir := "src/verso-html"
  needs := #[«verso-html-css»]
  supportInterpreter := true

input_file «verso-literate-html-css» where
  text := true
  path := "src/verso-literate-html/literate.css"

input_dir literateStaticWeb where
  text := true
  path := "static-web/literate"

@[default_target]
lean_exe «verso-literate-html» where
  root := `LiterateHtmlMain
  srcDir := "src/verso-literate-html"
  needs := #[«verso-literate-html-css», literateStaticWeb]
  supportInterpreter := true

@[default_target]
lean_exe «verso-literate-plan» where
  root := `LiteratePlanMain
  srcDir := "src/verso-literate-plan"
  supportInterpreter := true

-- The generator of documents and edit scripts and a client of the language server, which the tests
-- and the reuse benchmark use.
@[default_target]
lean_lib VersoGen where
  srcDir := "src/verso-gen"
  roots := #[`VersoGen]

-- Builds the artifacts required for the imports of documents generated by the test document
-- generator. These must be built before a tool starts a language server on a generated document.
-- The tools depend on this target via `needs`. This works around a race in Lake: when several
-- entries of `needs` reach the same library, its shared library is built concurrently once per
-- entry, which can make the build fail.
target generatedDocumentImports : Unit := do
  let mut job := Job.nil
  -- The libraries and modules that generated documents import
  for name in #[`VersoGen.Genre.Test, `VersoGen.Fuzz.ValueDigest, `VersoManual] do
    if let some lib ← findLeanLib? name then
      job := job.mix (← lib.shared.fetch)
    else if let some mod ← findModule? name then
      job := job.mix (← mod.irArts.fetch)
    else
      error s!"{name} is neither a library nor a module of the workspace"
  return job

-- The reuse benchmark, which replays edit scripts in the language server and reports the server's
-- reuse. Its `record` command writes the reuse report of each edit script in `bench/reuse/corpus`
-- to `bench/reuse/expected`. It runs from the repository root.
lean_exe «verso-internal-reuse-bench» where
  srcDir := "bench/reuse"
  root := `InteractiveBench
  -- What generated documents import, so that the language servers' file workers find it built
  needs := #[generatedDocumentImports]

-- The tool that generates the reuse benchmark's edit scripts and writes their documents as Lean
-- files. Its `regenerate` command generates the corpus again and records its results, replaying
-- the scripts in the language server.
lean_exe «verso-internal-edit-scripts» where
  srcDir := "bench/reuse"
  root := `EditScripts
  -- What generated documents import, so that the language servers' file workers find it built
  needs := #[generatedDocumentImports]

-- The fuzzer, which replays generated edit scripts in the language server and checks the server's
-- reuse and its results against cold elaborations. It runs from the repository root. See the
-- README in `src/verso-fuzz` for more details.
lean_exe «verso-internal-fuzz» where
  srcDir := "src/verso-fuzz"
  root := `FuzzMain
  -- What generated documents import, so that the language servers' file workers find it built
  needs := #[generatedDocumentImports]

-- URL parser test cases from web-platform-tests, which a test module embeds when it is elaborated.
input_dir wptUrlTests where
  text := true
  path := "src/tests/data/wpt-url"

-- All test code: Errata test modules, compile-time tests, fixtures, and generators. Submodules are
-- globbed so each is built and every `@[test]` module is discoverable.
lean_lib VersoTests where
  srcDir := "src/tests"
  roots := #[`VersoTests]
  globs := #[Glob.andSubmodules `VersoTests]
  needs := #[wptUrlTests]

-- Everything below is Errata's own implementation: its library, the single-test runner and widget
-- support exe, its self-tests, the generated discovery runner, and the `lake test` driver.
namespace Errata

input_file errataRunTestWidgetJs where
  text := true
  path := "src/errata/Errata/widget/run_test_widget.js"

@[default_target]
lean_lib Errata where
  srcDir := "src/errata"
  roots := #[`Errata]
  needs := #[errataRunTestWidgetJs]

-- Runs one test in a fresh process so the widget can stream its output and kill it on cancel. The
-- widget builds it when it runs a test.
lean_exe «errata-run-one» where
  srcDir := "src/errata"
  root := `ErrataRunOne
  supportInterpreter := true

-- Tests that exercise Errata using Errata itself.
lean_lib ErrataTests where
  srcDir := "src/errata-tests"
  roots := #[`ErrataTests]

-- The directory below a package's Lake directory where the Errata driver writes the generated
-- runner sources for that package.
def errataRunnerDir : System.FilePath := defaultLakeDir / "errata-runner"

/--
The directory of a package's generated runner sources, as a library or executable configuration's
`srcDir`. Lake joins that onto the package's source directory, which keeps an absolute path as it
is, so the generated sources are found wherever a package keeps its source directory.
-/
private def errataRunnerSrcDir (pkg : Package) : System.FilePath :=
  pkg.dir / errataRunnerDir

/--
The root of a package's generated module names. Lean's search path chooses a directory by a module
name's first component, so that component carries the package's name: the generated modules of the
packages in one workspace then stay apart.
-/
private def errataGeneratedRoot (pkg : Package) : Lean.Name :=
  .mkSimple s!"ErrataGenerated_{pkg.baseName.toString (escape := false)}"

/-- The generated bridge module of a package: it gathers the module-system tests into `allTests`. -/
private def errataDiscoveredModule (pkg : Package) : Lean.Name :=
  errataGeneratedRoot pkg ++ `Discovered

/-- The generated main module of a package's test runner. -/
private def errataMainModule (pkg : Package) : Lean.Name :=
  errataGeneratedRoot pkg ++ `Main

/--
The generated bridge module of a package, as a library in said package.
-/
private def errataDiscoveredLib (pkg : Package) : LeanLib where
  -- The library is absent from the package's configuration, so Lake doesn't resolve the generated main's
  -- import of the bridge, and Lean looks for the bridge in the build directory. Lake always keeps this
  -- one module's artifacts there.
  pkg := { pkg with config.restoreAllArtifacts? := some true }
  name := `ErrataDiscovered
  config.srcDir := errataRunnerSrcDir pkg
  config.roots := #[errataDiscoveredModule pkg]

/-- The generated test runner of a package, as an executable in said package. -/
private def errataRunnerExe (pkg : Package) : LeanExe where
  pkg
  name := `«errata-runner-internal»
  config.root := errataMainModule pkg
  config.srcDir := errataRunnerSrcDir pkg
  config.supportInterpreter := true
  -- The main is a non-module file that imports module-system test modules on purpose. Packages
  -- designed for the module system don't need warnings in this case.
  config.allowNonModules := true

/--
Builds a package's Errata runner from the generated sources in its Lake directory. The runner
executable is built in the package's own build directory. Before building this facet, the runner
script must generate the source that should be built.

The bridge is built first, and its object file is linked in explicitly.
-/
package_facet errataRunner pkg : System.FilePath := withCurrPackage pkg do
  let exe := errataRunnerExe pkg
  let bridge : Module := { lib := errataDiscoveredLib pkg, name := errataDiscoveredModule pkg }
  -- Building main must not begin until the bridge's olean and object file are built.
  (← bridge.oExport.fetch).bindM fun obj => do
    (← exe.root.linkInfoExport.fetch).mapM fun info => do
      let args := exe.exeOnlyLinkArgs ++ info.args
      addPureTrace exe.exeOnlyLinkArgs "LeanExe.exeOnlyLinkArgs"
      buildLeanExeSync exe.file (info.objs.push obj) info.libs args exe.sharedLean

/-- What the Errata driver needs to know about a built module. -/
private structure ModuleInfo where
  /-- Whether the module participates in the module system. -/
  isModule : Bool
  /--
  Whether the module records any tests (including `@[test]` and those generated by `#test_msgs` and
  `#test_guard`).
  -/
  hasTests : Bool

-- The `@[noinline]` keeps the reads in this action, so they happen before the caller frees the
-- data's memory region.
@[noinline] private def readModuleInfo (data : Lean.ModuleData) : BaseIO ModuleInfo := do
  let hasEntries (ext : Lean.Name) : Bool :=
    data.entries.any fun (name, entries) => name == ext && entries.size > 0
  return {
    isModule := data.isModule
    hasTests := hasEntries `Errata.test
  }

private def moduleInfo (oleanFile : System.FilePath) : IO ModuleInfo := do
  let (data, region) ← Lean.readModuleData oleanFile
  let info ← readModuleInfo data
  unsafe region.free
  return info

/--
The modules that sit under a library's roots on disk without being among the modules the library
actually builds. Nothing imports them and no glob covers them, so they are never compiled, and any
tests they define never run. `known` is the library's module set.
-/
private def unreachableModules (lib : Lake.LeanLib) (known : Lean.NameSet) :
    IO (Array Lean.Name) := do
  let found ← IO.mkRef (#[] : Array Lean.Name)
  for root in lib.config.roots do
    try
      Lake.Glob.submodules root |>.forEachModuleIn lib.srcDir fun m => do
        unless known.contains m do found.modify (·.push m)
    catch
      -- Thrown for a root with no corresponding directory, which has no submodules to orphan.
      | .noFileOrDirectory .. => pure ()
      | e => throw e
  found.get

/-- Test modules grouped by the package that owns them, in first-seen order. -/
private abbrev PackageModules := Array (String × Array Lean.Name)

/-- The modules of every group, in order. -/
private def PackageModules.all (groups : PackageModules) : Array Lean.Name :=
  groups.flatMap (·.2)

/-- Groups modules by the package that owns them, keeping first-seen package order. -/
private def byPackage (packageOf : Lean.NameMap String) (mods : Array Lean.Name) :
    PackageModules := Id.run do
  let mut groups : PackageModules := #[]
  for m in mods do
    let pkg := (packageOf.find? m).getD ""
    match groups.findIdx? (·.1 == pkg) with
    | some i => groups := groups.modify i fun (p, ms) => (p, ms.push m)
    | none => groups := groups.push (pkg, #[m])
  return groups

/--
The definitions that gather the tests of the given modules, each labeled with its package, and
the term that joins them. Each module's tests have their own definition, named {lit}`pre` and a
number, so that no definition's elaboration grows deeper with the number of tests.
-/
private def gatherTests (groups : PackageModules) (pre : String) : String × String :=
  let mods := groups.toList.flatMap fun (pkg, mods) => mods.toList.map (pkg, ·)
  let defs := mods.zipIdx.map fun ((pkg, m), i) =>
    s!"def {pre}{i} : Array Errata.TestEntry := getAllTests% {pkg.quote} {m}\n"
  let term :=
    if mods.isEmpty then "(#[] : Array Errata.TestEntry)"
    else " ++ ".intercalate <| (List.range mods.length).map (s!"{pre}{·}")
  ("".intercalate defs, term)

/--
Generate the bridge module: `import all` the module-system test modules so their private tests
are reachable, gathering them into `allTests` through `getAllTests%`.
-/
private def discoveredSource (groups : PackageModules) : String :=
  let imports :=
    "\n".intercalate ("public import Errata" :: groups.all.toList.map (s!"import all {·}"))
  let (defs, term) := gatherTests groups "moduleTests"
  s!"module\n\n{imports}\n\n{defs}\npublic def allTests : Array Errata.TestEntry := {term}\n"

/--
The flag that marks the generated runner as started by the Errata driver (that is, the `Errata.run`
script in this file). The driver passes it as the runner's first argument, and the generated main
checks for it. This allows it to provide guidance when users invoke internal details of Errata by
accident.
-/
def errataDriverFlag : String := "--invoked-by-errata-driver"

/--
Generates the non-module main. It imports the bridge module and the non-module test modules (which a
module cannot import), then runs their combined tests. It also imports the module-system test
modules, whose tests it reaches through the bridge, so that their code is linked into the runner.

A hash of the bridge module is added because it's not part of the usual trace.

`run` and `runner` are the commands that the runner tells users to type if they invoke it by hand:
the command that runs every test, and the command that waits for runner options.
-/
private def mainSource (groups moduleGroups : PackageModules)
    (discovered : Lean.Name) (bridgeHash : Lake.Hash) (run runner : String) : String :=
  let imports := "\n".intercalate <|
    "import Errata" :: s!"import {discovered} -- source hash {bridgeHash}"
      :: (groups.all ++ moduleGroups.all).toList.map (s!"import {·}")
  let (defs, term) := gatherTests groups "nonModuleTests"
  s!"{imports}\n\n{defs}\n\
    def main (args : List String) : IO UInt32 :=\n  \
    Errata.driverMain {errataDriverFlag.quote}\n    \
    \{ run := {run.quote}, runner := {runner.quote} }\n    \
    (allTests ++ {term}) args\n"

/--
How the Errata driver (the `Errata.run` script in this file) should be invoked: the command that
runs every test, and the command that arguments follow.

When the root package's test driver is the driver, the invocation command is `lake test`, with `lake
test --` to pass arguments. Otherwise, it is `lake run Errata.run` or `lake run <pkg>/Errata.run`,
depending on whether the script name is shadowed.

`self` is the package that defines the script.
-/
private def driverInvocation (ws : Workspace) (self : Package) : LakeT IO (String × String) := do
  let scriptName := `Errata.run
  let some found := self.scripts.find? scriptName
    | throw <| .userError s!"{self.prettyName} has no script named {scriptName}"
  let isTestDriver ← do
    if ws.root.testDriver.isEmpty then pure false
    else
      try
        let (pkg, driver) ← ws.root.resolveDriver "test" ws.root.testDriver
        pure (pkg.prettyName == self.prettyName && driver.toName == scriptName)
      catch _ => pure false
  if isTestDriver then return ("lake test", "lake test --")
  let spec :=
    if (ws.findScript? scriptName).map (·.name) == some found.name then scriptName.toString
    else found.name
  return (s!"lake run {spec}", s!"lake run {spec}")

/--
Splits driver arguments at the `--test-options` marker into library names and runner passthrough
arguments. Library names precede the marker and may not look like options; everything after the
marker goes to the runner.
-/
private def splitArgs (withArgs : String) (args : List String) :
    Except String (List String × List String) :=
  let (names, rest) :=
    match args.span (· != "--test-options") with
    | (names, _ :: after) => (names, after)
    | (names, []) => (names, [])
  match names.find? (·.startsWith "-") with
  | some opt =>
    .error s!"unexpected option '{opt}': arguments before the `--test-options` marker name the \
      libraries to test. Put runner options after the marker, \
      e.g. `{withArgs} --test-options {opt}`."
  | none => .ok (names, rest)

/--
Usage information for the driver, in terms of the commands that invoke it.
-/
private def usage (run withArgs : String) : String :=
  let forms := #[
    (run, "run every test in the package"),
    (s!"{withArgs} LIBRARY...", "run the tests in the given libraries"),
    (s!"{withArgs} LIBRARY... --test-options OPTION...", "pass runner options after the marker")]
  let width := forms.foldl (fun w (form, _) => max w form.length) 0
  let formLines := forms.map fun (form, what) =>
    s!"  {form.pushn ' ' (width + 2 - form.length)}{what}"
  s!"Errata test runner\n\n\
    Usage:\n{"\n".intercalate formLines.toList}\n\n\
    Tokens before `--test-options` name libraries. A library is a bare `Library` in this package\n\
    or a `package/Library` reaching into a dependency. Everything after the marker goes to the\n\
    test runner.\n\n\
    The runner documents its own options, including how to pass options to the tests \
    themselves:\n  {withArgs} --test-options --help\n"

-- The script's name is the one `driverInvocation` looks up.
@[test_driver]
script run (args) do
  let ws ← getWorkspace
  let some self := ws.findPackageByKey? __name__
    | IO.eprintln "error: the package that defines the Errata driver is not in the workspace"
      return 1
  let (run, withArgs) ← driverInvocation ws self
  -- Answer the driver's own `--help` before discovering or building anything. A `--help` after the
  -- marker asks for the runner's options, so it goes to the runner along with the other arguments.
  if (args.takeWhile (· != "--test-options")).any (fun a => a == "--help" || a == "-h") then
    IO.println (usage run withArgs)
    return 0
  let (libNames, runnerArgs) ←
    match splitArgs withArgs args with
    | .ok result => pure result
    | .error msg =>
      IO.eprintln s!"error: {msg}"
      IO.eprintln (usage run withArgs)
      return 1
  -- `--exit-on-panic` means that the runner should be invoked with LEAN_ABORT_ON_PANIC set.  If it
  -- is not provided, then the runner should be invoked with LEAN_ABORT_ON_PANIC unset, rather than
  -- inheriting from the ambient environment, because some CI systems change the value, which can
  -- interfere.
  let exitOnPanic := runnerArgs.contains "--exit-on-panic"
  -- Search the named libraries, or every library in the package by default. A name may be a bare
  -- `Library` in this package or a `package/Library` reaching into a dependency, following Lake's
  -- target syntax.
  let candidates := ws.root.leanLibs
  let libs ←
    if libNames.isEmpty then pure candidates
    else do
      let mut chosen : Array Lake.LeanLib := #[]
      for spec in libNames do
        let lib? ←
          match spec.splitOn "/" with
          | [libName] => pure (candidates.find? (·.name == libName.toName))
          | [pkgName, libName] =>
            let pkgName := if pkgName.startsWith "@" then pkgName.drop 1 else pkgName
            let pkg? := if pkgName.isEmpty then some ws.root else ws.findPackageByName? pkgName.toName
            match pkg? with
            | some pkg => pure (pkg.findLeanLib? libName.toName)
            | none =>
              IO.eprintln s!"error: no package named '{pkgName}'"
              return 1
          | _ =>
            IO.eprintln s!"error: invalid library spec '{spec}' (expected `Library` or `package/Library`)"
            return 1
        match lib? with
        | some lib => chosen := chosen.push lib
        | none =>
          IO.eprintln s!"error: no library matches '{spec}'"
          return 1
      pure chosen
  -- Build every module in the selected libraries; their compiled `.olean` headers are authoritative
  -- as to which modules include tests.
  let (modInfos, libMods) ← runBuild do
    let mut oleanJobs : Array (Job (Lean.Name × System.FilePath)) := #[]
    let mut libMods : Array (Lake.LeanLib × Array Lean.Name) := #[]
    for lib in libs do
      let mods ← (← lib.modules.fetch).await
      libMods := libMods.push (lib, mods.map (·.name))
      for m in mods do
        -- The job's path locates the `.olean`, which is in Lake's artifact cache when that is enabled
        oleanJobs := oleanJobs.push <| (← m.olean.fetch).map (sync := true) (m.name, ·)
    pure <| (Job.collectArray oleanJobs).map (sync := true) fun infos => (infos, libMods)
  -- A test module is one whose `.olean` records a test. Module-system test modules go in the bridge
  -- module (`import all`); non-module ones can only be imported by the non-module main.
  let mut moduleMods : Array Lean.Name := #[]
  let mut nonModuleMods : Array Lean.Name := #[]
  for (moduleName, oleanFile) in modInfos do
    let info ← moduleInfo oleanFile
    if info.hasTests then
      if info.isModule then moduleMods := moduleMods.push moduleName
      else nonModuleMods := nonModuleMods.push moduleName
  -- A module that is unreachable from its library root without being transitively imported by said
  -- roots is never built, so any tests it defines are silently left out. A library is checked when
  -- it was named on the command line, since naming it declares that its tests are expected, or when
  -- its built modules include tests. That is a configuration slip rather than a test failure, so it
  -- is a warning that the runner reports alongside the results, and the run goes ahead.
  let testMods := moduleMods ++ nonModuleMods
  let mut unreachable : Array (Lake.LeanLib × Array Lean.Name) := #[]
  for (lib, mods) in libMods do
    if !libNames.isEmpty || mods.any (testMods.contains ·) then
      let known := mods.foldl (init := Lean.NameSet.empty) (·.insert ·)
      let missed ← unreachableModules lib known
      unless missed.isEmpty do unreachable := unreachable.push (lib, missed)
  let mut driverWarnings : Array String := #[]
  unless unreachable.isEmpty do
    let lines := unreachable.flatMap fun (lib, mods) => mods.map fun mod => s!"  {lib.name}: {mod}"
    driverWarnings := driverWarnings.push <|
      s!"these modules are not reachable from their library's roots, so any tests they define are \
        not discovered. Import them from a root, or widen the library's `globs` \
        (e.g. `globs := #[Glob.andSubmodules `Root]`):\n{"\n".intercalate lines.toList}"
  -- Write the generated sources below the root package. A changed selection changes the sources, so
  -- Lake's own traces rebuild what depends on them.
  let dir := ws.root.dir / errataRunnerDir
  let discovered := errataDiscoveredModule ws.root
  -- Each test is labeled with the package that owns its module.
  let mut packageOf : Lean.NameMap String := {}
  for (lib, mods) in libMods do
    for m in mods do
      packageOf := packageOf.insert m lib.pkg.prettyName
  let moduleGroups := byPackage packageOf moduleMods
  let nonModuleGroups := byPackage packageOf nonModuleMods
  let discoveredSrc := discoveredSource moduleGroups
  for (modName, src) in
      [(discovered, discoveredSrc),
       (errataMainModule ws.root,
        mainSource nonModuleGroups moduleGroups discovered
          (Lake.Hash.ofText discoveredSrc) run s!"{withArgs} --test-options")] do
    let file := Lean.modToFilePath dir modName "lean"
    if let some parent := file.parent then IO.FS.createDirAll parent
    let changed ← if ← file.pathExists then pure ((← IO.FS.readFile file) != src) else pure true
    if changed then IO.FS.writeFile file src
  -- Build and run the root package's runner.
  let exePath ← runBuild (ws.root.facet `errataRunner).fetch
  -- Each of the driver's warnings follows `--driver-warning`, which must match
  -- `Errata.driverWarningFlag`; the runner reports them alongside its own.
  let warningArgs := driverWarnings.flatMap (#["--driver-warning", ·])
  let child ← IO.Process.spawn {
    cmd := exePath.toString, args := #[errataDriverFlag] ++ warningArgs ++ runnerArgs.toArray
    env := ws.augmentedEnvVars.push ("LEAN_ABORT_ON_PANIC", if exitOnPanic then some "1" else none)
  }
  child.wait

end Errata

-- The release notes compute the version under development from this file while they elaborate,
-- so its contents are an input to the library.
input_file leanToolchain where
  text := true
  path := "lean-toolchain"

lean_lib UsersGuide where
  srcDir := "doc"
  leanOptions := #[⟨`weak.linter.verso.manual.headerTags, true⟩]
  needs := #[leanToolchain]

-- A demo site that shows how to generate websites with Verso.
lean_lib DemoSite where
  srcDir := "test-projects/website"
  roots := #[`DemoSite]

-- An example of a textbook project built in Verso.
lean_lib DemoTextbook where
  srcDir := "test-projects/textbook"
  roots := #[`DemoTextbook]

-- An example of a package documentation project built in Verso.
lean_lib PackageManual where
  srcDir := "test-projects/package-manual"
  roots := #[`PackageManual]

-- An example of a minimal nontrivial custom genre.
lean_lib SimplePage where
  srcDir := "test-projects/custom-genre"
  roots := #[`SimplePage]

-- An example of a paper written in the article genre.
lean_lib ArticleExample where
  srcDir := "test-projects/article"
  roots := #[`ArticleExample]

lean_lib TutorialExample where
  srcDir := "test-projects/tutorial-test"

/-- `lake run versoMain File.lean ARGS...` is shorthand for `lake lean File.lean -- --run File.lean ARGS...`.
This uses the IR interpreter to evaluate the `main` function in `File.lean`. -/
script versoMain (args) do
  let file :: rest := args
    | IO.eprintln "usage: lake run versoMain FILE.lean [ARGS...]"
      return 1
  (← getWorkspace).evalLeanFile file (#["--run", file] ++ rest.toArray)

/--
A dictionary of technical terms used in the Verso source code.

This is an internal tool used while developing Verso to make sure our terminology and APIs don't
become inconsistent.

Use `lake run Verso.Internal.dictionary COMMAND ARGS...` to query and maintain the dictionary, which
is stored in `dictionary.jsonl` at the project root.

Use `lake run Verso.Internal.dictionary --help` for an explanation of the commands and workflow.

Use the `--file` option on the command line to select another dictionary file.
-/
script Verso.Internal.dictionary (args) do
  let ws ← getWorkspace
  let tool := ws.root.dir / "scripts" / "dictionary.lean"
  let file := ws.root.dir / "dictionary.jsonl"
  ws.evalLeanFile tool (#["--run", tool.toString, "--file", file.toString] ++ args.toArray)

private def leanOptionArgs (m : Module) : Array String := Id.run do
  let opts := Module.leanOptions m
  let vals := Lean.LeanOptions.values opts
  let mut args : Array String := #[]
  for (name, val) in vals.toList do
    let valStr :=
      match val with
      | .ofString s => s
      | .ofBool b => toString b
      | .ofNat n => toString n
    args := args.push s!"-D{name}={valStr}"
  return args

module_facet literate mod : System.FilePath := do
  let ws ← getWorkspace

  let exeJob ← «verso-literate».fetch
  -- If a `needs` target fails to generate the source, stop before `transImports` tries to read it.
  discard (← mod.lib.extraDep.fetch).await
  let modJob ← mod.elabArts.fetch
  -- Batch elaboration can omit server docstrings and the IR of private transitive imports.
  -- Conservatively trace all import artifacts, including those two.
  let transImports ← (← mod.transImports.fetch).await
  let importsJob := Job.mixArray (← transImports.mapM (·.importAllArts.fetch))

  let buildDir := ws.root.buildDir
  let litFile := mod.filePath (buildDir / "literate") "json"
  -- The setup locates the module's imports, which are in Lake's artifact cache when that is enabled
  let setupFile := mod.filePath (buildDir / "literate-setup") "json"

  let optArgs := leanOptionArgs mod

  exeJob.bindM fun exeFile =>
    (modJob.mix importsJob).mapM fun _ => do
      addLeanTrace
      addTrace (← computeTrace exeFile)
      addPureTrace (toString optArgs) "leanOptions"
      buildFileUnlessUpToDate' (text := true) litFile do
        -- Match verso-literate's `.server` import level for module-system files.
        -- Lake's setup-file job has no reliable trace, so run it only on a cache miss.
        let header ← (← mod.header.fetch).await
        let setup ← (← setupServerModule mod.relLeanFile.toString
          (← resolvePath mod.leanFile) (some header)).await
        IO.FS.createDirAll (setupFile.parent.getD buildDir)
        IO.FS.writeFile setupFile (Lean.toJson setup).compress
        proc {
          cmd := exeFile.toString
          args := #[mod.name.toString, litFile.toString, "--setup", setupFile.toString] ++ optArgs
          env := ← getAugmentedEnv
        }
      pure litFile

library_facet literate lib : Array System.FilePath := do
  let mods ← (← lib.modules.fetch).await
  let lits ← mods.mapM fun x =>
    x.facet `literate |>.fetch
  pure <| Job.collectArray lits


package_facet literate pkg : Array System.FilePath := do
  let libs := Job.collectArray (← pkg.leanLibs.mapM (·.facet `literate |>.fetch))
  let exes := Job.collectArray (← pkg.leanExes.mapM (·.toLeanLib.facet `literate |>.fetch))
  return libs.zipWith (·.flatten ++ ·.flatten) exes

section
variable [Monad m]
variable [MonadWorkspace m] [MonadLog m]
variable [MonadLiftT BaseIO m] [MonadLiftT IO m]

def checkDeployActions (pkg : Package) : m Unit := do
  let ws ← getWorkspace
  -- This is the build directory of the current root package (that is, the one t
  let buildDir := pkg.buildDir
  -- Check GitHub Pages workflow staleness
  let workflowFile : System.FilePath :=
    pkg.dir / ".github" / "workflows" / "verso-literate-pages.yml"
  let sentinelFile : System.FilePath := buildDir / ".literate-pages-prompted"
  let normalizeNl := fun (s : String) =>
    "\n".intercalate (s.splitOn "\n" |>.map fun (l : String) => l.trimAsciiEnd.copy)

  let some versoPkg ← pure (ws.findPackageByName? `verso)
    | Lake.logError "Verso was not found in the workspace"; return

  let ghPagesSetupFile : System.FilePath :=
    versoPkg.dir / "gh-setup" / "verso-literate-pages.yml"
  let ghPagesSetupContent ← IO.FS.readFile ghPagesSetupFile

  -- If the user already has the workflow file that we are producing, check for
  -- stale content
  if ← workflowFile.pathExists then
    let existingContent ← IO.FS.readFile workflowFile
    unless normalizeNl existingContent == normalizeNl ghPagesSetupContent do
      Lake.logWarning <|
        s!"{workflowFile} is outdated. Run `lake exe verso setup-literate` to update it."
    return

  -- If the workflow file doesn't exist, then check whether we've already told the user how to set
  -- it up. If not, tell them.
  unless ← sentinelFile.pathExists do
    Lake.logInfo "Run `lake exe verso setup-literate` to set up GitHub Pages deployment."
    IO.FS.writeFile sentinelFile ""
end

package_facet literateHtml pkg : System.FilePath := do
  let buildDir := pkg.buildDir
  let htmlDir := buildDir / "literate-html"
  let planFile := buildDir / "literate-plan"
  let moduleListFile := buildDir / "literate-modules"
  let moduleMapFile := buildDir / "literate-module-map"
  let tomlFile := pkg.dir / "literate.toml"

  -- Step 1: Collect all modules from libraries and executables
  let allModules ← pkg.leanLibs.foldlM (init := #[]) fun acc lib => do
    let mods ← (← lib.modules.fetch).await
    return acc ++ mods.map fun m => (lib.name, m, lib.srcDir)
  let allModules ← pkg.leanExes.foldlM (init := allModules) fun acc exe => do
    let lib := exe.toLeanLib
    let mods ← (← lib.modules.fetch).await
    return acc ++ mods.map fun m => (lib.name, m, lib.srcDir)

  let moduleListContent :=
    "\n".intercalate (allModules.map fun (libName, mod, _) => s!"{libName}\t{mod.name}").toList ++ "\n"

  let planExeJob ← «verso-literate-plan».fetch
  let htmlExeJob ← «verso-literate-html».fetch

  planExeJob.bindM fun planExeFile => do
    if ← tomlFile.pathExists then
      addTrace (← computeTrace tomlFile)
    else
      addPureTrace "No literate TOML config file"
    addPureTrace moduleListContent

    buildFileUnlessUpToDate' moduleListFile do
      IO.FS.createDirAll buildDir
      IO.FS.writeFile moduleListFile moduleListContent

    -- Re-add TOML trace (buildFileUnlessUpToDate' resets trace to output file hash)
    if ← tomlFile.pathExists then
      addTrace (← computeTrace tomlFile)
    addPureTrace moduleListContent

    buildFileUnlessUpToDate' planFile do
      let planArgs := #[moduleListFile.toString, planFile.toString] ++
        (if ← tomlFile.pathExists then #[tomlFile.toString] else #[])
      proc {
        cmd := planExeFile.toString
        args := planArgs
        env := ← getAugmentedEnv
      }

    -- Step 2: Read plan, fetch literate JSON for planned modules only
    let planContents ← IO.FS.readFile planFile
    let plannedNames := planContents.splitOn "\n"
      |>.filter (!·.isEmpty)
      |>.map String.toName

    let litJobs ← plannedNames.filterMapM fun name => do
      match allModules.find? fun (_, mod, _) => mod.name == name with
      | some (_, mod, srcDir) =>
        let job ← mod.facet `literate |>.fetch
        pure (some (name, job, srcDir))
      | none => pure none

    (Job.collectArray (litJobs.map (·.2.1) |>.toArray)).bindM fun litFiles => do
      -- Build module→JSON mapping (litFiles[i] corresponds to litJobs[i])
      let mappingContent := "\n".intercalate
        (litJobs.zip litFiles.toList |>.map fun ((name, _, srcDir), jsonPath) =>
          s!"{name}\t{jsonPath}\t{srcDir}") ++ "\n"
      addPureTrace mappingContent

      buildFileUnlessUpToDate' (text := true) moduleMapFile do
        IO.FS.writeFile moduleMapFile mappingContent

      -- Step 3: Run HTML generator with module map
      htmlExeJob.mapM fun htmlExeFile => do
        -- Re-add traces that were reset by buildFileUnlessUpToDate'
        for jsonPath in litFiles do
          addTrace (← computeTrace jsonPath)
        if ← tomlFile.pathExists then
          addTrace (← computeTrace tomlFile)
        buildUnlessUpToDate htmlDir (← getTrace) (htmlDir.addExtension "trace") do
          IO.FS.createDirAll htmlDir
          let mut htmlArgs := #[htmlDir.toString, moduleMapFile.toString]
          if ← tomlFile.pathExists then
            htmlArgs := htmlArgs.push tomlFile.toString
          proc {
            cmd := htmlExeFile.toString
            args := htmlArgs
            env := ← getAugmentedEnv
          }

        checkDeployActions pkg

        pure htmlDir
