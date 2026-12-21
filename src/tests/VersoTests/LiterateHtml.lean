/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import VersoLiterate
import VersoLiterateCode
import Errata

set_option maxRecDepth 1024

namespace VersoTests.LiterateHtml

open Errata

private def cleanDir (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then
    IO.FS.removeDirAll dir
  IO.FS.createDirAll dir

/-- Runs a Lake executable via `lake exe`. Throws on non-zero exit. -/
private def runLakeExe (name : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["--quiet", "exe", name] ++ args
    stdout := .null
    stderr := .inherit
  }
  let exitCode ← child.wait
  if exitCode != 0 then
    throw <| IO.userError s!"{name} failed with exit code {exitCode}"

/--
Generates a module-map file from a JSON directory.
Each .json file at `<jsonDir>/<A>/<B>.json` produces a line `A.B\t<path>[\t<srcDir>]`.
If `sourceDir` is provided, it is appended as a third tab-separated column.
-/
private def generateModuleMap (jsonDir mapFile : System.FilePath)
    (sourceDir : Option System.FilePath := none) : IO Unit := do
  let mut lines : Array String := #[]
  let mut todo := [(jsonDir, "")]
  let srcSuffix := match sourceDir with
    | some s => s!"\t{s}"
    | none => ""
  repeat
    match todo with
    | [] => break
    | (dir, pfx) :: rest =>
      todo := rest
      for entry in ← dir.readDir do
        if ← entry.path.isDir then
          let component := entry.fileName
          let newPfx := if pfx.isEmpty then component else s!"{pfx}.{component}"
          todo := (entry.path, newPfx) :: todo
        else if entry.path.extension == some "json" then
          let stem := entry.path.fileStem.getD ""
          let modName := if pfx.isEmpty then stem else s!"{pfx}.{stem}"
          lines := lines.push s!"{modName}\t{entry.path}{srcSuffix}"
  IO.FS.writeFile mapFile ("\n".intercalate lines.toList ++ "\n")

/-- Runs verso-literate-html with a module-map generated from a JSON directory. -/
private def runLiterateHtml (jsonDir htmlDir : System.FilePath)
    (planFile configFile : Option System.FilePath := none)
    (sourceDir : Option System.FilePath := none) : IO Unit := do
  -- If plan file is provided, filter the module map to only planned modules
  let mapFile := htmlDir.addExtension "module-map"
  if let some pf := planFile then
    -- Generate full map, then filter by plan
    let fullMapFile := htmlDir.addExtension "full-module-map"
    generateModuleMap jsonDir fullMapFile sourceDir
    let fullContents ← IO.FS.readFile fullMapFile
    let planContents ← IO.FS.readFile pf
    let planNames := planContents.splitOn "\n" |>.filter (!·.isEmpty)
    let filteredLines := fullContents.splitOn "\n" |>.filter fun line =>
      if line.isEmpty then false
      else match line.splitOn "\t" with
        | name :: _ :: _ => planNames.contains name
        | _ => false
    IO.FS.writeFile mapFile ("\n".intercalate filteredLines ++ "\n")
  else
    generateModuleMap jsonDir mapFile sourceDir
  let mut args := #[htmlDir.toString, mapFile.toString]
  if let some cf := configFile then
    args := args.push cf.toString
  runLakeExe "verso-literate-html" args

/-- Runs verso-literate-plan to produce a plan file. -/
private def runLiteratePlan (moduleListFile planFile : System.FilePath) (tomlFile : Option System.FilePath := none) : IO Unit := do
  let mut args := #[moduleListFile.toString, planFile.toString]
  if let some tf := tomlFile then
    args := args ++ #[tf.toString]
  runLakeExe "verso-literate-plan" args

/-- Runs a Lake executable capturing stdout and stderr, returning (exitCode, stdout, stderr). -/
private def runLakeExeCapture (name : String) (args : Array String) : IO (UInt32 × String × String) := do
  let result ← IO.Process.output {
    cmd := "lake"
    args := #["--quiet", "exe", name] ++ args
  }
  return (result.exitCode, result.stdout, result.stderr)

/-- Runs verso-literate-plan capturing output, returning (exitCode, stdout, stderr). -/
private def runLiteratePlanCapture (moduleListFile planFile : System.FilePath) (tomlFile : Option System.FilePath := none) : IO (UInt32 × String × String) := do
  let mut args := #[moduleListFile.toString, planFile.toString]
  if let some tf := tomlFile then
    args := args ++ #[tf.toString]
  runLakeExeCapture "verso-literate-plan" args

/-- Runs verso-literate-html capturing output, returning (exitCode, stdout, stderr). -/
private def runLiterateHtmlCapture (jsonDir htmlDir : System.FilePath)
    (planFile configFile : Option System.FilePath := none)
    (sourceDir : Option System.FilePath := none) : IO (UInt32 × String × String) := do
  let mapFile := htmlDir.addExtension "module-map"
  if let some pf := planFile then
    let fullMapFile := htmlDir.addExtension "full-module-map"
    generateModuleMap jsonDir fullMapFile sourceDir
    let fullContents ← IO.FS.readFile fullMapFile
    let planContents ← IO.FS.readFile pf
    let planNames := planContents.splitOn "\n" |>.filter (!·.isEmpty)
    let filteredLines := fullContents.splitOn "\n" |>.filter fun line =>
      if line.isEmpty then false
      else match line.splitOn "\t" with
        | name :: _ :: _ => planNames.contains name
        | _ => false
    IO.FS.writeFile mapFile ("\n".intercalate filteredLines ++ "\n")
  else
    generateModuleMap jsonDir mapFile sourceDir
  let mut args := #[htmlDir.toString, mapFile.toString]
  if let some cf := configFile then
    args := args.push cf.toString
  runLakeExeCapture "verso-literate-html" args

/-- Shared test data: pre-built JSON directory and module list file. -/
structure TestData where
  jsonDir : System.FilePath
  modules : Array String
  moduleListFile : System.FilePath

/--
Runs a test in an independent temporary directory. The callback receives
the shared JSON dir, a fresh HTML output dir, and paths for plan/toml files.
-/
private def withTestDir (data : TestData)
    (test : System.FilePath → System.FilePath → System.FilePath → System.FilePath → Test) : Test :=
  IO.FS.withTempDir fun tmpDir => do
    let htmlDir := tmpDir / "html"
    let planFile := tmpDir / "plan"
    let tomlFile := tmpDir / "literate.toml"
    IO.FS.createDirAll htmlDir
    test data.jsonDir htmlDir planFile tomlFile

-- ===== Individual tests =====

/-- All modules produce HTML files with expected structure, navigation, and content. -/
private def testDefaultBehavior (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let expectedFiles := #[
    htmlDir / "LitConfig" / "index.html",
    htmlDir / "LitConfig" / "Core" / "index.html",
    htmlDir / "LitConfig" / "Core" / "Basic" / "index.html",
    htmlDir / "LitConfig" / "NoDocstrings" / "index.html",
    htmlDir / "index.html"
  ]
  for f in expectedFiles do
    unless ← f.pathExists do
      fail s!"Expected HTML file not found: {f}"

  let landingHtml ← IO.FS.readFile (htmlDir / "index.html")
  assertContains "LitConfig" landingHtml
    "Landing page does not contain 'LitConfig'"

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "<title>LitConfig</title>" litConfigHtml
    "LitConfig page title is not 'LitConfig'"
  assertContains "A Test Module" litConfigHtml
    "LitConfig page does not contain module docstring content 'A Test Module'"
  assertContains "code-box" litConfigHtml
    "LitConfig page does not contain any code boxes"
  assertContains "module-tree" litConfigHtml
    "LitConfig page does not contain module tree navigation"
  assertContains "breadcrumbs" litConfigHtml
    "LitConfig page does not contain breadcrumbs"

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertContains "Core Module" coreHtml
    "Core page does not contain module docstring content 'Core Module'"

  let noDocHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "NoDocstrings" / "index.html")
  assertContains "code-box" noDocHtml
    "NoDocstrings page does not contain code boxes"

/-- The `{kw}` docstring role renders keyword atoms in the HTML output. -/
private def testKeywordRole (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  -- The module docstring contains {kw}`where`, which should render as a keyword-highlighted token
  assertContains "where" coreHtml
    "Core page does not contain keyword 'where' from {kw} role"
  assertContains "keyword" coreHtml
    "Core page does not contain 'keyword' CSS class for {kw} role"

/--
Per-module JSON path used by the tests. The literate facet writes
`jsonDir/A/B/.../<leaf>.json` mirroring the module name.
-/
private def jsonPath (jsonDir : System.FilePath) (mod : String) : System.FilePath :=
  mod.splitOn "." |>.foldl (init := jsonDir) (· / ·) |>.withExtension "json"

/--
Ensures that the HTML rendering pass accepts every built-in docstring extension (that is, they all
have handlers), and that the tactic and conv handlers attach the syntax kind's docstring for
hovers.
-/
private def testAllBuiltinDocRoles (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let builtinsHtml := htmlDir / "LitConfig" / "Builtins" / "index.html"
  unless ← builtinsHtml.pathExists do
    fail s!"Expected Builtins HTML page at {builtinsHtml}"
  let jsonContent ← IO.FS.readFile (jsonPath jsonDir "LitConfig.Builtins")
  assertContains "\"content\":\"rfl\",\"kind\":{\"keyword\":{\"docs\":\"" jsonContent
    "Builtins JSON has no docs on the `rfl` keyword token. \
      The tactic handler did not attach the syntax kind's docstring."
  assertContains "\"content\":\"lhs\",\"kind\":{\"keyword\":{\"docs\":\"" jsonContent
    "Builtins JSON has no docs on the `lhs` keyword token. \
      The conv handler did not attach the syntax kind's docstring."
  assertContains "{\"content\":\"funext\",\"kind\":{\"keyword\":{\"docs\":\"" jsonContent
    "Builtins JSON has no docs on the `funext` keyword token. \
      The kw handler did not attach the syntax kind's docstring."

/--
Checks that user-registered `@[inline_to_literate]` and `@[block_to_literate]` handlers shadow the
built-ins.
-/
private def testCustomLiterateHandlers (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let jsonFile := jsonPath jsonDir "LitConfig.UserExt"
  unless ← jsonFile.pathExists do
    fail s!"Expected JSON for LitConfig.UserExt at {jsonFile}"
  let jsonContent ← IO.FS.readFile jsonFile
  assertContains "USER-CONST-MARKER" jsonContent
    "UserExt JSON missing USER-CONST-MARKER: `@[inline_to_literate]` handler did not run"
  assertContains "USER-LEANBLOCK-MARKER" jsonContent
    "UserExt JSON missing USER-LEANBLOCK-MARKER: `@[block_to_literate]` handler did not run"

  let html ← IO.FS.readFile (htmlDir / "LitConfig" / "UserExt" / "index.html")
  assertContains "looks like you're defining a const" html
    "UserExt HTML missing the inline replacement text. The user handler's children weren't rendered."
  assertContains "Replacement For A Lean Block" html
    "UserExt HTML missing the block replacement text. The user handler's children weren't rendered."
  assertNotContains "trivial" html
    "UserExt HTML contains 'trivial'. The built-in lean code-block handler ran instead of the user handler."

/--
Checks that messages produced by code blocks in docstrings are attached to the rendered code block
rather than to the command that carries the docstring.

{lit}`LitConfig.Builtins.codeBlockDemos` has a docstring whose `lean` code block runs
{lit}`#eval 1 + 1`. The resulting info message is logged at the code's position inside the doc
comment. The literate pipeline re-attaches it to the rendered code block, so the JSON contains
exactly one message span, and that span wraps the {lit}`#eval` token.
-/
private def testDocstringCodeBlockMessages (data : TestData) : Test := do
  let jsonFile := jsonPath data.jsonDir "LitConfig.Builtins"
  unless ← jsonFile.pathExists do
    fail s!"Expected JSON for LitConfig.Builtins at {jsonFile}"
  let jsonContent ← IO.FS.readFile jsonFile
  assertContains "\"span\":{\"content\":{\"token\":{\"tok\":{\"content\":\"#eval\"" jsonContent
    "Builtins JSON has no message span on the docstring's `#eval`. \
      Messages from docstring code blocks were not re-attached to the rendered code."
  let spanCount := (jsonContent.splitOn "\"span\":").length - 1
  unless spanCount == 1 do
    fail s!"Expected exactly one message span in Builtins JSON, got {spanCount}. \
      A message from a docstring code block may have been attached to the surrounding command."

/--
When a docstring contains an extension that has no handler, the conversion logs a warning and emits
the fallback content instead of aborting the build.

`LitConfig.UserExt` defines a `@[doc_role]` whose payload type is unhandled. The resulting document
node has the marker text `"THIS IS THE FALLBACK"` as a fallback. Building the `:literateHtml` Lake
facet exercises both the conversion fallback (which logs the warning) and the HTML rendering path
(which recurses into the children); this test then searches the build output for the warning and the
generated HTML for the marker text.
-/
private def testUnknownExtensionFallback : Test := do
  let result ← IO.Process.output {
    cmd := "lake"
    args := #["build", ":literateHtml"]
    cwd := "test-projects/literate-config"
  }
  if result.exitCode != 0 then
    fail s!"lake build :literateHtml failed (exit {result.exitCode}):\nstdout: {result.stdout}\nstderr: {result.stderr}"
  assertContains "No inline handler for LitConfig.UserExt.FallbackPayload" result.stdout
    s!"Expected warning about unhandled extension in build output, got stdout: {result.stdout}\nstderr: {result.stderr}"
  let htmlFile : System.FilePath :=
    "test-projects/literate-config" / ".lake" / "build" / "literate-html"
      / "LitConfig" / "UserExt" / "index.html"
  unless ← htmlFile.pathExists do
    fail s!"Expected HTML page at {htmlFile}"
  let html ← IO.FS.readFile htmlFile
  assertContains "THIS IS THE FALLBACK" html
    "HTML missing 'THIS IS THE FALLBACK' marker. The conversion's fallback children were not rendered."

/--
The doc comment on a `#guard_msgs` command is not documentation. Instead, it is a specification of
the expected messages from the wrapped command. It must not be attributed to the declaration in that
command as a second docstring. It stays in the code as written, so its Markdown isn't rendered.
-/
private def testGuardMsgsDocstring (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let html ← IO.FS.readFile (htmlDir / "LitConfig" / "GuardMsgs" / "index.html")
  let docstring := "A theorem whose proof is left open."
  let occurrences := (html.splitOn docstring).length - 1
  assertTrue (occurrences == 1)
    s!"Expected the docstring of `guarded` once in the HTML, found it {occurrences} times. \
      The expected-messages comment of `#guard_msgs` was attributed to `guarded` as a docstring."
  let expected := "/-- warning: declaration uses `sorry` -/"
  let expectedCount := (html.splitOn expected).length - 1
  assertTrue (expectedCount == 2)
    s!"Expected both expected-messages comments of `#guard_msgs` in the HTML's code as written, \
      including the one that a comment follows, found {expectedCount}."

/--
Declarations with dotted names (`structure A.B.C`) keep their own docstrings, as do their fields and
constructors.

Each docstring appears once. The code that follows it (up to the next docstring) contains the
declaration that the docstring is for. The docstrings of the declarations use Verso roles, which
remain as source text when a docstring isn't associated with its declaration.
-/
private def testDottedNameDocstrings (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let html ← IO.FS.readFile (htmlDir / "LitConfig" / "DottedNames" / "index.html")
  assertNotContains "{name}" html
    "A docstring with a Verso role is rendered from its source text."
  for (docstring, decl) in [
      ("A point whose name has a namespace prefix.", "Dotted.Geometry.Point"),
      ("The horizontal coordinate of the point.", "Dotted.Geometry.Point.x"),
      ("The vertical coordinate of the point.", "Dotted.Geometry.Point.y"),
      ("A class whose name has a namespace prefix.", "Dotted.Algebra.IsReflexive"),
      ("Every element is equal to itself.", "Dotted.Algebra.IsReflexive.refl"),
      ("A structure whose first field has no docstring.", "Dotted.Geometry.Segment"),
      ("Builds a segment from its endpoints.", "Dotted.Geometry.Segment.mk"),
      ("The end of the segment.", "Dotted.Geometry.Segment.stop"),
      ("An inductive type whose name has a namespace prefix.", "Dotted.Color"),
      ("The color red.", "Dotted.Color.red"),
      ("The color green.", "Dotted.Color.green"),
      ("A class inductive whose name has a namespace prefix.", "Dotted.Algebra.Decision"),
      ("The proposition is false.", "Dotted.Algebra.Decision.no"),
      ("The proposition is true.", "Dotted.Algebra.Decision.yes"),
      ("A structure with a dotted name inside a namespace.", "Dotted.Inner.Pair"),
      ("The first component of the pair.", "Dotted.Inner.Pair.fst")] do
    match html.splitOn docstring with
    | [_, after] =>
      let code := after.splitOn "class=\"verso-text" |>.head!
      let anchor := "___".intercalate (decl.splitOn ".")
      assertContains s!"id=\"{anchor}\"" code
        s!"The docstring \"{docstring}\" is not followed by the declaration of `{decl}`."
    | parts =>
      fail s!"Expected the docstring \"{docstring}\" once in the HTML, found it {parts.length - 1} times."

/--
A declaration keeps its docstring when one of its attributes defines a further constant, and a doc
comment inside an attribute belongs to the constant defined there, including in nested attributes.

Each docstring appears once in the HTML.
-/
private def testAttrDocstrings (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let json ← IO.FS.readFile (jsonDir / "LitConfig" / "Core" / "AttrDocstrings.json")
  let html ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "AttrDocstrings" / "index.html")
  for (decl, docstring) in [
      ("first", "The docstring of the first declaration."),
      ("second", "The docstring of the second declaration."),
      ("secondAlias", "The docstring of the constant defined in the second attribute."),
      ("third", "The docstring of the third declaration."),
      ("thirdOuter", "The docstring of the outer constant."),
      ("thirdInner", "The docstring of the inner constant.")] do
    assertContains s!"\"AttrDocstrings.{decl}\",\{\"blocks\":[\{\"p\":[\{\"normal\":\"{docstring}\"" json
      s!"The docstring \"{docstring}\" is not associated with `AttrDocstrings.{decl}`."
    let occurrences := (html.splitOn docstring).length - 1
    assertTrue (occurrences == 1)
      s!"Expected the docstring \"{docstring}\" once in the HTML, found it {occurrences} times."

/-- Excluded modules produce no HTML output and are absent from the navbar. -/
private def testExclude (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig.NoDocstrings\"]\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  if ← (htmlDir / "LitConfig" / "NoDocstrings" / "index.html").pathExists then
    fail "Excluded module LitConfig.NoDocstrings should not have HTML output"
  unless ← (htmlDir / "LitConfig" / "index.html").pathExists do
    fail "LitConfig should still have HTML output after exclude"
  unless ← (htmlDir / "LitConfig" / "Core" / "index.html").pathExists do
    fail "LitConfig.Core should still have HTML output after exclude"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  assertNotContains "NoDocstrings" navbarSection
    "Navbar should not contain excluded module 'NoDocstrings'"

/-- The `order` config controls the ordering of modules in the navbar. -/
private def testNavbarOrder (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "order = [\"LitConfig.NoDocstrings\", \"LitConfig.Core\"]\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  let noDocPos := navbarSection.splitOn "NoDocstrings" |>.head! |>.length
  let corePos := navbarSection.splitOn ">Core<" |>.head! |>.length
  unless noDocPos < corePos do
    fail s!"NoDocstrings (pos {noDocPos}) should appear before Core (pos {corePos}) in navbar"

/-- A configured landing page module's content replaces the default table of contents. -/
private def testLandingPage (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "landing_page = \"LitConfig.Core\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  let landingHtml ← IO.FS.readFile (htmlDir / "index.html")
  assertContains "Core Module" landingHtml
    "Landing page should contain 'Core Module' content from the configured landing module"
  unless ← (htmlDir / "LitConfig" / "Core" / "index.html").pathExists do
    fail "Core module should still exist at its normal location"

/-- HTML generation fails when landing_page names a module not in the loaded module tree. -/
private def testHtmlLandingPageNotFound (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  -- Use a landing_page that won't be in the module tree.
  -- Write a plan that includes only the real modules (so planning succeeds),
  -- but the TOML references a module that doesn't exist.
  IO.FS.writeFile tomlFile "landing_page = \"NonExistent.Module\"\n"
  runLiteratePlan data.moduleListFile planFile none
  let (exitCode, _, stderr) ← runLiterateHtmlCapture jsonDir htmlDir (some planFile) (some tomlFile)
  if exitCode == 0 then
    fail "HTML landing_page not found: should have failed with non-zero exit code"
  assertContains "not found" stderr
    "HTML landing_page not found: stderr should mention 'not found'"

/-- Excluding a parent module also removes all its children from the output. -/
private def testRecursiveExclusion (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig.Core\"]\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  if ← (htmlDir / "LitConfig" / "Core" / "index.html").pathExists then
    fail "Excluded module LitConfig.Core should not have HTML output"
  if ← (htmlDir / "LitConfig" / "Core" / "Basic" / "index.html").pathExists then
    fail "Child of excluded module LitConfig.Core.Basic should not have HTML output"
  unless ← (htmlDir / "LitConfig" / "index.html").pathExists do
    fail "LitConfig should still have HTML output after excluding Core"
  unless ← (htmlDir / "LitConfig" / "NoDocstrings" / "index.html").pathExists do
    fail "LitConfig.NoDocstrings should still have HTML output after excluding Core"

/-- The `order_children` config controls the ordering of children under a specific parent. -/
private def testOrderChildren (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "[order_children]\n\"LitConfig\" = [\"LitConfig.NoDocstrings\", \"LitConfig.Core\"]\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  let noDocPos := navbarSection.splitOn "NoDocstrings" |>.head! |>.length
  let corePos := navbarSection.splitOn ">Core<" |>.head! |>.length
  unless noDocPos < corePos do
    fail s!"order_children: NoDocstrings (pos {noDocPos}) should appear before Core (pos {corePos}) in navbar"

/-- A non-empty `xref.json` cross-reference file is generated in the output. -/
private def testXrefJsonGenerated (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  unless ← (htmlDir / "xref.json").pathExists do
    fail "xref.json was not generated"
  let xrefContent ← IO.FS.readFile (htmlDir / "xref.json")
  unless xrefContent.trimAscii.toString.length > 2 do
    fail "xref.json is empty or trivial"

/-- The plan file lists all modules by default and respects exclusions. -/
private def testPlanFileContent (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  -- No config: plan should contain all modules
  runLiteratePlan data.moduleListFile planFile
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  for mod in data.modules do
    unless planModules.contains mod do
      fail s!"Plan file should contain module '{mod}' but doesn't"
  -- With exclusion: excluded modules should be absent from plan
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig.Core\"]\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  if planModules.contains "LitConfig.Core" then
    fail "Plan file should not contain excluded module 'LitConfig.Core'"
  if planModules.contains "LitConfig.Core.Basic" then
    fail "Plan file should not contain child of excluded module 'LitConfig.Core.Basic'"
  unless planModules.contains "LitConfig" do
    fail "Plan file should still contain 'LitConfig' after excluding Core"

/-- Target filtering restricts the plan to only the specified module and its children. -/
private def testTargetsFiltering (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "[[targets]]\nmodule = \"LitConfig.Core\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  unless planModules.contains "LitConfig.Core" do
    fail "Plan with target LitConfig.Core should contain LitConfig.Core"
  unless planModules.contains "LitConfig.Core.Basic" do
    fail "Plan with target LitConfig.Core should contain child LitConfig.Core.Basic"
  if planModules.contains "LitConfig.NoDocstrings" then
    fail "Plan with target LitConfig.Core should not contain LitConfig.NoDocstrings"

/-- Library-level target filtering includes all modules belonging to that library. -/
private def testTargetsLibrary (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "[[targets]]\nlibrary = \"LitConfig\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  -- All modules in the LitConfig library should be included
  unless planModules.contains "LitConfig" do
    fail "Library target should include LitConfig"
  unless planModules.contains "LitConfig.Core" do
    fail "Library target should include LitConfig.Core"
  unless planModules.contains "LitConfig.Core.Basic" do
    fail "Library target should include LitConfig.Core.Basic"
  unless planModules.contains "LitConfig.NoDocstrings" do
    fail "Library target should include LitConfig.NoDocstrings"

/-- Library-level target filtering with a non-matching library produces an empty set. -/
private def testTargetsLibraryNonexistent (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "[[targets]]\nlibrary = \"NonexistentLib\"\n"
  let (exitCode, _, _) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  unless exitCode != 0 do
    fail "Library target with nonexistent library should fail"

/-- Combined library + module target filters to modules that match both constraints. -/
private def testTargetsLibraryAndModule (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "[[targets]]\nlibrary = \"LitConfig\"\nmodule = \"LitConfig.Core\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  unless planModules.contains "LitConfig.Core" do
    fail "Library+module target should include LitConfig.Core"
  unless planModules.contains "LitConfig.Core.Basic" do
    fail "Library+module target should include LitConfig.Core.Basic"
  if planModules.contains "LitConfig.NoDocstrings" then
    fail "Library+module target should not include LitConfig.NoDocstrings"

/-- Commands listed in `hide_commands` produce no output while other commands remain visible. -/
private def testHideCommands (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "hide_commands = [\"set_option\"]\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertNotContains "set_option" litConfigHtml
    "hide_commands: LitConfig page should not contain 'set_option' text"
  assertContains "hello" litConfigHtml
    "hide_commands: LitConfig page should still contain 'hello'"

/-- `hide_commands` hides a `#guard_msgs` command that starts with its expected messages. -/
private def testHideGuardMsgs (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "hide_commands = [\"#guard_msgs\"]\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)
  let html ← IO.FS.readFile (htmlDir / "LitConfig" / "GuardMsgs" / "index.html")
  assertNotContains "declaration uses" html
    "hide_commands: the GuardMsgs page should not contain the hidden command's expected messages"

/-- The metadata title appears in the landing page and module page `<title>` tags. -/
private def testMetadataTitle (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "[metadata]\ntitle = \"Test Site\"\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let landingHtml ← IO.FS.readFile (htmlDir / "index.html")
  assertContains "<title>Test Site</title>" landingHtml
    "metadata title: landing page <title> should contain 'Test Site'"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "LitConfig" litConfigHtml
    "metadata title: module page should still contain module name 'LitConfig'"
  assertContains "Test Site" litConfigHtml
    "metadata title: module page title should contain 'Test Site'"

/-- Extra CSS files are copied to the output directory and linked in the HTML head. -/
private def testExtraCss (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.createDirAll htmlDir
  let extraCssFile := tmpDir / "custom-test.css"
  IO.FS.writeFile extraCssFile "body { background: red; }\n"
  IO.FS.writeFile tomlFile s!"extra_css = [\"{extraCssFile}\"]\n"
  runLiterateHtml data.jsonDir htmlDir (configFile := some tomlFile)

  unless ← (htmlDir / "custom-test.css").pathExists do
    fail "extra CSS: custom-test.css was not copied to output"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "custom-test.css" litConfigHtml
    "extra CSS: HTML does not reference custom-test.css"

/-- Declaration docstrings are hidden globally while module docstrings remain visible. -/
private def testShowDocstringsFalse (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "show_docstrings = false\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertNotContains "A greeting message" litConfigHtml
    "show_docstrings=false: declaration docstring 'A greeting message' should be hidden"
  assertContains "A Test Module" litConfigHtml
    "show_docstrings=false: module docstring 'A Test Module' should still appear"

/-- `show_imports = false` hides the imports list. -/
private def testShowImportsFalse (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "show_imports = false\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertNotContains "imports-list" coreHtml
    "show_imports=false: page should not contain 'imports-list'"

/-- Default config shows imports in a collapsible details element. -/
private def testShowImportsDefault (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertContains "imports-list" coreHtml
    "show_imports default: Core page should contain 'imports-list'"
  assertContains "<details" coreHtml
    "show_imports default: imports should be in a collapsible <details> element"

/-- Default config renders output blocks for #eval commands. -/
private def testShowOutput (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  -- Check for an actual lean-output element (class on a <pre> tag), not just the CSS rules
  assertContains "class=\"hl lean lean-output" coreHtml
    "show_output default: Core page should contain output block elements for #eval commands"

/-- `show_output = []` suppresses all output blocks. -/
private def testShowOutputEmpty (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "show_output = []\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  -- Check that no actual lean-output elements exist (CSS rules in `<style>` don't count)
  assertNotContains "class=\"hl lean lean-output" coreHtml
    "show_output=[]: Core page should not contain output block elements"

/-- Docstrings are hidden for specific named declarations while other content remains. -/
private def testHideDocstringsFor (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "hide_docstrings_for = [\"hello\"]\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertNotContains "A greeting message" litConfigHtml
    "hide_docstrings_for: 'A greeting message' should be hidden for 'hello'"
  assertContains "A Test Module" litConfigHtml
    "hide_docstrings_for: module docstring 'A Test Module' should still appear"

/-- Favicon is copied to the output directory and linked in the HTML. -/
private def testFavicon (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.createDirAll htmlDir
  let faviconFile := tmpDir / "test-favicon.png"
  IO.FS.writeFile faviconFile "fake-png-data"
  IO.FS.writeFile tomlFile s!"[metadata]\nfavicon = \"{faviconFile}\"\n"
  runLiterateHtml data.jsonDir htmlDir (configFile := some tomlFile)

  unless ← (htmlDir / "test-favicon.png").pathExists do
    fail "favicon: test-favicon.png was not copied to output"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "test-favicon.png" litConfigHtml
    "favicon: HTML does not reference test-favicon.png"

/-- Extra JS files are copied to the output directory and linked in the HTML. -/
private def testExtraJs (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.createDirAll htmlDir
  let extraJsFile := tmpDir / "custom-test.js"
  IO.FS.writeFile extraJsFile "console.log('test');\n"
  IO.FS.writeFile tomlFile s!"extra_js = [\"{extraJsFile}\"]\n"
  runLiterateHtml data.jsonDir htmlDir (configFile := some tomlFile)

  unless ← (htmlDir / "custom-test.js").pathExists do
    fail "extra JS: custom-test.js was not copied to output"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "custom-test.js" litConfigHtml
    "extra JS: HTML does not reference custom-test.js"

/-- Targets + exclude: exclusion narrows the target set. -/
private def testTargetsPlusExclude (data : TestData) : Test := withTestDir data fun jsonDir htmlDir planFile tomlFile => do
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig.Core.Basic\"]\n\n[[targets]]\nmodule = \"LitConfig.Core\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  runLiterateHtml jsonDir htmlDir (some planFile) (some tomlFile)

  unless ← (htmlDir / "LitConfig" / "Core" / "index.html").pathExists do
    fail "targets+exclude: LitConfig.Core should exist"
  if ← (htmlDir / "LitConfig" / "Core" / "Basic" / "index.html").pathExists then
    fail "targets+exclude: LitConfig.Core.Basic should be excluded"
  if ← (htmlDir / "LitConfig" / "NoDocstrings" / "index.html").pathExists then
    fail "targets+exclude: LitConfig.NoDocstrings should not be in targets"

/-- show_docstrings = false with show_docstrings_for exceptions still shows the excepted docstring. -/
private def testShowDocstringsForExceptions (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "show_docstrings = false\nshow_docstrings_for = [\"hello\"]\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "A greeting message" litConfigHtml
    "show_docstrings_for exception: 'A greeting message' should be visible for 'hello'"
  -- Other declaration docstrings should be hidden (e.g., in Core module)
  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertNotContains "Doubles a natural number" coreHtml
    "show_docstrings_for exception: 'Doubles a natural number' should be hidden"

/-- Metadata description appears as a meta tag in the HTML. -/
private def testMetadataDescription (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "[metadata]\ndescription = \"A test description\"\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "A test description" litConfigHtml
    "metadata description: HTML should contain 'A test description'"
  assertContains "meta" litConfigHtml
    "metadata description: HTML should contain a meta tag"

/-- The current page is highlighted in the navbar with the 'current' class. -/
private def testCurrentPageHighlighting (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  let navbarSection := coreHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  -- The Core entry should have a 'current' class
  assertContains "current" navbarSection
    "current page highlighting: navbar should contain 'current' class"

/-- Plan with targets + exclude combined produces the correct reduced module set. -/
private def testPlanTargetsPlusExclude (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig.Core.Basic\"]\n\n[[targets]]\nmodule = \"LitConfig.Core\"\n"
  runLiteratePlan data.moduleListFile planFile (some tomlFile)
  let planContent ← IO.FS.readFile planFile
  let planModules := planContent.splitOn "\n" |>.filter (!·.isEmpty)
  unless planModules.contains "LitConfig.Core" do
    fail "plan targets+exclude: should contain LitConfig.Core"
  if planModules.contains "LitConfig.Core.Basic" then
    fail "plan targets+exclude: should not contain excluded LitConfig.Core.Basic"
  if planModules.contains "LitConfig" then
    fail "plan targets+exclude: should not contain LitConfig (not in targets)"

/-- Plan fails with error when landing_page names a module not in the included set. -/
private def testPlanLandingPageNotInSet (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "landing_page = \"NonExistent.Module\"\n"
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode == 0 then
    fail "plan landing_page validation: should have failed with non-zero exit code"
  assertContains "landing_page" stderr
    "plan landing_page validation: stderr should mention 'landing_page'"

/-- Plan fails with error when all modules are excluded (empty module set). -/
private def testPlanEmptyModuleSet (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "exclude = [\"LitConfig\"]\n"
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode == 0 then
    fail "plan empty module set: should have failed with non-zero exit code"
  assertContains "no modules" stderr
    "plan empty module set: stderr should mention 'no modules'"

/-- Plan succeeds with a warning when an ordered module does not exist. -/
private def testPlanOrderWarning (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile "order = [\"NonExistent.Module\"]\n"
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode != 0 then
    fail "plan order warning: should succeed (warning only, not error)"
  assertContains "Warning" stderr
    "plan order warning: stderr should contain a warning"
  assertContains "NonExistent.Module" stderr
    "plan order warning: stderr should mention 'NonExistent.Module'"

/-- HTML generation fails when hide_docstrings_for names a nonexistent declaration. -/
private def testHtmlInvalidDocstringFor (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.createDirAll htmlDir
  IO.FS.writeFile tomlFile "hide_docstrings_for = [\"nonexistent_decl\"]\n"
  let (exitCode, _, stderr) ← runLiterateHtmlCapture data.jsonDir htmlDir (configFile := some tomlFile)
  if exitCode == 0 then
    fail "HTML invalid docstring_for: should have failed with non-zero exit code"
  assertContains "nonexistent_decl" stderr
    "HTML invalid docstring_for: stderr should mention 'nonexistent_decl'"

/-- Theme CSS file is generated and linked when theme overrides are present. -/
private def testThemeCss (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.createDirAll htmlDir
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[theme]",
    "code_box_background_color = \"#f0f0f0\"",
    "text_color = \"#222\"",
    "",
    "[theme.dark]",
    "text_color = \"#ddd\"",
    ""
  ])
  runLiterateHtml data.jsonDir htmlDir (configFile := some tomlFile)

  unless ← (htmlDir / "literate-theme.css").pathExists do
    fail "theme: literate-theme.css was not generated"
  let themeCss ← IO.FS.readFile (htmlDir / "literate-theme.css")
  assertContains "--verso-code-box-background-color" themeCss
    "theme: literate-theme.css does not contain code box variable"
  assertContains "#f0f0f0" themeCss
    "theme: literate-theme.css does not contain light value"
  assertContains "prefers-color-scheme: dark" themeCss
    "theme: literate-theme.css does not contain dark media query"
  assertContains "#ddd" themeCss
    "theme: literate-theme.css does not contain dark value"
  assertContains "data-theme" themeCss
    "theme: literate-theme.css does not contain data-theme selector"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "literate-theme.css" litConfigHtml
    "theme: HTML does not link literate-theme.css"

/-- No theme CSS file is generated when theme is empty. -/
private def testThemeCssEmpty (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  if ← (htmlDir / "literate-theme.css").pathExists then
    fail "theme empty: literate-theme.css should not exist with default config"
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertNotContains "literate-theme.css" litConfigHtml
    "theme empty: HTML should not link literate-theme.css when no theme is set"

/-- Per-module hide_commands overrides global config. -/
private def testPerModuleHideCommands (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig\"]",
    "hide_commands = [\"set_option\"]",
    ""
  ])
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertNotContains "set_option" litConfigHtml
    "per-module hide_commands: LitConfig should not contain 'set_option'"
  -- Core should NOT be affected (no module config)
  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertContains "code-box" coreHtml
    "per-module hide_commands: Core should still have code boxes"

/-- Per-module title appears in the page title and navbar. -/
private def testPerModuleTitle (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "title = \"Core Library\"",
    ""
  ])
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  assertContains "Core Library" coreHtml
    "per-module title: page should contain 'Core Library'"
  -- Check navbar
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  assertContains "Core Library" navbarSection
    "per-module title: navbar should contain 'Core Library'"

/-- Per-module title appears in breadcrumbs without code formatting. -/
private def testPerModuleTitleBreadcrumbs (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "title = \"Core Library\"",
    ""
  ])
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  -- On the Core page itself, breadcrumbs should show "Core Library" as current (last entry)
  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  let breadcrumbSection := coreHtml.splitOn "breadcrumbs" |>.getD 1 "" |>.splitOn "</ol>" |>.head!
  -- Custom title should appear without <code> wrapping
  assertContains "Core Library" breadcrumbSection
    "title breadcrumbs: should display custom title 'Core Library'"
  assertNotContains "<code>Core Library</code>" breadcrumbSection
    "title breadcrumbs: custom title should not be wrapped in <code>"
  -- On a child page, the ancestor breadcrumb should show "Core Library" as a link
  let basicHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "Basic" / "index.html")
  let childBcSection := basicHtml.splitOn "breadcrumbs" |>.getD 1 "" |>.splitOn "</ol>" |>.head!
  assertContains "Core Library" childBcSection
    "title breadcrumbs: child page should show ancestor custom title 'Core Library'"
  -- The ancestor link with custom title should not use <code>
  assertNotContains "<code>Core Library</code>" childBcSection
    "title breadcrumbs: ancestor custom title should not be wrapped in <code>"
  -- But the "LitConfig" ancestor should still use <code> (no custom title)
  assertContains "<code>LitConfig</code>" childBcSection
    "title breadcrumbs: module name ancestor should be in <code>"

/-- Per-module URL override places the HTML at the custom path and updates navbar links. -/
private def testPerModuleUrl (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "url = \"core-docs\"",
    ""
  ])
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  -- HTML should be at the custom URL path, not the default
  unless ← (htmlDir / "core-docs" / "index.html").pathExists do
    fail "per-module url: expected HTML at core-docs/index.html"
  if ← (htmlDir / "LitConfig" / "Core" / "index.html").pathExists then
    fail "per-module url: HTML should not exist at default path LitConfig/Core/index.html"
  -- Navbar should link to the custom URL
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  assertContains "core-docs/" navbarSection
    "per-module url: navbar should link to 'core-docs/'"
  -- Base href should reflect custom URL depth (1 segment = "../"), not module name depth
  let coreDocsHtml ← IO.FS.readFile (htmlDir / "core-docs" / "index.html")
  assertContains "base href=\"../\"" coreDocsHtml
    "per-module url: base href should be '../' (depth 1), not '../../../' (depth 3)"
  -- Breadcrumbs should show module name labels (not URL segments)
  let breadcrumbSection := coreDocsHtml.splitOn "breadcrumbs" |>.getD 1 "" |>.splitOn "</ol>" |>.head!
  -- The breadcrumb should display "Core" (module name), not "core-docs" (URL segment)
  assertContains ">Core<" breadcrumbSection
    "per-module url: breadcrumb should display module name 'Core'"
  -- The ancestor breadcrumb should link to LitConfig/
  assertContains "href=\"LitConfig/\"" breadcrumbSection
    "per-module url: ancestor breadcrumb should link to 'LitConfig/'"
  -- Landing page should link to custom URL
  let landingHtml ← IO.FS.readFile (htmlDir / "index.html")
  assertContains "core-docs/" landingHtml
    "per-module url: landing page should link to 'core-docs/'"
  assertNotContains "LitConfig/Core/" (landingHtml.splitOn "module-toc" |>.getD 1 "" |>.splitOn "</ul>" |>.head!)
    "per-module url: landing page should not link to 'LitConfig/Core/'"

/-- URL overrides on a parent module propagate to children via relative append. -/
private def testPerModuleUrlInheritance (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "url = \"core-docs\"",
    ""
  ])
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  -- Child module LitConfig.Core.Basic should be at core-docs/Basic/, not LitConfig/Core/Basic/
  unless ← (htmlDir / "core-docs" / "Basic" / "index.html").pathExists do
    fail "url inheritance: expected HTML at core-docs/Basic/index.html"
  if ← (htmlDir / "LitConfig" / "Core" / "Basic" / "index.html").pathExists then
    fail "url inheritance: HTML should not exist at default path LitConfig/Core/Basic/"
  -- Base href for child should reflect depth 2 (core-docs/Basic)
  let childHtml ← IO.FS.readFile (htmlDir / "core-docs" / "Basic" / "index.html")
  assertContains "base href=\"../../\"" childHtml
    "url inheritance: child base href should be '../../' (depth 2)"
  -- Navbar should link to the child at core-docs/Basic/
  let navbarSection := childHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  assertContains "core-docs/Basic/" navbarSection
    "url inheritance: navbar should link to 'core-docs/Basic/'"

/-- Plan fails when two modules resolve to the same URL. -/
private def testPlanDuplicateUrl (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  -- Set LitConfig.Core's url to "LitConfig/NoDocstrings" which collides with the default
  -- URL for LitConfig.NoDocstrings
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "url = \"LitConfig/NoDocstrings\"",
    ""
  ])
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode == 0 then
    fail "plan duplicate url: should have failed with non-zero exit code"
  assertContains "same URL" stderr
    s!"plan duplicate url: stderr should mention 'same URL', got: {stderr}"

/-- URLs that differ only by a trailing slash are detected as duplicates. -/
private def testPlanDuplicateUrlTrailingSlash (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "url = \"LitConfig/NoDocstrings/\"",
    ""
  ])
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode == 0 then
    fail "plan duplicate url trailing slash: should have failed with non-zero exit code"
  assertContains "same URL" stderr
    s!"plan duplicate url trailing slash: stderr should mention 'same URL', got: {stderr}"

/-- URLs that differ only in case are detected as duplicates. -/
private def testPlanDuplicateUrlCase (data : TestData) : Test := IO.FS.withTempDir fun tmpDir => do
  let planFile := tmpDir / "plan"
  let tomlFile := tmpDir / "literate.toml"
  IO.FS.writeFile tomlFile (String.intercalate "\n" [
    "[modules.\"LitConfig.Core\"]",
    "url = \"litconfig/nodocstrings\"",
    "[modules.\"LitConfig.NoDocstrings\"]",
    "url = \"LitConfig/NoDocstrings\"",
    ""
  ])
  let (exitCode, _, stderr) ← runLiteratePlanCapture data.moduleListFile planFile (some tomlFile)
  if exitCode == 0 then
    fail "plan duplicate url case: should have failed with non-zero exit code"
  assertContains "differ only in case" stderr
    s!"plan duplicate url case: stderr should mention 'differ only in case', got: {stderr}"

/-- CSS contains focus-visible indicators. -/
private def testAccessibilityFocusVisible (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let css ← IO.FS.readFile (htmlDir / "literate.css")
  assertContains "focus-visible" css
    "accessibility: literate.css does not contain focus-visible rules"

/-- CSS contains prefers-reduced-motion rules. -/
private def testAccessibilityReducedMotion (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let css ← IO.FS.readFile (htmlDir / "literate.css")
  assertContains "prefers-reduced-motion" css
    "accessibility: literate.css does not contain prefers-reduced-motion"

/-- Hamburger menu has ARIA attributes. -/
private def testAccessibilityAria (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "aria-label=\"Menu\"" litConfigHtml
    "accessibility: hamburger input missing aria-label"
  assertContains "aria-label=\"Toggle navigation\"" litConfigHtml
    "accessibility: hamburger label missing aria-label"

/-- LitConfig root module (with headings) gets a page ToC. -/
private def testPageToc (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "page-toc" litConfigHtml
    "page ToC: LitConfig page should contain page-toc"
  assertContains "Page table of contents" litConfigHtml
    "page ToC: page-toc should have aria-label"
  assertContains "On this page" litConfigHtml
    "page ToC: page-toc should contain 'On this page' title"

/-- Page ToC entries for headings in the same modDoc block have distinct anchors. -/
private def testPageTocDistinctAnchors (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  -- Extract the page-toc nav element content
  let tocSection := litConfigHtml.splitOn "<nav class=\"page-toc\"" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  -- Extract all href values from ToC links
  let hrefs := tocSection.splitOn "href=\"" |>.drop 1 |>.map fun s => s.splitOn "\"" |>.head!
  -- There should be at least 2 headings
  unless hrefs.length >= 2 do
    fail s!"page ToC distinct anchors: expected at least 2 ToC entries, got {hrefs.length}"
  -- All hrefs should be distinct (not sharing the same anchor)
  let uniqueHrefs := hrefs.eraseDups
  unless uniqueHrefs.length == hrefs.length do
    fail s!"page ToC distinct anchors: ToC entries share anchors: {hrefs}"
  -- Each anchor should correspond to an id in the HTML
  for href in hrefs do
    let parts := href.splitOn "#"
    if let _ :: anchor :: _ := parts then
      assertContains s!"id=\"{anchor}\"" litConfigHtml
        s!"page ToC distinct anchors: anchor '{anchor}' not found as an id in the HTML"

/-- Nested Verso sections produce distinct ToC entries at each level. -/
private def testPageTocNestedSections (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let coreHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "Core" / "index.html")
  -- Should have a page ToC
  assertContains "page-toc" coreHtml
    "nested ToC: Core page should have a page-toc"
  let tocSection := coreHtml.splitOn "<nav class=\"page-toc\"" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  let hrefs := tocSection.splitOn "href=\"" |>.drop 1 |>.map fun s => s.splitOn "\"" |>.head!
  -- Should have at least 3 headings (Core Module, Natural Number Utilities, Doubling)
  unless hrefs.length >= 3 do
    fail s!"nested ToC: expected at least 3 ToC entries, got {hrefs.length}"
  -- All distinct
  let uniqueHrefs := hrefs.eraseDups
  unless uniqueHrefs.length == hrefs.length do
    fail s!"nested ToC: ToC entries share anchors: {hrefs}"
  -- Each anchor exists in the HTML
  for href in hrefs do
    let parts := href.splitOn "#"
    if let _ :: anchor :: _ := parts then
      assertContains s!"id=\"{anchor}\"" coreHtml
        s!"nested ToC: anchor '{anchor}' not found as id in HTML"

/-- NoDocstrings module (no headings) should not get a page ToC. -/
private def testPageTocAbsent (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let noDocHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "NoDocstrings" / "index.html")
  assertNotContains "page-toc" noDocHtml
    "page ToC absent: NoDocstrings page should not have a page-toc"

/-- CSS contains dark mode defaults. -/
private def testCssDarkMode (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let css ← IO.FS.readFile (htmlDir / "literate.css")
  assertContains "prefers-color-scheme: dark" css
    "dark mode: literate.css does not contain dark mode media query"

/-- Images referenced in module docstrings are copied to the output and their URLs are rewritten. -/
private def testImageCopying (data : TestData) (projectDir : System.FilePath) : Test := IO.FS.withTempDir fun tmpDir => do
  let htmlDir := tmpDir / "html"
  IO.FS.createDirAll htmlDir
  let srcDir ← IO.FS.realPath projectDir
  runLiterateHtml data.jsonDir htmlDir (sourceDir := some srcDir)

  -- Verify copied image file exists in the flat -verso-images directory
  let imgDest := htmlDir / "-verso-images" / "LitConfig--test-diagram.png"
  unless ← imgDest.pathExists do
    fail s!"image copying: expected image at {imgDest}"

  -- Verify no subdirectories exist inside -verso-images (flat layout)
  let imgDirContents ← (htmlDir / "-verso-images").readDir
  for entry in imgDirContents do
    if (← entry.path.isDir) then
      fail s!"image copying: -verso-images should be flat, but found subdirectory {entry.path}"

  -- Verify the HTML references the rewritten URL
  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  assertContains "-verso-images/LitConfig--test-diagram.png" litConfigHtml
    "image copying: HTML should reference rewritten image URL '-verso-images/LitConfig--test-diagram.png'"

  -- Verify the raw source-relative path does NOT appear as an unprocessed img src
  let srcAttrRaw := "src=\"images/test-diagram.png\""
  assertNotContains srcAttrRaw litConfigHtml
    s!"image copying: HTML should not contain unprocessed '{srcAttrRaw}'"

/-- Image paths with '..' are resolved correctly and copied into the flat output directory. -/
private def testImagePathTraversal : Test := IO.FS.withTempDir fun tmpDir => do
  -- srcDir is the library root; moduleParentPath prepends the module's parent dirs
  let srcDir := tmpDir / "src"
  let outDir := tmpDir / "out"
  IO.FS.createDirAll (srcDir / "Sub")
  IO.FS.createDirAll outDir
  -- Create image at src/shared.png (sibling of Sub/)
  IO.FS.writeBinFile (srcDir / "shared.png") (ByteArray.mk #[0x89])
  -- Module Sub.Mod: moduleParentPath gives "Sub/", so libRelPath = "Sub/../shared.png"
  -- which resolves to src/shared.png
  let mod : VersoLiterate.LitMod := {
    name := `Sub.Mod
    contents := #[]
    images := #["../shared.png"]
  }
  let _ ← VersoLiterateCode.processModuleImages `Sub.Mod srcDir outDir mod
  -- The image should be copied into the flat -verso-images directory
  let imgDir := outDir / "-verso-images"
  unless ← imgDir.pathExists do
    fail "image traversal: -verso-images directory should exist"
  unless ← (imgDir / "Sub-Mod--shared.png").pathExists do
    fail "image traversal: expected flattened image 'Sub-Mod--shared.png'"
  -- No subdirectories should exist
  let entries ← imgDir.readDir
  for entry in entries do
    if ← entry.path.isDir then
      fail s!"image traversal: -verso-images should be flat, found subdirectory {entry.path}"

/-- Single-root project: navbar uses nav-title header instead of collapsible details. -/
private def testSingleRootNavFlattening (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  let navbarSection := litConfigHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  -- Should have a nav-title div for the single root
  assertContains "nav-title" navbarSection
    "single-root nav: navbar should contain 'nav-title' class"
  -- The top-level children should be direct leaves/details, not nested inside a root <details>
  -- Check that LitConfig appears in a nav-title, not in a <summary>
  assertContains "<div class=\"nav-title" navbarSection
    "single-root nav: root entry should be a nav-title div, not a collapsible details"

/-- `docstrings_as_text = true` renders declaration docstrings as prose (mod-doc class). -/
private def testDocstringsAsText (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ tomlFile => do
  IO.FS.writeFile tomlFile "docstrings_as_text = true\n"
  runLiterateHtml jsonDir htmlDir (configFile := some tomlFile)

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  -- "A greeting message" docstring should appear as prose with mod-doc class
  assertContains "A greeting message" litConfigHtml
    "docstrings_as_text: 'A greeting message' should still appear"
  assertContains "mod-doc" litConfigHtml
    "docstrings_as_text: page should contain 'mod-doc' class for declaration docstrings"

/-- `docstrings_as_text` defaults to false: declaration docstrings render inside code boxes. -/
private def testDocstringsAsTextDefault (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let litConfigHtml ← IO.FS.readFile (htmlDir / "LitConfig" / "index.html")
  -- "A greeting message" should appear but NOT with mod-doc class on the declaration docstring div
  assertContains "A greeting message" litConfigHtml
    "docstrings_as_text default: 'A greeting message' should appear"
  -- The declaration docstring should be in a verso-text or md-text div WITHOUT mod-doc
  -- Check that the docstring text is not in a mod-doc div
  let parts := litConfigHtml.splitOn "A greeting message"
  -- The text before the docstring should not end with a mod-doc div opening
  let before := parts.head!
  let lastModDoc := before.splitOn "mod-doc" |>.getLast!
  let lastDivClose := lastModDoc.splitOn "</div>" |>.length
  -- If there's a </div> between the last mod-doc and "A greeting message", the docstring
  -- is not inside a mod-doc div
  unless lastDivClose > 1 do
    fail "docstrings_as_text default: declaration docstring should not be in a mod-doc div"

/-- CSS uses custom properties (var(--verso-*)) throughout. -/
private def testCssCustomProperties (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir
  let css ← IO.FS.readFile (htmlDir / "literate.css")
  assertContains "--verso-text-color" css
    "CSS vars: literate.css does not define --verso-text-color"
  assertContains "--verso-background-color" css
    "CSS vars: literate.css does not define --verso-background-color"
  assertContains "--verso-link-color" css
    "CSS vars: literate.css does not define --verso-link-color"
  assertContains "var(--verso-text-color)" css
    "CSS vars: literate.css does not use var(--verso-text-color)"

-- ===== Test runner =====

private def htmlTests (data : TestData) (projectDir : System.FilePath) : List (String × Test) := [
  ("default behavior", testDefaultBehavior data),
  ("exclude", testExclude data),
  ("navbar order", testNavbarOrder data),
  ("landing page", testLandingPage data),
  ("HTML landing_page not found", testHtmlLandingPageNotFound data),
  ("recursive exclusion", testRecursiveExclusion data),
  ("order_children", testOrderChildren data),
  ("xref.json generated", testXrefJsonGenerated data),
  ("plan file content", testPlanFileContent data),
  ("targets filtering", testTargetsFiltering data),
  ("targets library", testTargetsLibrary data),
  ("targets library nonexistent", testTargetsLibraryNonexistent data),
  ("targets library + module", testTargetsLibraryAndModule data),
  ("hide_commands", testHideCommands data),
  ("hide_commands with #guard_msgs", testHideGuardMsgs data),
  ("metadata title", testMetadataTitle data),
  ("extra CSS", testExtraCss data),
  ("show_docstrings = false", testShowDocstringsFalse data),
  ("hide_docstrings_for", testHideDocstringsFor data),
  ("show_imports = false", testShowImportsFalse data),
  ("show_imports default", testShowImportsDefault data),
  ("show_output", testShowOutput data),
  ("show_output = []", testShowOutputEmpty data),
  ("favicon", testFavicon data),
  ("extra JS", testExtraJs data),
  ("targets + exclude", testTargetsPlusExclude data),
  ("show_docstrings_for exceptions", testShowDocstringsForExceptions data),
  ("metadata description", testMetadataDescription data),
  ("current page highlighting", testCurrentPageHighlighting data),
  ("plan targets + exclude", testPlanTargetsPlusExclude data),
  ("plan landing_page not in set", testPlanLandingPageNotInSet data),
  ("plan empty module set", testPlanEmptyModuleSet data),
  ("plan order warning", testPlanOrderWarning data),
  ("HTML invalid docstring_for", testHtmlInvalidDocstringFor data),
  ("theme CSS", testThemeCss data),
  ("theme CSS empty", testThemeCssEmpty data),
  ("per-module hide_commands", testPerModuleHideCommands data),
  ("per-module title", testPerModuleTitle data),
  ("per-module title breadcrumbs", testPerModuleTitleBreadcrumbs data),
  ("per-module url", testPerModuleUrl data),
  ("per-module url inheritance", testPerModuleUrlInheritance data),
  ("plan duplicate url", testPlanDuplicateUrl data),
  ("plan duplicate url trailing slash", testPlanDuplicateUrlTrailingSlash data),
  ("plan duplicate url case", testPlanDuplicateUrlCase data),
  ("accessibility focus-visible", testAccessibilityFocusVisible data),
  ("accessibility reduced-motion", testAccessibilityReducedMotion data),
  ("accessibility ARIA", testAccessibilityAria data),
  ("page ToC", testPageToc data),
  ("page ToC distinct anchors", testPageTocDistinctAnchors data),
  ("page ToC nested sections", testPageTocNestedSections data),
  ("page ToC absent", testPageTocAbsent data),
  ("CSS dark mode", testCssDarkMode data),
  ("CSS custom properties", testCssCustomProperties data),
  ("image copying", testImageCopying data projectDir),
  ("image path traversal", testImagePathTraversal),
  ("single-root nav flattening", testSingleRootNavFlattening data),
  ("docstrings_as_text", testDocstringsAsText data),
  ("docstrings_as_text default", testDocstringsAsTextDefault data),
  ("keyword role", testKeywordRole data),
  ("all built-in doc roles", testAllBuiltinDocRoles data),
  ("custom literate handlers", testCustomLiterateHandlers data),
  ("docstring code block messages", testDocstringCodeBlockMessages data),
  ("guard_msgs docstring", testGuardMsgsDocstring data),
  ("dotted name docstrings", testDottedNameDocstrings data),
  ("attribute docstrings", testAttrDocstrings data),
  ("unknown extension fallback", testUnknownExtensionFallback)
]

/-- The literate HTML generator produces the expected output for the single-root test project. -/
@[test]
def literateHtml : Test := do
  let projectDir := "test-projects/literate-config"
  let modules := #["LitConfig", "LitConfig.Core", "LitConfig.Core.Basic", "LitConfig.NoDocstrings", "LitConfig.Builtins", "LitConfig.UserExt", "LitConfig.GuardMsgs", "LitConfig.DottedNames", "LitConfig.Core.AttrDefinedConstant", "LitConfig.Core.AttrDocstrings"]

  -- First verify test project toolchain matches root toolchain
  let rootToolchain := (← IO.FS.readFile "lean-toolchain").trimAscii
  let testToolchain := (← IO.FS.readFile (projectDir / "lean-toolchain")).trimAscii
  unless rootToolchain == testToolchain do
    failHere s!"test-projects/literate-config/lean-toolchain ({testToolchain}) does not match root lean-toolchain ({rootToolchain})"

  -- Next, ensure test project manifest is up to date
  discard <| Verso.Elan.runCmdWithToolchain projectDir rootToolchain.trimAscii.toString #["lake", "update", "verso"]

  -- Build shared test data (JSON) in a persistent temp dir
  IO.FS.withTempDir fun sharedTmpDir => do
    let jsonDir := sharedTmpDir / "json"
    let moduleListFile := sharedTmpDir / "modules"
    IO.FS.createDirAll jsonDir

    IO.println "  Building literate JSON for test modules..."
    for mod in modules do
      let json ← VersoLiterate.loadModuleJson projectDir mod
      let jsonFile := mod.splitOn "." |>.foldl (init := jsonDir) (· / ·) |>.withExtension "json"
      IO.FS.createDirAll (jsonFile.parent.getD jsonDir)
      IO.FS.writeFile jsonFile json

    -- Write module list with library annotations (tab-separated: library\tmodule)
    -- All test modules belong to the "LitConfig" library
    let moduleEntries := modules.map fun m => s!"LitConfig\t{m}"
    IO.FS.writeFile moduleListFile ("\n".intercalate moduleEntries.toList ++ "\n")

    let data : TestData := { jsonDir, modules, moduleListFile }

    for (name, test) in htmlTests data projectDir do
      result name test

-- ===== Multi-root project tests =====

/-- Multi-root project: navbar uses collapsible details for top-level entries, not nav-title. -/
private def testMultiRootNavTree (data : TestData) : Test := withTestDir data fun jsonDir htmlDir _ _ => do
  runLiterateHtml jsonDir htmlDir

  let libAHtml ← IO.FS.readFile (htmlDir / "LibA" / "index.html")
  let navbarSection := libAHtml.splitOn "module-tree" |>.getD 1 "" |>.splitOn "</nav>" |>.head!
  -- Should NOT have nav-title (that's for single-root only)
  assertNotContains "nav-title" navbarSection
    "multi-root nav: navbar should not contain 'nav-title' class"
  -- Should have both LibA and LibB as collapsible details
  assertContains "LibA" navbarSection
    "multi-root nav: navbar should contain 'LibA'"
  assertContains "LibB" navbarSection
    "multi-root nav: navbar should contain 'LibB'"
  -- Should use <details> for top-level entries
  assertContains "<details" navbarSection
    "multi-root nav: navbar should use <details> for top-level entries"

/--
Library options with the {lit}`weak.` prefix take effect during literate extraction.
-/
-- `LibB` sets `weak.linter.unusedVariables = false` and a `weak.` option that isn't
-- registered. Each library has a definition with an unused variable. The warning appears in the
-- JSON for `LibA.Core` and does not in the JSON for {lit}`LibB.Utils`.

private def testWeakLeanOptions (data : TestData) : Test := do
  let warning := "linter.unusedVariables"
  let libA ← IO.FS.readFile (jsonPath data.jsonDir "LibA.Core")
  assertContains warning libA
    "LibA.Core JSON has no unused variable warning, so the test module does not trigger the linter"
  let libB ← IO.FS.readFile (jsonPath data.jsonDir "LibB.Utils")
  assertNotContains warning libB
    "LibB.Utils JSON has an unused variable warning, so `weak.linter.unusedVariables` had no effect"

/--
Module-system imports supply docstrings and the IR of private transitive imports.
-/
private def testModuleSystemImports (data : TestData) (projectDir : System.FilePath) : Test := do
  let libC ← IO.FS.readFile (jsonPath data.jsonDir "LibC")
  assertContains "\"content\":\"doubleC\",\"kind\":{\"const\":{\"docs\":\"Doubles a number." libC
    "LibC JSON has no docs on the `doubleC` token, so the import of LibC.Core was not loaded at the server level"
  let libCCore ← IO.FS.readFile (jsonPath data.jsonDir "LibC.Core")
  assertContains "\"content\":\"helperC\",\"kind\":{\"const\":{\"docs\":\"Private implementation helper." libCCore
    "LibC.Core JSON has no docs on the `helperC` token, so the private import of LibC.Private was not loaded at the server level"
  -- Lean can find missing imports on disk, masking an incomplete setup until the artifact cache is used.
  let setup ← Lean.ModuleSetup.load (projectDir / ".lake/build/literate-setup/LibC.json")
  assertTrue ((setup.importArts.find? `LibC.Core).bind (·.oleanServer?)).isSome
    "LibC's literate setup is missing the server olean of LibC.Core"
  assertTrue ((setup.importArts.find? `LibC.Private).bind (·.ir?)).isSome
    "LibC's literate setup is missing the IR of its private transitive import LibC.Private"

private def multiRootHtmlTests (data : TestData) (projectDir : System.FilePath) : List (String × Test) := [
  ("multi-root nav tree", testMultiRootNavTree data),
  ("weak lean options", testWeakLeanOptions data),
  ("module system imports", testModuleSystemImports data projectDir)
]

/-- The literate HTML generator produces the expected output for the multi-root test project. -/
@[test]
def literateHtmlMultiRoot : Test := do
  let projectDir := "test-projects/literate-multi-root"
  let modules := #["LibA", "LibA.Core", "LibB", "LibB.Utils", "LibC", "LibC.Core", "LibC.Private"]

  let rootToolchain := (← IO.FS.readFile "lean-toolchain").trimAscii
  let testToolchain := (← IO.FS.readFile (projectDir / "lean-toolchain")).trimAscii
  unless rootToolchain == testToolchain do
    failHere s!"{projectDir}/lean-toolchain ({testToolchain}) does not match root lean-toolchain ({rootToolchain})"

  discard <| Verso.Elan.runCmdWithToolchain projectDir rootToolchain.trimAscii.toString #["lake", "update", "verso"]

  IO.FS.withTempDir fun sharedTmpDir => do
    let jsonDir := sharedTmpDir / "json"
    let moduleListFile := sharedTmpDir / "modules"
    IO.FS.createDirAll jsonDir

    IO.println "  Building literate JSON for multi-root test modules..."
    for mod in modules do
      let json ← VersoLiterate.loadModuleJson projectDir mod
      let jsonFile := mod.splitOn "." |>.foldl (init := jsonDir) (· / ·) |>.withExtension "json"
      IO.FS.createDirAll (jsonFile.parent.getD jsonDir)
      IO.FS.writeFile jsonFile json

    -- Write module list with library annotations
    let moduleEntries := modules.map fun m =>
      let lib := m.splitOn "." |>.head!
      s!"{lib}\t{m}"
    IO.FS.writeFile moduleListFile ("\n".intercalate moduleEntries.toList ++ "\n")

    let data : TestData := { jsonDir, modules, moduleListFile }

    for (name, test) in multiRootHtmlTests data projectDir do
      result name test

/--
Breadcrumbs for a module whose name needs `«»` escapes use its `[modules]` config and link to it.
-/
@[test]
def moduleContextEscapedName : Test := do
  let name : Lean.Name := .str `Foo "1Bar"
  let config ← VersoLiterate.parseLiterateConfig "[modules.\"Foo.«1Bar»\"]\ntitle = \"Chapter 1\"\n"
  let ctx := VersoLiterateCode.moduleContext name config (moduleExists? := (· == name))
  assertBEq "Chapter 1" ctx.self.title
  assertTrue ctx.self.isLink "escaped module's breadcrumb is a link"

end VersoTests.LiterateHtml
