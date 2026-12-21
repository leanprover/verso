/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoStem
public import VersoManual.Html.Config
public import VersoManual.LicenseInfo.Licenses

public section

namespace Verso.Genre.Manual

export Stem (BlockContext Contents Domains emitSearchBox emitSearchIndex externalTag freshId freshTag Heading
  Numbering PartHeader partHeading permalink providedTag sectionDomainMapper sectionHtml Tag tagPart TraverseContext
  TraverseState)

export Stem (Block.lean Block.leanOutput CanHighlightCode definedNames exampleDomainMapper Font FontFamily
  FontStyle FontWeight getWarnLineLength highlightAssets Inline.lean Inline.leanOutput popperJs
  saveExampleDefs tippyCss tippyJs warnLongLines withHighlighting)

export Stem (sortJs)

namespace InlineLean

export Stem.InlineLean (Block.exampleFile Block.exampleLeanFile Block.lean Block.leanOutput Block.signature
  Block.syntaxError constTok elabCommands elabInlineLean elabLeanTerm
  ExampleFileConfig exampleFile FileType firstToken? getOrSuggest getOutputs highlightOutputs Inline.lean Inline.name
  Inline.option inputFile inst ioExample ioLean lean leanCommand leanInline LeanBlockConfig
  LeanInlineConfig leanOutput LeanOutputConfig leanOutputs leanSection leanTerm module name NameConfig
  option outputFile reportMessages saveAndReportMessages saveOutputs signature
  SignatureConfig stderr stdin stdout syntaxError SyntaxErrorConfig withInlineLeanInfoTree)

export Doc.Elab (disableUnusedVarLinterInInfoTree)

export Doc (reconstructHighlight)

namespace Scopes

export Stem.InlineLean.Scopes (getBinderIds getScopes initScopes leanSampleScopes runWithOpenDecls
  runWithVariables runWithVariablesAndBinders setBinderIds setScopes)

end Scopes

namespace IOExample

export Stem.InlineLean.IOExample (check Config endExample exampleFileSyntax FileConfig IOExampleContext
  ioExampleCtx saveInputFile saveLeanCode saveOutputFile saveStderr saveStdin saveStdout startExample)
