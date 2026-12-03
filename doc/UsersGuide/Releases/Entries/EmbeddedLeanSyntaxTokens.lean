/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import UsersGuide.Releases.Entry
import Verso.Doc.SemanticTokens.EmbeddedSyntax

open Verso.Genre Manual InlineLean UsersGuide.Releases
open Verso.Doc

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := false
  tag := "embedded-lean-syntax-tokens"
  prs := [1137]

#doc (Manual) "Keywords in Embedded Lean Code" =>

Verso now supports emitting the language server's syntax-based semantic tokens for Lean code parsed from Verso code literals.
The included code blocks and roles now do this, leading to better semantic highlighting for Lean code in Verso documents.

Now, expanders that parse Lean code, such as the {name}`lean` code block, can register syntax for semantic tokens using {name}`EmbeddedLeanSyntax.save`.
The computation that saves them must itself run underneath {name}`EmbeddedLeanSyntax.collect`.
Verso's language server extensions then arrange for Lean to produce its ordinary syntax-based LSP semantic tokens for the saved syntax.
The language server then gives that code the semantic tokens that Lean derives from syntax, such as keywords.
The saved syntax's source positions must be positions in the document's file.
