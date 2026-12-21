/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso.Doc
public import Verso.Doc.TeX
public import Verso.Doc.Html
public import Verso.Doc.Elab
public import Verso.Output.TeX
public import Verso.Output.Html
public import VersoStem.Extension

public section

open Verso.Doc Elab

namespace Verso.Stem

block_extension Block.paragraph where
  traverse := fun _ _ _ => pure none
  toTeX :=
    some <| fun _ go _ _ content => Verso.Doc.TeX.withBlocksNotAsParagraphs do
      pure <| .seq <| ← content.mapM fun b => do
        pure <| .seq #[← go b, .raw "\n"]
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ go _ _ content => do
      pure <| html%{<div class="paragraph">{← content.mapM go}</div>}

/--
Indicates that all the block-level elements contained within the directive are a single logical
paragraph. In HTML output, they are rendered with less space between them, and LaTeX renders them as
a single paragraph (e.g. without extraneous indentation).
-/
@[directive]
meta def paragraph : IncrementalDirectiveExpanderOf Unit
  | (), stxs => do
    return Incremental.elabChildrenThen stxs fun xs => ``(Block.other Block.paragraph $xs)
