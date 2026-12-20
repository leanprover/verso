/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso
public meta import Verso.WithoutAsync
public import VersoStem.Extension
public import VersoStem.HighlightedCode

public section

open SubVerso.Highlighting

open Verso Genre ArgParse Doc Elab
open Verso Output Html
open Verso Code Highlighted WebAssets
open Lean
open Lean.Doc (CodeView)
open Verso.Stem

namespace Verso.Stem.InlineLean

def Inline.option : Inline where

@[role]
meta def option : RoleExpanderOf Unit
  | (), inlines => withoutAsync do
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := optName, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the option name"
    let optName := optName.getVersoCode.toName
    let optDecl ← getOptionDecl optName
    let hl : Highlighted := optTok optName optDecl.declName optDecl.descr

    `(Inline.other {Inline.option with data := ToJson.toJson $(quote hl)} #[Inline.code $(quote optName.toString)])
where
  optTok (name declName : Name) (descr : String) : Highlighted :=
    .token ⟨.option name declName descr , name.toString⟩

@[inline_extension Inline.option]
def option.descr : InlineDescr := withHighlighting {
  traverse _ _ _ := do
    pure none
  toTeX :=
    some <| fun go _ _ content => do
      pure <| .seq <| ← content.mapM fun b => do
        pure <| .seq #[← go b, .raw "\n"]
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean option code while rendering HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        hl.inlineHtml (g := AnyStem) "examples"
}
