/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Json.Basic
public import VersoStem.Extension
public import VersoStem.HighlightedCode
public import VersoStem.ExampleDefs
public import Verso.Code.Highlighted.WebAssets
public import Verso.Code.HighlightedToTex

public import SubVerso.Highlighting

public section

open Verso Genre
open Verso Code Highlighted WebAssets
open Verso Doc Output Html
open Lean
open SubVerso.Highlighting

open Verso.Stem

namespace Verso.Stem.InlineLean

block_extension Block.lean
    (hls : Highlighted) (file : Option System.FilePath := none) (range : Option Lsp.Range := none)
    via withHighlighting where
  init s := s.addQuickJumpMapper exampleDomain exampleDomainMapper
  data :=
    let defined := definedNames hls
    Json.arr #[ToJson.toJson hls, ToJson.toJson defined, ToJson.toJson file, ToJson.toJson range]

  traverse id data _ := do
    let .arr #[_, defined, _, _] := data
      | reportError "Expected two-element JSON for Lean code" *> pure none
    match FromJson.fromJson? defined with
    | .error err =>
      reportError <| "Couldn't deserialize Lean code while traversing block example: " ++ err
      pure none
    | .ok (defs : Array (Name × String)) =>
      saveExampleDefs id defs
      pure none
  toTeX :=
    some <| fun _ _ _ data _ => do
      let .arr #[hlJson, _ds, _, _] := data
        | reportError "Expected four-element JSON for Lean code" *> pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code block while rendering TeX: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        hl.toTeX (g := AnyStem) (m := BuildLogT IO)
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .arr #[hlJson, _ds, _, _] := data
        | reportError "Expected four-element JSON for Lean code" *> pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code block while rendering HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        codeBlock .lean <$> hl.blockHtml (g := AnyStem) "examples"
