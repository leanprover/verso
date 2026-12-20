/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso
public import VersoStem.Extension
public import VersoStem.HighlightedCode
public import VersoStem.ExampleDefs
public import Verso.Code.External
public import Verso.Code.HighlightedToTex
public import SubVerso.Examples.Messages

public section

set_option linter.missingDocs true

open Lean
open Lean.Meta.Hint

open Verso Log Doc Elab ArgParse Code Output Html Highlighted WebAssets
open SubVerso.Highlighting
open SubVerso.Examples.Messages

open Std

open Verso.Code.External

open Verso.Stem

open Verso.Genre (AnyStem)

namespace Verso.Stem

block_extension Block.lean (hls : Highlighted) (cfg : CodeConfig) via withHighlighting where
  init st :=
    st.addQuickJumpMapper exampleDomain exampleDomainMapper
  data :=
    let defined := definedNames hls
    Json.arr #[ToJson.toJson cfg, ToJson.toJson hls, ToJson.toJson defined]
  traverse id data _ := do
    let .arr #[cfgJson, _hlJson, definesJson] := data
      | reportError s!"Expected array for Lean block, got {data.compress}"; return none
    match FromJson.fromJson? cfgJson with
    | .error err =>
      reportError <| "Failed to deserialize code config during traversal:" ++ err
      return none
    | .ok (cfg : CodeConfig) =>
      if cfg.defSite.isEqSome false then return none
      match FromJson.fromJson? definesJson with
      | .error err =>
        reportError <| "Failed to deserialize code config during traversal:" ++ err
        return none
      | .ok (defines : Array (Name × String)) =>
        saveExampleDefs id defines
        pure none
  toTeX :=
    some <| fun _ _go _ data _content => do
      let .arr #[cfgJson, hlJson, _definesJson] := data
        | IO.println "Expected four-element JSON for Lean code"
          pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        IO.println <| "Couldn't deserialize Lean code block while rendering TeX: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        match FromJson.fromJson? cfgJson with
        | .error err =>
          IO.println <| "Couldn't deserialize Lean code block config while rendering TeX: " ++ err
          pure .empty
        | .ok (_cfg : CodeConfig) =>
          let i := hl.indentation
          let hl := hl.deIndent i
          hl.toTeX
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .arr #[cfgJson, hlJson, _definesJson] := data
        | reportError "Expected four-element JSON for Lean code"
          pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code block while rendering HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        match FromJson.fromJson? cfgJson with
        | .error err =>
          reportError <| "Couldn't deserialize Lean code block config while rendering HTML: " ++ err
          pure .empty
        | .ok (cfg : CodeConfig) =>
          let i := hl.indentation
          let hl := hl.deIndent i
          withReader ({ · with codeOptions.inlineProofStates := cfg.showProofStates, codeOptions.definitionsAsTargets := cfg.defSite.getD true }) <|
            codeBlock .lean <$> hl.blockHtml (g := AnyStem) "examples"

inline_extension Inline.lean (hls : Highlighted) (cfg : CodeConfig) via withHighlighting where
  data :=
    let defined := definedNames hls
    Json.arr #[ToJson.toJson cfg, ToJson.toJson hls, ToJson.toJson defined]
  traverse id data _ := do
    let .arr #[cfgJson, _hlJson, definesJson] := data
      | reportError s!"Expected array for Lean block, got {data.compress}"; return none
    match FromJson.fromJson? cfgJson with
    | .error err =>
      reportError <| "Failed to deserialize code config during traversal:" ++ err
      return none
    | .ok (cfg : CodeConfig) =>
      unless cfg.defSite.isEqSome true do return none
      match FromJson.fromJson? definesJson with
      | .error err =>
        reportError <| "Failed to deserialize code config during traversal:" ++ err
        return none
      | .ok (defines : Array (Name × String)) =>
        saveExampleDefs id defines
        pure none
  toTeX :=
    some <| fun _ _ data _ => do
      let .arr #[cfgJson, hlJson, _definesJson] := data
        | IO.println "Expected four-element JSON for Lean code"
          pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        IO.println <| "Couldn't deserialize Lean code block while rendering TeX: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        match FromJson.fromJson? cfgJson with
        | .error err =>
          IO.println <| "Couldn't deserialize Lean code block config while rendering TeX: " ++ err
          pure .empty
        | .ok (_cfg : CodeConfig) =>
          let i := hl.indentation
          let hl := hl.deIndent i
          hl.toTeX
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let .arr #[cfgJson, hlJson, _] := data
        | reportError "Expected four-element JSON for Lean code"
          pure .empty
      match FromJson.fromJson? hlJson with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code block while rendering HTML: " ++ err
        pure .empty
      | .ok (hl : Highlighted) =>
        match FromJson.fromJson? cfgJson with
        | .error err =>
          reportError <| "Couldn't deserialize Lean code block config while rendering HTML: " ++ err
          pure .empty
        | .ok (cfg : CodeConfig) =>
          let i := hl.indentation
          let hl := hl.deIndent i
          withReader
            ({ · with
              codeOptions.inlineProofStates := cfg.showProofStates, codeOptions.definitionsAsTargets := cfg.defSite.getD false }) <|
            hl.inlineHtml (g := AnyStem) "examples"

block_extension Block.leanOutput
    (message : Highlighted.Message) (summarize : Bool := false) (expandTraces : List Name := [])
    via withHighlighting where
  data := ToJson.toJson (message, summarize, expandTraces)
  traverse _ _ _ := do
    pure none
  toTeX :=
    open Verso.Output.TeX in
    open Verso.Doc.TeX in
    some <| fun _ _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering HTML: " ++ err
        pure .empty
      | .ok ((msg, _summarize, _expandTraces) : Highlighted.Message × Bool × List Name) =>
        msg.toTeX
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering HTML: " ++ err
        pure .empty
      | .ok ((msg, summarize, expandTraces) : Highlighted.Message × Bool × List Name) =>
        codeBlock .leanOutput <$> msg.blockHtml summarize expandTraces (g := AnyStem)


inline_extension Inline.leanOutput
    (message : Highlighted.Message) (plain : Bool) (expandTraces : List Name)
    via withHighlighting where
  data := ToJson.toJson (message, plain, expandTraces)
  traverse _ _ _ := do
    pure none
  toTeX :=
    open Verso.Output.TeX in
    some <| fun _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering TeX: " ++ err
        pure .empty
      | .ok ((txt, plain, expandTraces) : Highlighted.Message × Bool × List Name) =>
        if plain then
          txt.toTeXInlinePlain expandTraces
        else
          txt.toTeX expandTraces
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      match FromJson.fromJson? data with
      | .error err =>
        reportError <| "Couldn't deserialize Lean code while rendering HTML: " ++ err
        pure .empty
      | .ok ((txt, plain, expandTraces) : Highlighted.Message × Bool × List Name) =>
        if plain then pure html%{<code>{txt.toString}</code>}
        else txt.toHtml expandTraces (g := AnyStem)

open Verso.Code.External

instance {g : Genre} [StemGenre g] : ExternalCode g where
  leanInline hl cfg :=
    .other (StemGenre.ofInline (Inline.lean hl cfg)) #[]
  leanBlock hl cfg :=
    .other (StemGenre.ofBlock (Block.lean hl cfg)) #[]
  leanOutputInline message plain (expandTraces : List Name := []) :=
    .other (StemGenre.ofInline (Inline.leanOutput message plain (expandTraces := expandTraces))) #[]
  leanOutputBlock message (summarize : Bool := false) (expandTraces : List Name := []) :=
    .other
      (StemGenre.ofBlock (Block.leanOutput message (summarize := summarize) (expandTraces := expandTraces)))
      #[]
