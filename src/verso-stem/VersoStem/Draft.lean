/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Lean.Data.Json
import Lean.Data.Json.FromToJson
import Std.Data.HashMap
import Std.Data.HashSet

import Verso.Doc.ArgParse
import Verso.Doc.Elab
public import Verso.Doc.Elab.Monad
public meta import Verso.Doc.Elab.Inline
public meta import Verso.Doc.Elab.Block
meta import Verso.Doc.Elab.Monad
public import VersoStem.Extension

open Verso.ArgParse
open Verso.Doc.Elab
open Lean (ToJson FromJson)
open Std (HashMap HashSet)

public section

namespace Verso.Stem

/-- Removes all parts that are specified as draft-only. -/
partial def removeDraftParts [IsStemPartMetadata α] (part : Lean.Doc.Part i b α) : Lean.Doc.Part i b α :=
  let sub := part.subParts.filter fun p =>
    if let some «meta» := p.metadata then
      !(IsStemPartMetadata.toStemPartMetadata «meta»).draft
    else true
  {part with subParts := sub.map removeDraftParts }

inline_extension Inline.draft where
  traverse _id _data _contents := do
    if (← isDraft) then
      pure none
    else
      pure (some <| .concat #[])
  toTeX :=
    some <| fun go _ _ content => do
      content.mapM go
  toHtml :=
    open Verso.Output.Html in
    some <| fun go _ _ content => do
      content.mapM go

block_extension Block.draft where
  traverse _id _data _contents := do
    if (← isDraft) then
      pure none
    else
      pure (some <| .concat #[])
  toTeX :=
    some <| fun _ goB _ _ content => do
      content.mapM goB
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      content.mapM goB

/-- Hide draft-only content when in not in draft mode -/
@[role]
meta def draft : RoleExpanderOf Unit
  | (), contents => do
    ``(Verso.Doc.Inline.other Inline.draft #[$[$(← contents.mapM elabInline)],*])

/-- Hide draft-only content when in not in draft mode -/
@[directive draft]
meta def draftBlock : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    return Incremental.elabChildrenThen contents fun xs => ``(Verso.Doc.Block.other Block.draft $xs)
