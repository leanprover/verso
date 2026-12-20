/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoStem.Html.AssetFiles

public section

namespace Verso.Genre.Manual

export Stem (AssetFile AssetFiles)

export Stem (AssetFiles.empty AssetFiles.insert AssetFiles.insertMany AssetFiles.ofArray AssetFiles.ofList
  AssetFiles.versions AssetFiles.entries AssetFiles.union AssetFiles.conflicts AssetFiles.toArray
  AssetFiles.toList AssetFiles.get? AssetFiles.size AssetFiles.isEmpty AssetFiles.contains AssetFiles.fold
  AssetFiles.all AssetFiles.any)
