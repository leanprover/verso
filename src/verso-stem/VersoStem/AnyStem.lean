/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Doc
public import Verso.Doc.Html
public import Verso.Doc.TeX
public import VersoStem.Basic
public import VersoStem.StemGenre
public import VersoStem.Traverse

set_option doc.verso true

public section

open Lean (ToJson FromJson)
open Verso.Doc
open Verso.Stem

namespace Verso.Genre

/--
The minimal STEM genre, with STEM's own part metadata.

Every STEM genre has the same blocks, inlines, traversal context, and traversal state, so code that
is written against {name}`AnyStem` works in every STEM genre. Block and inline extensions are
written against it.
-/
@[expose]
def AnyStem : Genre where
  PartMetadata := Stem.PartMetadata
  Block := Stem.Block
  Inline := Stem.Inline
  TraverseContext := Stem.TraverseContext
  TraverseState := Stem.TraverseState

instance : StemGenre AnyStem := ⟨rfl, rfl⟩

instance : BEq (Genre.PartMetadata AnyStem) := inferInstanceAs (BEq Stem.PartMetadata)
instance : Hashable (Genre.PartMetadata AnyStem) := inferInstanceAs (Hashable Stem.PartMetadata)
instance : Repr (Genre.PartMetadata AnyStem) := inferInstanceAs (Repr Stem.PartMetadata)
instance : ToJson (Genre.PartMetadata AnyStem) := inferInstanceAs (ToJson Stem.PartMetadata)
instance : FromJson (Genre.PartMetadata AnyStem) := inferInstanceAs (FromJson Stem.PartMetadata)

instance : IsStemPartMetadata (Genre.PartMetadata AnyStem) :=
  inferInstanceAs (IsStemPartMetadata Stem.PartMetadata)

instance : TraversePart AnyStem where
  inPart p := (·.inPart p)

instance : TraverseBlock AnyStem where
  inBlock b := (·.inBlock b)
