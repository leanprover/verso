/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Doc
public import VersoStem.Basic
public import VersoStem.Traverse

set_option doc.verso true

public section

open Lean (ToJson FromJson)
open Verso.Doc
open Verso.Stem

namespace Verso.Stem

/--
States that a genre uses STEM's blocks and inlines.

A genre with an instance gets the instances that STEM provides for every STEM genre. The instance
for a genre {lit}`G` is {lit}`instance : StemGenre G := ⟨rfl, rfl⟩`.
-/
class StemGenre (g : Genre) : Prop where
  /-- The genre's blocks are STEM's blocks. -/
  block : g.Block = Stem.Block
  /-- The genre's inlines are STEM's inlines. -/
  inline : g.Inline = Stem.Inline

variable {g : Genre} [h : StemGenre g]

instance : BEq (Genre.Block g) := h.block ▸ inferInstanceAs (BEq Stem.Block)
instance : BEq (Genre.Inline g) := h.inline ▸ inferInstanceAs (BEq Stem.Inline)

instance : Ord (Genre.Inline g) := h.inline ▸ inferInstanceAs (Ord Stem.Inline)

instance : Hashable (Genre.Block g) := h.block ▸ inferInstanceAs (Hashable Stem.Block)
instance : Hashable (Genre.Inline g) := h.inline ▸ inferInstanceAs (Hashable Stem.Inline)

instance : Repr (Genre.Block g) := h.block ▸ inferInstanceAs (Repr Stem.Block)
instance : Repr (Genre.Inline g) := h.inline ▸ inferInstanceAs (Repr Stem.Inline)

instance : ToJson (Genre.Block g) := h.block ▸ inferInstanceAs (ToJson Stem.Block)
instance : ToJson (Genre.Inline g) := h.inline ▸ inferInstanceAs (ToJson Stem.Inline)

instance : FromJson (Genre.Block g) := h.block ▸ inferInstanceAs (FromJson Stem.Block)
instance : FromJson (Genre.Inline g) := h.inline ▸ inferInstanceAs (FromJson Stem.Inline)

/-- Converts a STEM block to the genre's blocks. -/
def StemGenre.ofBlock (b : Stem.Block) : Genre.Block g := h.block ▸ b

/-- Converts a STEM inline to the genre's inlines. -/
def StemGenre.ofInline (i : Stem.Inline) : Genre.Inline g := h.inline ▸ i

/-- Converts one of the genre's blocks to a STEM block. -/
def StemGenre.toBlock (b : Genre.Block g) : Stem.Block := h.block ▸ b

/-- Converts one of the genre's inlines to a STEM inline. -/
def StemGenre.toInline (i : Genre.Inline g) : Stem.Inline := h.inline ▸ i

/--
Converts a document inline from one STEM genre to another.

Every STEM genre has STEM's inlines, so the conversion leaves the inline unchanged.
-/
def StemGenre.castInline {g₁ g₂ : Genre} [h₁ : StemGenre g₁] [h₂ : StemGenre g₂]
    (i : Doc.Inline g₁) : Doc.Inline g₂ :=
  cast (by simp only [Doc.Inline, h₁.inline, h₂.inline]) i

/--
Converts a document block from one STEM genre to another.

Every STEM genre has STEM's blocks and inlines, so the conversion leaves the block unchanged.
-/
def StemGenre.castBlock {g₁ g₂ : Genre} [h₁ : StemGenre g₁] [h₂ : StemGenre g₂]
    (b : Doc.Block g₁) : Doc.Block g₂ :=
  cast (by simp only [Doc.Block, h₁.inline, h₁.block, h₂.inline, h₂.block]) b

instance {g₁ g₂ : Genre} [StemGenre g₁] [StemGenre g₂] {i : Doc.Inline g₁} :
    CoeDep (Doc.Inline g₁) i (Doc.Inline g₂) where
  coe := StemGenre.castInline i

instance {g₁ g₂ : Genre} [StemGenre g₁] [StemGenre g₂] {b : Doc.Block g₁} :
    CoeDep (Doc.Block g₁) b (Doc.Block g₂) where
  coe := StemGenre.castBlock b
