/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Data.Json
public import MultiVerso.InternalId
public import MultiVerso.NameMap
public import Verso.BEq
public import Verso.Instances

set_option doc.verso true

public section

open Lean (Name Json ToJson FromJson)
open Verso.Multi
open Verso.BEq

namespace Verso.Stem

private partial def cmpJson : (j1 j2 : Json) → Ordering
  | .null, .null => .eq
  | .null, _ => .lt
  | _, .null => .gt
  | .bool b1, .bool b2 => Ord.compare b1 b2
  | .bool _, _ => .lt
  | _, .bool _ => .gt
  | .str s1, .str s2 => Ord.compare s1 s2
  | .str _, _ => .lt
  | _, .str _ => .gt
  | .num n1, .num n2 => Ord.compare n1 n2
  | .num _, _ => .lt
  | _, .num _ => .gt
  | .arr xs, .arr ys =>
    Ord.compare xs.size ys.size |>.then (Id.run do
      for x in xs, y in ys do
        let o := cmpJson x y
        if o != .eq then return o
      .eq)
  | .arr _, _ => .lt
  | _, .arr _ => .gt
  | .obj o1, .obj o2 =>
    let k1 := o1.toArray.qsort (·.1 < ·.1)
    let k2 := o2.toArray.qsort (·.1 < ·.1)
    Ord.compare k1.size k2.size |>.then (Id.run do
      for ⟨kx, x⟩ in k1, ⟨ky, y⟩ in k2 do
        let o := Ord.compare kx ky |>.then (cmpJson x y)
        if o != .eq then return o
      .eq)

/--
A custom block. The {name (full := Block.name)}`name` field should correspond to an entry in the block descriptions table.
-/
structure Block where
  /-- A unique name that identifies the block. -/
  name : Name := by exact decl_name%
  /-- A unique ID, assigned during traversal. -/
  id : Option InternalId := none
  /--
  Data saved by elaboration, potentially updated during traversal, and used to render output. This
  is the primary means of communicating information about a block between phases.
  -/
  data : Json := Json.null
  /--
  A registry for properties that can be used to create ad-hoc protocols for coordination between
  block elements in extensions.
  -/
  properties : NameMap String := {}
deriving ToJson, FromJson

section
open scoped Verso.Instances
deriving instance Repr for Block
end


instance : BEq Block where
  beq
    | ⟨n1, i1, d1, p1⟩, ⟨n2, i2, d2, p2⟩ =>
      n1 == n2 &&
      i1 == i2 &&
      ptrEqThen' d1 d2 (· == ·) &&
      ptrEqThen' p1 p2 fun x y =>
        x.size == y.size && x.all (fun k v => y[k.toName]? |>.isEqSome v)

instance : Hashable Block where
  hash
    | ⟨n, i, d, p⟩ =>
      letI : Ord (Name × String) := Ord.lex ⟨Name.quickCmp⟩ inferInstance
      mixHash (hash n) <|
      mixHash (hash i) <|
      mixHash (hash d) <|
      hash <| p.toArray.qsort fun ⟨x, s1⟩ ⟨y, s2⟩ =>
        x.quickCmp y |>.then (compare s1 s2) |>.isLT

/--
A custom inline. The {name (full := Inline.name)}`name` field should correspond to an entry in the
block descriptions table.
-/
structure Inline where
  /-- A unique name that identifies the inline. -/
  name : Name := by exact decl_name%
  /-- The internal unique ID, which is automatically assigned during traversal. -/
  id : Option InternalId := none
  /--
  Data saved by elaboration, potentially updated during traversal, and used to render output. This
  is the primary means of communicating information about a block between phases.
  -/
  data : Json := Json.null
deriving BEq, Hashable, ToJson, FromJson

section
open scoped Verso.Instances
deriving instance Repr for Inline
end


instance : Ord Inline where
  compare i1 i2 := private
    i1.name.cmp i2.name |>.then (Ord.compare i1.id i2.id) |>.then (cmpJson i1.data i2.data)
