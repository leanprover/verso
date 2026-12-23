/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.ToExpr
public import Lean.Data.Json
public import Verso.Doc

set_option doc.verso true

/-!
The rich text of references.

The text of a reference's fields, such as its title, is made of document inlines in the
{lit}`RefText` genre. The genre has no blocks, and its own inlines cover what bibliographies need
beyond Verso's inlines.
-/

namespace Verso.Stem

open Lean (ToJson FromJson ToExpr Expr mkApp mkApp2 mkApp3 mkConst)
open Verso.Doc

public section

/-- The inlines that rich text in references has beyond Verso's own. -/
inductive RefText.Inline where
  /-- Text whose letter case is preserved by citation styles, such as a proper noun in a title. -/
  | nocase
  /-- Raised text, as in ordinals. -/
  | superscript
  /-- Lowered text, as in chemical formulas. -/
  | subscript
  /-- Text in small capitals. -/
  | smallCaps
deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited, ToJson, FromJson, ToExpr

/-- The genre of the rich text in references. -/
@[expose]
def RefText : Genre where
  PartMetadata := Empty
  Block := Empty
  Inline := RefText.Inline
  TraverseContext := Unit
  TraverseState := Unit

instance : BEq (Genre.Inline RefText) := inferInstanceAs (BEq RefText.Inline)
instance : Hashable (Genre.Inline RefText) := inferInstanceAs (Hashable RefText.Inline)
instance : Ord (Genre.Inline RefText) := inferInstanceAs (Ord RefText.Inline)
instance : Repr (Genre.Inline RefText) := inferInstanceAs (Repr RefText.Inline)
instance : ToJson (Genre.Inline RefText) := inferInstanceAs (ToJson RefText.Inline)
instance : FromJson (Genre.Inline RefText) := inferInstanceAs (FromJson RefText.Inline)
instance : Inhabited (Genre.Inline RefText) := inferInstanceAs (Inhabited RefText.Inline)

/-- Rich text in references. -/
abbrev RefText.Text := Doc.Inline RefText

namespace RefText

/-- Plain text. -/
def text (s : String) : Text := .text s

instance : Coe String Text := ⟨text⟩

instance : Inhabited Text := ⟨.empty⟩

/-- An array literal with elements of a type, for {name}`ToExpr`. -/
def arrayExpr (ty : Expr) (elems : Array Expr) : Expr :=
  elems.foldl (init := mkApp (mkConst ``Array.empty [Lean.Level.zero]) ty) fun acc e =>
    mkApp3 (mkConst ``Array.push [Lean.Level.zero]) ty acc e

/-- The expression for a math mode. -/
def mathModeExpr : Lean.Doc.MathMode → Expr
  | .inline => mkConst ``Lean.Doc.MathMode.inline
  | .display => mkConst ``Lean.Doc.MathMode.display

/-- The expression for the type of rich text. -/
def textTypeExpr : Expr :=
  mkApp (mkConst ``Lean.Doc.Inline [Lean.Level.zero])
    (mkApp (mkConst ``Genre.Inline) (mkConst ``RefText))

/-- The expression that builds rich text. -/
partial def textExpr (t : Text) : Expr :=
  let ctor (c : Lean.Name) :=
    mkApp (mkConst c [Lean.Level.zero]) (mkApp (mkConst ``Genre.Inline) (mkConst ``RefText))
  let arr (xs : Array Text) : Expr := arrayExpr textTypeExpr (xs.map textExpr)
  match t with
  | .text s => mkApp (ctor ``Lean.Doc.Inline.text) (ToExpr.toExpr s)
  | .emph xs => mkApp (ctor ``Lean.Doc.Inline.emph) (arr xs)
  | .bold xs => mkApp (ctor ``Lean.Doc.Inline.bold) (arr xs)
  | .code s => mkApp (ctor ``Lean.Doc.Inline.code) (ToExpr.toExpr s)
  | .math m s => mkApp2 (ctor ``Lean.Doc.Inline.math) (mathModeExpr m) (ToExpr.toExpr s)
  | .linebreak s => mkApp (ctor ``Lean.Doc.Inline.linebreak) (ToExpr.toExpr s)
  | .link xs url => mkApp2 (ctor ``Lean.Doc.Inline.link) (arr xs) (ToExpr.toExpr url)
  | .footnote n xs => mkApp2 (ctor ``Lean.Doc.Inline.footnote) (ToExpr.toExpr n) (arr xs)
  | .image alt url => mkApp2 (ctor ``Lean.Doc.Inline.image) (ToExpr.toExpr alt) (ToExpr.toExpr url)
  | .concat xs => mkApp (ctor ``Lean.Doc.Inline.concat) (arr xs)
  | .other i xs =>
    mkApp2 (ctor ``Lean.Doc.Inline.other) (ToExpr.toExpr (show RefText.Inline from i)) (arr xs)

instance : ToExpr Text where
  toExpr := textExpr
  toTypeExpr := textTypeExpr

/--
Puts rich text in normal form.

Nested concatenations are flattened, adjacent text is joined, and empty text and empty elements of
{name}`RefText` are removed. A
concatenation of one element is that element. Equal text in normal form is equal as a value.
-/
partial def normalize (t : Text) : Text :=
  match t with
  | .concat xs => single (flat xs)
  | .emph xs => .emph (flat xs)
  | .bold xs => .bold (flat xs)
  | .link xs url => .link (flat xs) url
  | .footnote n xs => .footnote n (flat xs)
  | .other i xs => .other i (flat xs)
  | t => t
where
  /-- The normal form of the elements of a sequence. -/
  flat (xs : Array Text) : Array Text :=
    xs.foldl (init := #[]) fun out x =>
      match normalize x with
      | .concat ys => ys.foldl push out
      | y => push out y
  push (out : Array Text) (x : Text) : Array Text :=
    match out.back?, x with
    | _, .text "" => out
    | _, .other _ #[] => out
    | some (.text a), .text b => out.pop.push (.text (a ++ b))
    | _, _ => out.push x
  single (xs : Array Text) : Text :=
    match xs with
    | #[x] => x
    | xs => .concat xs

/-- Joins rich text into one value in normal form. -/
def join (xs : Array Text) : Text := normalize (.concat xs)

/--
Describes each part of rich text that references can't contain.

Rich text in references doesn't have footnotes, images or line breaks.
-/
partial def problems (t : Text) : Array String :=
  match t with
  | .footnote .. => #["a footnote"]
  | .image .. => #["an image"]
  | .linebreak .. => #["a line break"]
  | .emph xs | .bold xs | .concat xs | .link xs _ | .other _ xs => xs.flatMap problems
  | .text .. | .code .. | .math .. => #[]

/-- The text without markup. Math is its source. -/
partial def plain (t : Text) : String :=
  match t with
  | .text s | .code s | .math _ s | .linebreak s => s
  | .image alt _ => alt
  | .emph xs | .bold xs | .concat xs | .link xs _ | .other _ xs | .footnote _ xs =>
    xs.foldl (init := "") fun out x => out ++ plain x

/-- Checks whether rich text has no characters. -/
def isEmpty (t : Text) : Bool := (plain t).isEmpty

end RefText

/--
A genre whose inline elements can show rich text from references.

The genre converts each element that is specific to {name}`RefText`, given its converted content.
-/
class EmbedRefText (g : Genre) where
  /-- Converts an element that is specific to {name}`RefText`. -/
  embedOther : RefText.Inline → Array (Doc.Inline g) → Doc.Inline g

namespace RefText

/-- Converts rich text to the inline elements of a genre. -/
partial def embed {g : Genre} [EmbedRefText g] (t : Text) : Doc.Inline g :=
  match t with
  | .text s => .text s
  | .code s => .code s
  | .math m s => .math m s
  | .linebreak s => .linebreak s
  | .image alt url => .image alt url
  | .emph xs => .emph (xs.map embed)
  | .bold xs => .bold (xs.map embed)
  | .concat xs => .concat (xs.map embed)
  | .link xs url => .link (xs.map embed) url
  | .footnote n xs => .footnote n (xs.map embed)
  | .other i xs => EmbedRefText.embedOther i (xs.map embed)

end RefText
