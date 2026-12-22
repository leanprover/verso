/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Basic
public import VersoArticle.Edition
public import VersoStem.Citation.Cite

set_option doc.verso true

public section

open Lean (Name)
open Verso.Doc (Part)
open Verso.Stem

namespace Verso.Genre.Article

/-- The monad in which templates build their editions. -/
abbrev BuildM := ReaderT ExtensionImpls (BuildLogT IO)

/--
A template renders an article in a particular form, such as a web page, the LaTeX of a publisher's
class, or an e-book.

Templates are registered with the {lit}`article_template` attribute.
-/
structure Template where
  /--
  Builds an edition of the traversed article into the output directory, returning the path of the
  build product.
  -/
  build : Edition → Part Article → TraverseState → (outDir : System.FilePath) → BuildM System.FilePath
  /--
  Where the captions of each counter's numbered blocks go in the template's editions. Counters that
  aren't listed fall back to their kind's placement.
  -/
  captionPlacements : Lean.NameMap CaptionPlacement := {}
  /--
  How citations and the bibliography are rendered in an edition, or why the edition's options are
  invalid.
  -/
  citations : Edition → Except String Citation.Renderer := fun _ => .ok .default
  /--
  The heading of the bibliography section that an edition gets when it cites works.

  A template that places its renderer's bibliography command itself gives {lean}`none`.
  -/
  bibliographySection : Edition → Option String := fun _ => some "References"

/-- Article templates by their declaration names. -/
abbrev Templates := Lean.NameMap Template
