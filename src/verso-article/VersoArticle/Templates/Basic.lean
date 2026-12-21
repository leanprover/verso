/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoArticle.Basic
public import VersoArticle.Edition

set_option doc.verso true

public section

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

/-- Article templates by their declaration names. -/
abbrev Templates := Lean.NameMap Template
