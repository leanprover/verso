/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Verso.Doc.ArgParse
import Verso.Doc.Elab
public import Verso.Doc.Elab.Monad
public meta import Verso.Doc.Elab.Block
meta import Verso.Doc.Elab.Monad
meta import Verso.Instances
public import VersoArticle.Basic

open Verso.ArgParse
open Verso.Doc.Elab
open Verso.Stem
open Verso.Doc (Part)
open Lean (fromJson? toJson)

set_option doc.verso true

public section

namespace Verso.Genre.Article

/--
The article's abstract, which is written with the {lit}`abstract` directive. Its data is the source
location of the directive, as a {name}`Verso.SourceLoc`.
-/
def Block.abstract : Stem.Block := {}

/--
The abstract renders as LaTeX's {lit}`abstract` environment, and as a section with the class
{lit}`abstract` in HTML. In HTML, the section starts with a heading that says “Abstract”.
-/
@[block_extension Block.abstract (genre := Article)]
def Block.abstract.descr : BlockDescr where
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => open Verso.Output.TeX in do
    pure \TeX{\begin{abstract} \Lean{← content.mapM goB} \end{abstract}}
  toHtml := some fun _ goB _ _ content => do
    pure <| .element "section" #[("class", "abstract"), ("aria-labelledby", "abstract-label")]
      (.element "h2" #[("id", "abstract-label")] (.text "Abstract") ++ .ofArray (← content.mapM goB))

/-- Checks whether a block is an abstract. -/
def isAbstract : Doc.Block Article → Bool
  | .other b _ => b.name == ``Block.abstract
  | _ => false

/-- The source location of an abstract's directive. -/
def abstractLoc? : Doc.Block Article → Option Verso.SourceLoc
  | .other b _ => (fromJson? b.data).toOption
  | _ => none

/--
Takes the abstract from the start of an article's text, returning it and the rest of the article.
Returns {name}`none` when the text doesn't start with an abstract.

{lit}`concat` blocks at the start of the text are flattened.
-/
partial def extractAbstract (doc : Part Article) : Option (Doc.Block Article × Part Article) := do
  let (abstract, rest) ← go doc.content.toList
  return (abstract, { doc with content := rest.toArray })
where
  go : List (Doc.Block Article) → Option (Doc.Block Article × List (Doc.Block Article))
    | b :: bs =>
      if isAbstract b then some (b, bs)
      else match b with
        | .concat inner => go (inner.toList ++ bs)
        | _ => none
    | [] => none

/-- Finds every abstract in a part and its subparts, at any depth. -/
partial def findAbstracts (part : Part Article) : Array (Doc.Block Article) :=
  part.subParts.foldl (fun acc p => acc ++ findAbstracts p) (part.content.foldl inBlock #[])
where
  inBlock (acc : Array (Doc.Block Article)) : Doc.Block Article → Array (Doc.Block Article)
    | b@(.other _ bs) => bs.foldl inBlock (if isAbstract b then acc.push b else acc)
    | .ul items | .ol _ items => items.foldl (fun acc i => i.contents.foldl inBlock acc) acc
    | .dl items => items.foldl (fun acc i => i.desc.foldl inBlock acc) acc
    | .blockquote bs | .concat bs => bs.foldl inBlock acc
    | _ => acc

/--
Reports an error for each abstract that isn't at the start of the article's text, at the location of
its directive.
-/
def reportMisplacedAbstracts [Monad m] [MonadBuildLog m] (doc : Part Article) : m Unit := do
  let rest := (extractAbstract doc).map (·.2) |>.getD doc
  for a in findAbstracts rest do
    reportError (loc := abstractLoc? a)
      "An article's abstract must be at the start of its text, before any other text or sections."

open Lean in
/--
Marks its contents as the article's abstract, which must be at the start of the article's text.
Templates place the abstract where their document class requires it.
-/
@[directive]
meta def abstract : DirectiveExpanderOf Unit
  | (), contents => do
    -- Elaboration runs in the project's directory, so a file inside it is recorded relative to it.
    let file ← getFileName
    let projectDir := (← IO.currentDir).toString ++ System.FilePath.pathSeparator.toString
    let file := if file.startsWith projectDir then (file.drop projectDir.length).toString else file
    let range? := (← getFileMap).utf8RangeToLspRange <$> (← getRef).getRange?
    `(Verso.Doc.Block.other
        { Block.abstract with
          data := toJson ({ file := $(quote file), span := ($(quote range?) : Option Lean.Lsp.Range) } :
            Verso.SourceLoc) }
        #[$[$(← contents.mapM elabBlock)],*])
