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
public meta import Verso.Doc.Elab.Inline
meta import Verso.Doc.Elab.Monad
public import VersoArticle.Basic
public meta import VersoArticle.Edition

open Verso.ArgParse
open Verso.Doc.Elab
open Verso.Stem
open Verso.Doc (Part)
open Lean (fromJson? toJson)

set_option doc.verso true

public section

namespace Verso.Genre.Article

/--
Content that only some editions include, which is written with the {lit}`only` directive. Its data is
the {name}`Condition` that selects the editions.
-/
def Block.only : Stem.Block := {}

/--
Text that only some editions include, which is written with the {lit}`only` role. Its data is the
{name}`Condition` that selects the editions.
-/
def Inline.only : Stem.Inline := {}

/--
Renders its contents. Editions that don't match the condition have no {name}`Block.only` blocks left
when they are rendered.
-/
@[block_extension Block.only (genre := Article)]
def Block.only.descr : BlockDescr where
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => do pure (.seq (← content.mapM goB))
  toHtml := some fun _ goB _ _ content => do pure (.seq (← content.mapM goB))

/--
Renders its contents. Editions that don't match the condition have no {name}`Inline.only` text left
when they are rendered.
-/
@[inline_extension Inline.only (genre := Article)]
def Inline.only.descr : InlineDescr where
  traverse _ _ _ := pure none
  toTeX := some fun go _ _ content => do pure (.seq (← content.mapM go))
  toHtml := some fun go _ _ content => do pure (.seq (← content.mapM go))

/-- The condition of a {name}`Block.only` block or {name}`Inline.only` text. -/
private def conditionOf (data : Lean.Json) : Condition :=
  (fromJson? data).toOption.getD {}

/-- Removes the conditional text that an edition leaves out from some inline content. -/
partial def inlinesForEdition (edition : Edition) (inlines : Array (Doc.Inline Article)) :
    Array (Doc.Inline Article) :=
  inlines.filterMap fun
    | .other i content =>
      if i.name == ``Inline.only && !(conditionOf i.data).matches edition then none
      else some (.other i (inlinesForEdition edition content))
    | .emph content => some (.emph (inlinesForEdition edition content))
    | .bold content => some (.bold (inlinesForEdition edition content))
    | .link content url => some (.link (inlinesForEdition edition content) url)
    | .footnote name content => some (.footnote name (inlinesForEdition edition content))
    | .concat content => some (.concat (inlinesForEdition edition content))
    | i => some i

/-- Removes the conditional content that an edition leaves out from some blocks. -/
partial def blocksForEdition (edition : Edition) (blocks : Array (Doc.Block Article)) :
    Array (Doc.Block Article) :=
  blocks.filterMap fun
    | .other b content =>
      if b.name == ``Block.only && !(conditionOf b.data).matches edition then none
      else some (.other b (blocksForEdition edition content))
    | .para content => some (.para (inlinesForEdition edition content))
    | .ul items => some (.ul (items.map fun i => { i with contents := blocksForEdition edition i.contents }))
    | .ol start items =>
      some (.ol start (items.map fun i => { i with contents := blocksForEdition edition i.contents }))
    | .dl items =>
      some (.dl (items.map fun i =>
        { term := inlinesForEdition edition i.term, desc := blocksForEdition edition i.desc }))
    | .blockquote content => some (.blockquote (blocksForEdition edition content))
    | .concat content => some (.concat (blocksForEdition edition content))
    | b => some b

/--
Rewrites the article content for an edition.

This omits the {lit}`only` blocks, inlines, and parts whose conditions aren't satisfied by the
edition. If the edition is anonymous, the authors are replaced with a placeholder.
-/
partial def forEdition (edition : Edition) (part : Part Article) : Part Article :=
  { part with
    metadata := part.metadata.map fun md =>
      if edition.anonymous && !md.authors.isEmpty then { md with authors := [anonymousAuthor] }
      else md
    title := inlinesForEdition edition part.title
    content := blocksForEdition edition part.content
    subParts := part.subParts.filterMap fun p =>
      if (p.metadata.map (·.only.matches edition)).getD true then some (forEdition edition p)
      else none }

/--
The arguments of the {lit}`only` directive and role: {lit}`name` any number of times for the editions
that match, flags such as {lit}`-anonymous` for the values of flags, and other named arguments for the
values of string-valued properties.
-/
structure ConditionArgs where
  /-- The arguments, in order. -/
  args : Array Doc.Arg

meta instance : FromArgs ConditionArgs DocElabM where
  fromArgs := ConditionArgs.mk <$> .remaining

/--
Builds the condition that some arguments describe. A property given more than once, as a flag or a
named argument, is an error.
-/
meta def ConditionArgs.toCondition (args : ConditionArgs) : DocElabM Condition := do
  let mut condition : Condition := {}
  let mut seen : Lean.NameSet := {}
  for arg in args.args do
    match arg with
    | .anon v =>
      throwErrorAt v.syntax
        "Expected a named argument or a flag, such as `(format := \"TeX\")` or `-anonymous`."
    | .named _ x v =>
      if x.getId == `name then
        let edition ← match v with
          | .str s => pure s.getString
          | .name y => pure y.getId.toString
          | .num n => throwErrorAt n "Expected the name of an edition."
        condition := { condition with names := condition.names ++ [edition] }
      else
        if seen.contains x.getId then
          throwErrorAt x "The property `{x.getId}` is given more than once."
        seen := seen.insert x.getId
        let .str s := v
          | throwErrorAt v.syntax
              "Expected a string. A flag is written `+{x.getId}` or `-{x.getId}`."
        condition := { condition with strings := condition.strings ++ [(x.getId, s.getString)] }
    | .flag _ x value =>
      if x.getId == `name then
        throwErrorAt x "`name` takes the name of an edition, as in `(name := acm)`."
      if seen.contains x.getId then
        throwErrorAt x "The property `{x.getId}` is given more than once."
      seen := seen.insert x.getId
      condition := { condition with flags := condition.flags ++ [(x.getId, value)] }
  return condition

/--
Includes its contents only in the editions that match its arguments.

Each {lit}`(name := x)` specifies an edition in which the content should be included. With no names,
the content may be in all editions; if any are provided, then only the provided ones include the
content.

Flags such as {lit}`+anonymous` or {lit}`-anonymous` mean that the content is only included in
editions with a matching value.

Named arguments other than {lit}`name`, such as {lit}`(format := "TeX")`, require that value of a
string-valued property. The content is included only in editions for which all flags and property
values match.
-/
@[role]
meta def only : RoleExpanderOf ConditionArgs
  | args, contents => do
    let condition ← args.toCondition
    `(Verso.Doc.Inline.other { Inline.only with data := Lean.toJson $(Lean.quote condition) }
        #[$[$(← contents.mapM elabInline)],*])

/--
Includes its contents only in the editions that match its arguments.

Each {lit}`(name := x)` specifies an edition in which the content should be included. With no names,
the content may be in all editions; if any are provided, then only the provided ones include the
content.

Flags such as {lit}`+anonymous` or {lit}`-anonymous` mean that the content is only included in
editions with a matching value.

Named arguments other than {lit}`name`, such as {lit}`(format := "TeX")`, require that value of a
string-valued property. The content is included only in editions for which all flags and property
values match.
-/
@[directive only]
meta def onlyBlock : DirectiveExpanderOf ConditionArgs
  | args, contents => do
    let condition ← args.toCondition
    `(Verso.Doc.Block.other { Block.only with data := Lean.toJson $(Lean.quote condition) }
        #[$[$(← contents.mapM elabBlock)],*])
