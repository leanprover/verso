/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Doc.Elab
public meta import Verso.Doc.Elab.Monad
public meta import Lean.Meta.Eval
public import VersoStem.Citation.Cite
import VersoUtil.Strings
public meta import VersoStem.Citation.Cite
public meta import VersoStem.Citation.Resolve
public meta import VersoStem.BibTeX.Entries

set_option doc.verso true

namespace Verso.Stem
open Verso.Strings (intercalate)

open Lean Elab Meta Term
open Verso.Doc Elab
open Verso.ArgParse
open Verso.Stem.Citation

namespace Citation

/-- The types that have a {name}`ToReference` instance, by their head constants. -/
meta def citableTypes (env : Environment) : NameSet :=
  (instanceExtension.getState env).instanceNames.fold (init := NameSet.empty.insert ``Reference)
    fun out inst _ =>
      match env.find? inst with
      | some info =>
        let type := info.type.getForallBody
        if type.isAppOfArity ``ToReference 1 then
          match type.appArg!.getAppFn.constName? with
          | some head => out.insert head
          | none => out
        else
          out
      | none => out

private meta unsafe def evalReferenceUnsafe (e : Expr) : MetaM (Reference × Array String) := do
  evalExpr (Reference × Array String) (← inferType e) e

@[implemented_by evalReferenceUnsafe]
private meta opaque evalReference (e : Expr) : MetaM (Reference × Array String)

/--
Reports the problems of a reference that is written in Lean.

A reference that can't be evaluated isn't checked.
-/
meta def checkReference (stx : Syntax) (decl : Name) (convert : Bool) : MetaM Unit := do
  let value := Lean.mkConst decl
  let e ←
    if convert then
      mkAppM ``Prod.mk #[
        ← mkAppM ``ToReference.toReference #[value],
        ← mkAppM ``ToReference.problems #[value]
      ]
    else
      mkAppM ``Prod.mk #[value, ← mkArrayLit (Lean.mkConst ``String) []]
  let some (reference, problems) ← (try some <$> evalReference e catch _ => pure none)
    | return
  for p in problems do
    logErrorAt stx m!"'{decl}' can't be cited: {p}. Rewrite it as a `Verso.Stem.Reference`."
  for field in reference.missingFields do
    logWarningAt stx m!"The reference '{decl}' lacks its {field}"
  for p in reference.textProblems do
    logWarningAt stx m!"The reference '{decl}': {p}"

/--
Warns that a citation refers to an entry that {lit}`bibtex_database` couldn't read completely. The
warning's hint adds the flag that allows the entry to the citation.
-/
meta def warnImportErrors (arg : CiteArg) (decl : Name) (errors : Array String) : CoreM Unit := do
  let text := (arg.stx.reprint.map (·.trimAscii.toString)).getD arg.label
  let hint ←
    hintAt arg.stx "Cite only the parts of the entry that were understood"
      #[{ suggestion := s!"{text} +allowImportErrors" : Meta.Hint.Suggestion }]
  let details := intercalate "\n" (errors.map (s!"  {·}"))
  logWarningAt arg.stx
    m!"'{decl}' couldn't be imported completely:\
      \n{details}{hint}"

/--
Elaborates a citation role.

Each argument refers to a constant that is a {name}`Reference` or that converts to one. The constants
that {lit}`bibtex_database` defines were checked when they were defined, and citing one that
couldn't be read completely is a warning unless the citation allows it. Other references are
checked at each citation.
-/
meta def citeRole (style : Style) (config : CiteConfig) (extra : Array Doc.VersoInline)
    : DocElabM Term := do
  let env ← getEnv
  -- A constant can be cited when its type has a `ToReference` instance.
  let accepts (type : Expr) : DocElabM Bool := do
    try
      discard <| synthInstance (← mkAppM ``ToReference #[type])
      pure true
    catch _ =>
      pure false
  -- Suggestions include the constants with types that are headed by a type with a `ToReference`
  -- instance.
  let suggestable (env : Environment) : Expr → Bool :=
    let types := citableTypes env
    fun type => type.getAppFn.constName?.any types.contains
  let refs ←
    config.citations.mapM fun arg => do
      let decl ← resolveCitation arg accepts suggestable
      let type := (← getConstInfo decl).type
      let c := mkCIdentFrom arg.stx decl
      if type.isConstOf ``Reference then
        if BibTeX.isBibTeXEntry env decl then
          let errors := BibTeX.bibTeXImportErrors env decl
          unless errors.isEmpty || config.allowImportErrors do
            warnImportErrors arg decl errors
        else
          checkReference arg.stx decl false
        `(($(quote decl), $c))
      else
        checkReference arg.stx decl true
        `(($(quote decl), ToReference.toReference $c))
  let content ← extra.mapM elabInline
  let locator : Option Locator :=
    if config.locator.kind.isNone && config.locator.index.isNone then
      none
    else
      some config.locator
  ``(Doc.Inline.other
      (Inline.cite #[$refs,*] $(quote style) $(quote locator) $(quote config.allowImportErrors))
      #[$content,*])

end Citation

/--
A parenthetical citation, as in {lit}`(Knuth, 1984)`.

The arguments are references, as names or as strings, and an optional locator given by
{lit}`kind` and {lit}`index`. The content in brackets is a note that follows the citation.
-/
@[role]
public meta def citep : RoleExpanderOf CiteConfig
  | config, extra => citeRole .parenthetical config extra

/--
A textual citation, as in {lit}`Knuth (1984)`.

The arguments are references, as names or as strings, and an optional locator given by
{lit}`kind` and {lit}`index`. The content in brackets is a note that follows the citation.
-/
@[role]
public meta def citet : RoleExpanderOf CiteConfig
  | config, extra => citeRole .textual config extra

/--
A citation that shows the full bibliography entry in the text.

The arguments are references, as names or as strings, and an optional locator given by
{lit}`kind` and {lit}`index`. The content in brackets is a note that follows the entry.
-/
@[role]
public meta def citehere : RoleExpanderOf CiteConfig
  | config, extra => citeRole .here config extra
