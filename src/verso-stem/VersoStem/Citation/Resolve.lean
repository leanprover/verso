/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Verso.Doc.ArgParse
public import Verso.Hint
public import Verso.SmartSuggestions
public import VersoStem.Citation.Locator

set_option doc.verso true

namespace Verso.Stem.Citation

open Lean Elab
open Verso.ArgParse

public section

/-- One citation argument of a role: a label, written as a string or as an identifier. -/
structure CiteArg where
  /-- The argument's syntax. -/
  stx : Syntax
  /-- The label. -/
  label : String
  /-- The identifier, when the label is written as one. -/
  ident? : Option Ident := none
deriving Inhabited

/-- The arguments of a citation role. -/
structure CiteConfig where
  /-- The cited labels. There is at least one. -/
  citations : Array CiteArg
  /-- The part of the work that the citation points to. -/
  locator : Locator := {}
  /--
  Whether the citation cites only the readable parts of references that failed to import.
  -/
  allowImportErrors : Bool := false

section
variable {m : Type → Type}
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]
variable [MonadFileMap m]

/-- A citation label: a string or an identifier. -/
def citeArg : ValDesc m CiteArg where
  description := "citation label (identifier or string)"
  signature := .String ∪ .Ident
  get
    | .str s => pure { stx := s, label := s.getString.trimAscii.toString }
    | .name n => pure { stx := n, label := n.getId.toString, ident? := some n }
    | other => throwErrorAt other.syntax "Expected a citation label, got {other.syntax}"

/-- The kind of a locator, such as {lit}`lemma` or {lit}`sec`. -/
def locatorKind : ValDesc m LocatorKind where
  description := "kind of the cited part (`lemma`, `section`, `page`, ...)"
  signature := .String ∪ .Ident
  get v := do
    let name ←
      match v with
      | .name n => pure n.getId.toString
      | .str s => pure s.getString
      | other => throwErrorAt other.syntax "Expected a locator kind, got {other.syntax}"
    match LocatorKind.parse? name with
    | some kind => pure kind
    | none => throwErrorAt v.syntax "Unknown locator kind '{name}'"

/-- The index of a locator, such as {lit}`8` or {lit}`"4.2"`. -/
def locatorIndex : ValDesc m String where
  description := "number or name of the cited part (`8`, `\"4.2\"`, ...)"
  signature := .Num ∪ .String ∪ .Ident
  get
    | .num n => pure (toString n.getNat)
    | .str s => pure s.getString
    | .name n => pure n.getId.toString

/--
Parses the arguments of a citation role.

The arguments are one or more labels, followed by the optional named arguments {lit}`kind` and
{lit}`index` of a locator, and the flag {lit}`allowImportErrors`.
-/
partial def CiteConfig.parse : ArgParse m CiteConfig :=
  (fun first rest kind index allowImportErrors => {
        citations := (first :: rest).toArray
        locator := { kind, index }
        allowImportErrors
      })
      <$> .positional `citation citeArg
    <*> .many (.positional `citation citeArg) <*> .named `kind locatorKind true
    <*> .named `index locatorIndex true
    <*> .flag `allowImportErrors false
      (some "Cite only the readable parts of references that failed to import completely")

instance : FromArgs CiteConfig m where
  fromArgs := CiteConfig.parse

end

/-- The name that a citation label stands for: a string is one name component. -/
def CiteArg.name (arg : CiteArg) : Name :=
  match arg.ident? with
  | some ident => ident.getId
  | none => Name.mkSimple arg.label

/-- How a suggested name is written in the syntax of the argument. -/
private def suggestionText (arg : CiteArg) (n : Name) : String :=
  match arg.ident?, n with
  | none, .str .anonymous s => s.quote
  | _, n => n.toString

/--
Resolves a citation label to the constant that it names.

A label is an identifier, or a string that stands for a name with one component. The constant's type
must satisfy {name}`accepts`. A name that doesn't resolve is an error with the nearest names of
constants as suggestions, among those whose types satisfy {name}`suggestable`.
-/
def resolveCitation
    {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] [MonadLiftT CoreM m]
    (arg : CiteArg) (accepts : Expr → m Bool) (suggestable : Environment → Expr → Bool)
    : m Name := do
  let ident : Ident := ⟨mkIdentFrom arg.stx arg.name⟩
  let decl? : Option Name ←
    (liftM <|
        try
          some <$> realizeGlobalConstNoOverloadWithInfo ident
        catch _ =>
          pure none
      : CoreM (Option Name))
  match decl? with
  | some decl =>
    let type := (← getConstInfo decl).type
    unless ← accepts type do
      throwErrorAt arg.stx "Can't cite '{decl}': its type is{indentExpr type}"
    return decl
  | none =>
    let env ← getEnv
    let suggestable := suggestable env
    let decls :=
      env.constants.fold (init := #[]) fun out n info =>
        if !n.isInternal && suggestable info.type then out.push n else out
    let names ← (liftM (decls.mapM fun d => unresolveNameGlobal d : CoreM (Array Name)) : m _)
    let byText : Array (String × Name) := names.map fun n => (n.toString (escape := false), n)
    let close := smartSuggestions (byText.map (·.1)) arg.name.toString
    let suggestions : Array Meta.Hint.Suggestion :=
      close.filterMap fun text =>
        (byText.find? (·.1 == text)).map fun (_, n) => (suggestionText arg n : String)
    let hint ←
      if suggestions.isEmpty then
        pure m!""
      else
        (hintAt arg.stx "Use the name of a reference" suggestions : CoreM _)
    throwErrorAt arg.stx m!"Unknown reference '{arg.label}'{hint}"
