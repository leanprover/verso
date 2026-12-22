/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import Lean.Elab.Term
public meta import Lean.Elab.Term
public import Lean.Data.Json
public import Verso.Instances
public import VersoStem.Traverse
public meta import VersoArticle.Templates.Ext
meta import Verso.Instances.Deriving

set_option doc.verso true

public section

open Lean (Name Json ToJson FromJson)
open scoped Verso.Instances
open Verso.Stem (CaptionPlacement)

namespace Verso.Genre.Article

/--
An edition's properties, tested for inclusion of conditional content.

A flag is a Boolean property. Flags are false unless they are set. Other properties have string
values.
-/
structure Properties where
  /-- The flags that are set. -/
  flags : Lean.NameSet := {}
  /-- The string-valued properties with their values. -/
  strings : Lean.NameMap String := {}

/--
Properties with the string values in a list and no flags set. A later value for the same property
wins.
-/
def Properties.ofList (strings : List (Name × String)) : Properties :=
  { strings := ({} : Lean.NameMap String).insertMany strings }

/-- Caption placements given as a list, in which a later entry for the same counter wins. -/
def captionPlacementsOfList (placements : List (Name × CaptionPlacement))
    : Lean.NameMap CaptionPlacement :=
  ({} : Lean.NameMap CaptionPlacement).insertMany placements

/-- Sets a flag to a value, which is true by default. -/
def Properties.setBool (properties : Properties) (name : Name) (value : Bool := true) : Properties :=
  { properties with
    flags := if value then properties.flags.insert name else properties.flags.erase name }

/-- Checks whether a flag is set. -/
def Properties.flag (properties : Properties) (name : Name) : Bool :=
  properties.flags.contains name

/-- The value of a string-valued property, if it has one. -/
def Properties.string? (properties : Properties) (name : Name) : Option String :=
  properties.strings.get? name

/-- The flags that are set and the string values, each ordered by name. -/
def Properties.toLists (properties : Properties) : List Name × List (Name × String) :=
  (properties.flags.toList, properties.strings.toList)

/-- Properties are equal when they set the same flags and have the same string values. -/
instance : BEq Properties where
  beq p q := p.toLists == q.toLists

instance : Hashable Properties where
  hash p := hash p.toLists

instance : Repr Properties where
  reprPrec p _ :=
    let (flags, strings) := p.toLists
    flags.foldl (init := "Properties.ofList " ++ repr strings) fun f flag =>
      f ++ " |>.setBool " ++ repr flag

/-- Properties are a JSON object with the list of flags that are set and an object of strings. -/
instance : ToJson Properties where
  toJson p := Lean.Json.mkObj [("flags", Lean.toJson p.flags.toList), ("strings", Lean.toJson p.strings)]

instance : FromJson Properties where
  fromJson? j := do
    let flags : List Name ← j.getObjValAs? _ "flags"
    let strings : Lean.NameMap String ← j.getObjValAs? _ "strings"
    return { flags := .ofList flags, strings }

instance : Lean.Quote Properties where
  quote p :=
    let (flags, strings) := p.toLists
    flags.foldl (init := Lean.Syntax.mkCApp ``Properties.ofList #[Lean.quote strings]) fun p flag =>
      Lean.Syntax.mkCApp ``Properties.setBool #[p, Lean.quote flag, Lean.quote true]

/--
One output of an article, such as its web page, an anonymous submission, or a camera-ready version.

An edition is plain data. It refers to the template that renders it by name, and the template's
options are stored as JSON. Whether it's anonymous and its properties, such as its format, may be
used to conditionally include content.
-/
structure Edition where
  /--
  The edition's name, which selects the edition on the command line and is the name of its output
  directory.
  -/
  name : String
  /-- A description of the edition for readers, such as "author copy". -/
  label : String
  /-- The declaration name of the template that renders the edition. -/
  template : Name
  /-- Options for the template, in the form that the template expects. -/
  options : Json := .null
  /-- Whether readers of other editions are pointed to this one. -/
  isPublic : Bool := true
  /--
  Whether the edition leaves out what identifies the authors, replacing them with a placeholder. The
  {lit}`only` flag {lit}`anonymous` tests this field.
  -/
  anonymous : Bool := false
  /--
  The edition's properties, such as its format. The flag {lit}`anonymous` is reserved for the
  edition's field of that name.
  -/
  properties : Properties := {}
  /-- Where the edition's PDF will be published, for editions that produce one. -/
  pdfLocation : Option String := none
  /--
  Where the captions of each counter's numbered blocks go in this edition.

  A counter's caption placement is the first of these that gives one:
  1. This map
  2. The {lit}`captionPlacements` field of the edition's template
  3. The {lit}`caption` field of the counter's kind

  The edition constructors take the placements as a list, which {name}`captionPlacementsOfList`
  converts.
  -/
  captionPlacements : Lean.NameMap CaptionPlacement := {}
deriving BEq, Hashable, Repr, ToJson, FromJson

/--
Checks whether an edition has a flag. The flag {lit}`anonymous` is the edition's field of that name,
and other flags are its properties.
-/
def Edition.flag (edition : Edition) (name : Name) : Bool :=
  if name == `anonymous then edition.anonymous else edition.properties.flag name

/--
A condition on editions, which selects the editions that include some content.

An edition matches when its name is one of {name}`Condition.names`, or that list is empty, and its
flags and string-valued properties have all the values in {name}`Condition.flags` and
{name}`Condition.strings`.
-/
structure Condition where
  /-- The names of the editions that match, or all editions if empty. -/
  names : List String := []
  /-- Flags with the value that each has in a matching edition. -/
  flags : List (Name × Bool) := []
  /-- String-valued properties with the value that each has in a matching edition. -/
  strings : List (Name × String) := []
deriving BEq, Hashable, Repr, ToJson, FromJson, Inhabited, Lean.Quote

/-- Checks whether an edition matches a condition. -/
def Condition.matches (condition : Condition) (edition : Edition) : Bool :=
  (condition.names.isEmpty || condition.names.contains edition.name) &&
    condition.flags.all (fun (f, v) => edition.flag f == v) &&
    condition.strings.all fun (p, v) => edition.properties.string? p == some v

/-- Registers a definition of type {lit}`Verso.Genre.Article.Template` as an article template. -/
syntax (name := article_template) "article_template" : attr

open Lean in
meta initialize
  registerBuiltinAttribute {
    name := `article_template,
    ref := by exact decl_name%,
    add := fun decl _stx kind => do
      ensureAttrDeclIsPublic `article_template decl kind
      unless kind == AttributeKind.global do
        throwError "invalid attribute `article_template`, must be global"
      let type := (← getConstInfo decl).type
      unless type.isConstOf `Verso.Genre.Article.Template do
        throwError "`{decl}` has type{indentExpr type}\nbut an article template must have type \
          `{.ofConstName `Verso.Genre.Article.Template}`"
      modifyEnv fun env => templateExt.addEntry env decl.eraseMacroScopes
    descr := "Registers a definition as an article template"
  }

/--
Builds the table of article templates, {lit}`Verso.Genre.Article.Templates`, from the registered
templates.

The table contains every template that is registered in the current module or an imported one.
-/
syntax:max (name := articleTemplates) "article_templates%" : term

open Lean Elab Term in
@[term_elab articleTemplates]
meta def elabArticleTemplates : TermElab := fun _ _ => do
  let env ← getEnv
  let names := (templateExt.toEnvExtension.getState env).importedEntries.flatten ++ templateExt.getState env
  let entries ← names.mapM fun n => do
    let ident ← mkCIdentFromRef n
    `(($(quote n), $(⟨ident⟩)))
  -- The template types are declared in a later module, so their names are built without hygiene.
  let template := mkCIdent `Verso.Genre.Article.Template
  let templates := mkCIdent `Verso.Genre.Article.Templates
  let list ← `(([$entries,*] : List (Name × $template)))
  elabTerm (← `((List.foldl (fun m (n, t) => m.insert n t) {} $list : $templates))) none
