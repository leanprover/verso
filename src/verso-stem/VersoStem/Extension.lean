/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Doc
public import Verso.Doc.Html
public import Verso.Doc.TeX
public import Verso.BuildLog
public import Verso.Output.Html
public import Verso.Output.TeX
public import MultiVerso
public import MultiVerso.InternalId
public import VersoStem.Basic
public import VersoStem.Html.Features
public import VersoStem.Traverse
public import VersoStem.AnyStem
public meta import VersoStem.Ext

set_option doc.verso true

public section

open Lean (Name Json NameMap ToJson FromJson)
open Verso.Doc
open Verso.Multi
open Verso.Output
open Verso.Genre (AnyStem)

namespace Verso.Stem

/--
Computes a filename for an extra file, to be saved in a map from filenames to contents. If the
requested filename already is present but the content differs, a unique filename is chosen. The
resulting filename and the updated state are returned.
-/
partial def extraFileName (files : Std.HashMap String String) (stem extension content : String) :
    String :=
  go none
where
  go (counter : Option Nat) :=
    let fn := s!"{stem}{counter.map (s!"{·}") |>.getD ""}.{extension}"
    if let some txt := files[fn]? then
      if txt == content then fn
      else go <| some (counter.getD 0 + 1)
    else fn

abbrev BlockTraversal genre :=
  InternalId → Json → Array (Doc.Block genre) →
  ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)) (Option (Doc.Block genre))

abbrev BlockToHtml (genre : Genre) (m) :=
  (Doc.Inline genre → Html.HtmlT genre m Html) →
  (Doc.Block genre → Html.HtmlT genre m Html) →
  InternalId → Json → Array (Doc.Block genre) → Html.HtmlT genre m Html

abbrev BlockToTeX (genre : Genre) (m) :=
  (Doc.Inline genre → TeX.TeXT genre m Output.TeX) →
  (Doc.Block genre → TeX.TeXT genre m Output.TeX) →
  InternalId → Json → Array (Doc.Block genre) → TeX.TeXT genre m Output.TeX

abbrev InlineTraversal genre :=
  InternalId → Json → Array (Doc.Inline genre) →
  ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)) (Option (Doc.Inline genre))

abbrev InlineToHtml (genre : Genre) (m) :=
  (Doc.Inline genre → Html.HtmlT genre m Html) →
    InternalId → Json → Array (Doc.Inline genre) → Html.HtmlT genre m Html

abbrev InlineToTeX (genre : Genre) (m) :=
  (Doc.Inline genre → TeX.TeXT genre m Output.TeX) →
    InternalId → Json → Array (Doc.Inline genre) → TeX.TeXT genre m Output.TeX


/-- Implementations of all the operations needed to use an inline element. -/
structure InlineDescr extends HtmlAssets where
  /-- All registered initializers are called in the state prior to the first traversal. -/
  init : TraverseState → TraverseState := id

  /--
  Given the contents of the {name (full := Inline.data)}`data` field of the corresponding
  {name}`Inline` and the contained inline elements, carry out the traversal pass.

  In addition to updating the cross-reference state through the available monadic effects, a
  traversal may additionally replace the element with another one. This can be used to e.g. emit a
  cross-reference once the target becomes available in the state. To replace the element, return
  {name}`some`. To leave it as is, return {name}`none`.
  -/
  traverse : InlineTraversal AnyStem

  /--
  How to generate HTML. If {name}`none`, generating HTML from a document that contains this inline will fail.
  -/
  toHtml : Option (InlineToHtml AnyStem (ReaderT AllRemotes (BuildLogT IO)))

  /--
  Should this inline be an entry in the page-local ToC? If so, how should it be represented?

  Entries should be returned as a preference-ordered array of representations. Each representation
  consists of a string and some HTML; the string should represent the HTML's content if all
  formatting were stripped. Items are compared for string equality, with later suggestions used in
  case of overlap, but the HTML is what's displayed.

  The empty array means that the inline should not be included.
  -/
  localContentItem : InternalId → Json → Array (Doc.Inline AnyStem) → Except String (Array (String × Html)) :=
    fun _ _ _ => pure #[]

  /--
  How to generate TeX. If {name}`none`, generating TeX from a document that contains this inline
  will fail.
  -/
  toTeX : Option (InlineToTeX AnyStem (BuildLogT IO))
  /-- Required TeX {lit}`\usepackage` lines -/
  usePackages : List String := {}
  /-- Required items in the TeX preamble -/
  preamble : List String := {}

instance : Inhabited InlineDescr := ⟨⟨default, id, default, default, default, default, default, default⟩⟩

/--
Implementations of all the operations needed to use a block.
-/
structure BlockDescr extends HtmlAssets where
  /-- All registered initializers are called in the state prior to the first traversal. -/
  init : TraverseState → TraverseState := id

  /-- How the traversal phase should process this block -/
  traverse : BlockTraversal AnyStem

  /--
  How to generate HTML. If {name}`none`, generating HTML from a document that contains this block
  will fail.
  -/
  toHtml : Option (BlockToHtml AnyStem (ReaderT AllRemotes (BuildLogT IO)))

  /--
  Should this block be an entry in the page-local ToC? If so, how should it be represented?

  Entries should be returned as a preference-ordered array of representations. Each representation
  consists of a string and some HTML; the string should represent the HTML's content if all
  formatting were stripped. Items are compared for string equality, with later suggestions used in
  case of overlap, but the HTML is what's displayed. Exceptions are logged as errors during HTML
  generation.

  The empty array means that the block should not be included.
  -/
  localContentItem : InternalId → Json → Array (Doc.Block AnyStem) → Except String (Array (String × Html)) :=
    fun _ _ _ => pure #[]

  /--
  How to generate TeX. If {name}`none`, generating TeX from a document that contains this block
  will fail.
  -/
  toTeX : Option (BlockToTeX AnyStem (BuildLogT IO))
  /-- Required TeX {lit}`\usepackage` lines -/
  usePackages : List String := {}
  /-- Required items in the TeX preamble -/
  preamble : List String := {}

instance : Inhabited BlockDescr := ⟨⟨default, id, default, default, default, default, default, default⟩⟩

/-- The descriptors of the block and inline extensions that are available to a document. -/
structure ExtensionImpls where
  private mk ::
  inlineDescrs : Lean.NameMap InlineDescr
  blockDescrs : Lean.NameMap BlockDescr

/-- The genre that an extension registration applies to, given by its head constant. -/
syntax extensionGenreArg := atomic("(" &"genre") " := " ident ")"
/-- The priority of an extension registration. -/
syntax extensionPriorityArg := atomic("(" &"priority") " := " num ")"

/--
Registers a definition as the descriptor of an inline extension.

With {lit}`(genre := G)`, the registration applies only to genres whose head constant is
{lit}`G`. With {lit}`(priority := n)`, it has priority {lit}`n` (default 1000). For each extension,
a genre uses the applicable registration with the highest priority, preferring genre-specific
implementations over generic ones when priorities are equal.
-/
syntax (name := inline_extension)
  "inline_extension" ident (ppSpace extensionGenreArg)? (ppSpace extensionPriorityArg)? : attr

/--
Registers a definition as the descriptor of a block extension.

With {lit}`(genre := G)`, the registration applies only to genres whose head constant is
{lit}`G`. With {lit}`(priority := n)`, it has priority {lit}`n` (default 1000). For each extension,
a genre uses the applicable registration with the highest priority, preferring genre-specific
implementations over generic ones when priorities are equal.
-/
syntax (name := block_extension)
  "block_extension" ident (ppSpace extensionGenreArg)? (ppSpace extensionPriorityArg)? : attr

open Lean Meta in
private meta def resolveExtensionGenre (genre : Ident) : AttrM Name := do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo genre
  let type := (← getConstInfo name).type
  let isGenre ← MetaM.run' <| forallTelescopeReducing type fun _ result =>
    pure (result.isConstOf ``Verso.Doc.Genre)
  unless isGenre do
    throwErrorAt genre "`{name}` is not a genre"
  return name

open Lean in
meta initialize
  let register (name) (strName : String)
      (ext : PersistentEnvExtension ExtensionRegistration ExtensionRegistration (Array ExtensionRegistration))
      (get : Syntax → Option (Ident × Option Ident × Option NumLit)) := do
    registerBuiltinAttribute {
      name := name,
      ref := by exact decl_name%,
      add := fun decl stx kind => do
        ensureAttrDeclIsPublic name decl kind
        unless kind == AttributeKind.global do throwError "invalid attribute `{name}`, must be global"
        unless ((← getEnv).getModuleIdxFor? decl).isNone do
          throwError "invalid attribute `{name}`, declaration is in an imported module"
        let some (extIdent, genre?, priority?) := get stx
          | throwError "invalid syntax for `{name}` attribute"

        let extName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo extIdent
        let genre ← genre?.mapM resolveExtensionGenre
        let priority := priority?.map (·.getNat) |>.getD 1000

        modifyEnv fun env => ext.addEntry env {
          «extension» := extName.eraseMacroScopes, descr := decl.eraseMacroScopes, genre, priority
        }

      descr := s!"Registers a definition as the description of {strName}"
    }
  register `inline_extension "an inline extension" inlineExtensionExt fun
    | `(attr|inline_extension $extIdent $[(genre := $g)]? $[(priority := $p)]?) => some (extIdent, g, p)
    | _ => none
  register `block_extension "a block extension" blockExtensionExt fun
    | `(attr|block_extension $extIdent $[(genre := $g)]? $[(priority := $p)]?) => some (extIdent, g, p)
    | _ => none


open Lean.Parser Term in
meta def extContents := structInstFields (sepByIndent Term.structInstField "; " (allowTrailingSep := true))

/--
Defines a new block extension.

```
[/-- DOCSTRING -/]
block_extension NAME PARAMS [via MIXINS,+] where
  data := ...
  fields*
```
defines a new kind of block called {lit}`NAME` that takes initialization parameters {lit}`PARAMS`
for the {name (full := Block.data)}`data` field.

The optional {lit}`DOCSTRING` documents {lit}`NAME`.

If there are no {lit}`PARAMS`, then {lit}`NAME` is bound to the block with empty data. If there are
{lit}`PARAMS`, then {lit}`NAME` is bound to a function that constructs an instance of the block with
the data field initialized as directed. {lit}`PARAMS` are only in scope for the data field.

The remaining fields are used to define traversal and output generation for the block. The resulting
block descriptor is then processed by {lit}`MIXINS`, from left to right, before being added to the
block descriptor table.
-/
syntax (docComment)? "block_extension" ident (ppSpace bracketedBinder)* (&" via " ident,+)? ppIndent(ppSpace "where" extContents) : command
/--
Defines a new inline extension.

```
[/-- DOCSTRING -/]
inline_extension NAME PARAMS [via MIXINS,+] where
  data := ...
  fields*
```
defines a new kind of inline called {lit}`NAME` that takes initialization parameters {lit}`PARAMS`
for the {name (full := Inline.data)}`data` field.

The optional {lit}`DOCSTRING` documents {lit}`NAME`.

If there are no {lit}`PARAMS`, then {lit}`NAME` is bound to the inline with empty data. If there are
{lit}`PARAMS`, then {lit}`NAME` is bound to a function that constructs an instance of the inline
with the data field initialized as directed. {lit}`PARAMS` are only in scope for the data field.

The remaining fields are used to define traversal and output generation for the inline. The
resulting inline descriptor is then processed by {lit}`MIXINS`, from left to right, before being
added to the inline descriptor table.
-/
syntax (docComment)? "inline_extension" ident (ppSpace bracketedBinder)* (&" via " ident,+)? ppIndent(ppSpace "where" extContents) : command

meta def isDataField : Lean.TSyntax ``Lean.Parser.Term.structInstField → Bool
  | `(Lean.Parser.Term.structInstField|data := $_) => true
  | `(Lean.Parser.Term.structInstField|data) => true
  | _ => false

open Lean Elab Command in
elab_rules : command
  | `($[$doc?:docComment]? block_extension $x $args* $[via $mixins,*]? where $contents;*) => do
    let (data, nonData) := (contents : Array _).partition isDataField
    if data.size > 1 then
      for x in data do
        logErrorAt x "Multiple `data` fields found"
    let cmd1 ←
      `(command| $[$doc?:docComment]? def $x $args* : Block where $data;*)
    let innerDescrName := x.getId ++ `descr.inner |> mkIdentFrom x
    let descrName := x.getId ++ `descr |> mkIdentFrom x
    let applyMixins (x : Term) : CommandElabM Term :=
      let mixins := (mixins : Option (Array Ident)).getD #[]
      mixins.foldlM (init := x) fun soFar mixin => `(($mixin $soFar))
    let cmd2 ←
      `(command|
        private def $innerDescrName : BlockDescr where $nonData;*)
    let cmd3 ←
      `(command|
        @[block_extension $x]
        public def $descrName : BlockDescr := $(← applyMixins innerDescrName))
    elabCommand cmd1
    elabCommand cmd2
    elabCommand cmd3

open Lean Elab Command in
elab_rules : command
  | `($[$doc?:docComment]? inline_extension $x $args* $[via $mixins,*]? where $contents;*) => do
    let (data, nonData) := (contents : Array _).partition isDataField
    if data.size > 1 then
      for x in data do
        logErrorAt x "Multiple `data` fields found"
    let cmd1 ←
      `(command| $[$doc?:docComment]? def $x $args* : Inline where $data;*)
    let innerDescrName := x.getId ++ `descr.inner |> mkIdentFrom x
    let descrName := x.getId ++ `descr |> mkIdentFrom x
    let applyMixins (x : Term) : CommandElabM Term :=
      let mixins := (mixins : Option (Array Ident)).getD #[]
      mixins.foldlM (init := x) fun soFar mixin => `(($mixin $soFar))
    let cmd2 ←
      `(command|
        private def $innerDescrName : InlineDescr where $nonData;*)
    let cmd3 ←
      `(command|
        @[inline_extension $x]
        public def $descrName : InlineDescr := $(← applyMixins innerDescrName))
    elabCommand cmd1
    elabCommand cmd2
    elabCommand cmd3

open Lean in
private meta def nameAndDef [Monad m] [MonadRef m] [MonadQuotation m] (ext : Name × Name) : m Term := do
  let quoted : Term := quote ext.fst
  let ident ← mkCIdentFromRef ext.snd
  `(($quoted, $(⟨ident⟩)))

open Lean Elab Term in
/--
Returns the extension descriptors that a genre uses.

Each result pairs the name of a block or inline extension with the declaration of its descriptor.
Dispatch finds the descriptor under the extension's name, which is the declaration name of its
{name}`Block` or {name}`Inline` value.

Only registrations for the genre and registrations for every STEM genre are considered. Of these,
the genre uses the one with the highest priority. If a registration for the genre and one for every
STEM genre have the same priority, the genre uses its own. Any other tie is an error.
-/
private meta def selectRegistrations
    (ext : PersistentEnvExtension ExtensionRegistration ExtensionRegistration (Array ExtensionRegistration))
    (kind : String) (genre : Option Name) : TermElabM (Array (Name × Name)) := do
  let env ← getEnv
  let all := (ext.toEnvExtension.getState env).importedEntries.flatten ++ ext.getState env
  -- Doubling the priority makes room for a genre-specific registration to rank half a step higher.
  let rank (r : ExtensionRegistration) : Nat := 2 * r.priority + if r.genre.isSome then 1 else 0
  let mut chosen : Lean.NameMap (ExtensionRegistration × Option Name) := {}
  for r in all do
    if r.genre.isSome && r.genre != genre then continue
    match chosen.find? r.extension with
    | none => chosen := chosen.insert r.extension (r, none)
    | some (best, tie) =>
      if rank r > rank best then chosen := chosen.insert r.extension (r, none)
      else if rank r == rank best && r.descr != best.descr then
        chosen := chosen.insert r.extension (best, tie <|> some r.descr)
  let mut out := #[]
  for (extName, (r, tie)) in chosen do
    if let some other := tie then
      throwError m!"The {kind} extension `{extName}` has two registrations with priority \
        {r.priority}, `{r.descr}` and `{other}`. Give one of them a higher priority."
    out := out.push (extName, r.descr)
  return out

def ExtensionImpls.empty : ExtensionImpls := ⟨{}, {}⟩

instance : EmptyCollection ExtensionImpls where
  emptyCollection := .empty

def ExtensionImpls.getInline? (impls : ExtensionImpls) (name : Name) : Option InlineDescr :=
  impls.inlineDescrs.find? name

def ExtensionImpls.getBlock? (impls : ExtensionImpls) (name : Name) : Option BlockDescr :=
  impls.blockDescrs.find? name

def ExtensionImpls.insertInline (impls : ExtensionImpls) (name : Name) (desc : InlineDescr) : ExtensionImpls :=
  {impls with
    inlineDescrs := impls.inlineDescrs.insert name desc}

def ExtensionImpls.insertBlock (impls : ExtensionImpls) (name : Name) (desc : BlockDescr) : ExtensionImpls :=
  {impls with
    blockDescrs := impls.blockDescrs.insert name desc}

def ExtensionImpls.fromLists (inlineImpls : List (Name × InlineDescr)) (blockImpls : List (Name × BlockDescr)) : ExtensionImpls :=
  inlineImpls.foldl (fun out (n, impl) => out.insertInline n impl) <| blockImpls.foldl (fun out (n, impl) => out.insertBlock n impl) {}

open Lean Elab Term in
/--
Builds the table of extension descriptors for a genre from the registered descriptors.

{lit}`extension_impls% (genre := G)` builds the table for genres whose head constant is {lit}`G`,
including the registrations for {lit}`G`. Without the genre, the table contains only the
registrations for every genre.
-/
syntax:max (name := extensionImpls) "extension_impls%" (ppSpace extensionGenreArg)? : term

open Lean Elab Term in
@[term_elab extensionImpls]
meta def elabExtensionImpls : TermElab := fun stx _ => do
  let `(extension_impls% $[(genre := $genre?)]?) := stx
    | throwUnsupportedSyntax
  let genre ← genre?.mapM fun g => Lean.Elab.realizeGlobalConstNoOverloadWithInfo g
  let inlines ← selectRegistrations inlineExtensionExt "inline" genre
  let blocks ← selectRegistrations blockExtensionExt "block" genre
  let inlineList ← `([$[($(← inlines.mapM nameAndDef) : Name × InlineDescr)],*])
  let blockList ← `([$[($(← blocks.mapM nameAndDef) : Name × BlockDescr)],*])
  elabTerm (← ``(ExtensionImpls.fromLists $inlineList $blockList)) none

abbrev TraverseM := ReaderT ExtensionImpls (ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)))

def TraverseM.run
    (impls : ExtensionImpls)
    (ctxt : TraverseContext)
    (state : TraverseState)
    (act : TraverseM α) : BuildLogT IO (α × TraverseState) :=
  act impls ctxt state

instance : MonadReader TraverseContext TraverseM where
  read := readThe _

instance : MonadWithReader TraverseContext TraverseM where
  withReader := withTheReader TraverseContext

def isDraft [Functor m] [MonadReaderOf TraverseContext m] : m Bool :=
  (·.draft) <$> (readThe TraverseContext)

/--
Traverses a block that is implemented by an extension.

A block without an ID is assigned a fresh one, which the next traversal pass uses. A block with an
ID is traversed by its extension, and the extension's HTML assets and TeX requirements are recorded
in the traversal state.
-/
def traverseExtensionBlock :
    Stem.Block → Array (Doc.Block AnyStem) → TraverseM (Option (Doc.Block AnyStem))
  | ⟨name, id?, data, props⟩, content => do
    if let some id := id? then
      if let some impl := (← readThe ExtensionImpls).getBlock? name then
        modify (·.addExtensionResources impl.toHtmlAssets impl.usePackages impl.preamble)
        impl.traverse id data content
      else
        reportError s!"No block traversal implementation found for {name}"
        pure none
    else
      let id ← freshId
      pure <| some <| .other ⟨name, some id, data, props⟩ content

/--
Traverses an inline element that is implemented by an extension.

An inline without an ID is assigned a fresh one, which the next traversal pass uses. An inline with
an ID is traversed by its extension, and the extension's HTML assets and TeX requirements are
recorded in the traversal state.
-/
def traverseExtensionInline :
    Stem.Inline → Array (Doc.Inline AnyStem) → TraverseM (Option (Doc.Inline AnyStem))
  | ⟨name, id?, data⟩, content => do
    if let some id := id? then
      if let some impl := (← readThe ExtensionImpls).getInline? name then
        modify (·.addExtensionResources impl.toHtmlAssets impl.usePackages impl.preamble)
        impl.traverse id data content
      else
        reportError s!"No inline traversal implementation found for {name}"
        pure none
    else
      let id ← freshId
      pure <| some <| .other ⟨name, some id, data⟩ content

private def withTeXImpls (impls : ExtensionImpls)
    (act : TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) α) :
    TeX.TeXT AnyStem (BuildLogT IO) α :=
  fun ctx s => act ctx s impls

private def liftTeXExtension (act : TeX.TeXT AnyStem (BuildLogT IO) α) :
    TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) α :=
  fun ctx s _ => act ctx s

private def withHtmlImpls (impls : ExtensionImpls)
    (act : Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) α) :
    Html.HtmlT AnyStem (ReaderT AllRemotes (BuildLogT IO)) α :=
  fun ctx s remotes => act ctx s remotes impls

private def liftHtmlExtension (act : Html.HtmlT AnyStem (ReaderT AllRemotes (BuildLogT IO)) α) :
    Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) α :=
  fun ctx s remotes _ => act ctx s remotes

def extensionBlockToTeX
    (goI : Doc.Inline AnyStem → TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX)
    (goB : Doc.Block AnyStem → TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX)
    (b : Stem.Block) (content : Array (Doc.Block AnyStem)) :
    TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX := do
  let some id := b.id
    | panic! s!"Block {b.name} wasn't assigned an ID during traversal"
  let some descr := (← readThe ExtensionImpls).getBlock? b.name
    | panic! s!"Unknown block {b.name} while rendering.\n\nKnown blocks: {(← readThe ExtensionImpls).blockDescrs.toArray |>.map (·.fst) |>.qsort (·.toString < ·.toString)}"
  let some impl := descr.toTeX
    | reportError s!"Block {b.name} doesn't support TeX"
      return .empty
  let impls ← readThe ExtensionImpls
  liftTeXExtension <| impl (withTeXImpls impls ∘ goI) (withTeXImpls impls ∘ goB) id b.data content

/-- Renders an inline element that is implemented by an extension to TeX. -/
def extensionInlineToTeX
    (go : Doc.Inline AnyStem → TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX)
    (i : Stem.Inline) (content : Array (Doc.Inline AnyStem)) :
    TeX.TeXT AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) Output.TeX := do
  let some id := i.id
    | panic! s!"Inline {i.name} wasn't assigned an ID during traversal"
  let some descr := (← readThe ExtensionImpls).getInline? i.name
    | panic! s!"Unknown inline {i.name} while rendering.\n\nKnown inlines: {(← readThe ExtensionImpls).inlineDescrs.toArray |>.map (·.fst) |>.qsort (·.toString < ·.toString)}"
  let some impl := descr.toTeX
    | reportError s!"Inline {i.name} doesn't support TeX"
      return .empty
  let impls ← readThe ExtensionImpls
  liftTeXExtension <| impl (withTeXImpls impls ∘ go) id i.data content

/-- Renders a block that is implemented by an extension to HTML. -/
def extensionBlockToHtml
    (goI : Doc.Inline AnyStem → Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Output.Html)
    (goB : Doc.Block AnyStem → Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Output.Html)
    (b : Stem.Block) (content : Array (Doc.Block AnyStem)) :
    Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Output.Html := do
  let some id := b.id
    | panic! s!"Block {b.name} wasn't assigned an ID during traversal"
  let some descr := (← readThe ExtensionImpls).getBlock? b.name
    | panic! s!"Unknown block {b.name} while rendering HTML.\n\nKnown blocks: {(← readThe ExtensionImpls).blockDescrs.toArray |>.map (·.fst) |>.qsort (·.toString < ·.toString)}"
  let some impl := descr.toHtml
    | panic! s!"Block {b.name} doesn't support HTML"
  let impls ← readThe ExtensionImpls
  liftHtmlExtension <| impl (withHtmlImpls impls ∘ goI) (withHtmlImpls impls ∘ goB) id b.data content

/-- Renders an inline element that is implemented by an extension to HTML. -/
def extensionInlineToHtml
    (go : Doc.Inline AnyStem → Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Output.Html)
    (i : Stem.Inline) (content : Array (Doc.Inline AnyStem)) :
    Html.HtmlT AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) Output.Html := do
  let some id := i.id
    | panic! s!"Inline {i.name} wasn't assigned an ID during traversal"
  let some descr := (← readThe ExtensionImpls).getInline? i.name
    | panic! s!"Unknown inline {i.name} with data {i.data} while rendering HTML.\n\nKnown inlines: {(← readThe ExtensionImpls).inlineDescrs.toArray |>.map (·.fst) |>.qsort (·.toString < ·.toString)}"
  let some impl := descr.toHtml
    | panic! s!"Inline {i.name} doesn't support HTML"
  let impls ← readThe ExtensionImpls
  liftHtmlExtension <| impl (withHtmlImpls impls ∘ go) id i.data content

open Verso.Output.TeX in
/--
TeX output for the minimal STEM genre.

Parts are labeled with their cross-reference tags, and blocks and inlines are rendered by their
extensions.
-/
instance : TeX.GenreTeX AnyStem (ReaderT ExtensionImpls (BuildLogT IO)) where
  part go metadata txt := do
    let st ← TeX.state
    let label? := do
      let id ← metadata.id
      let link ← st.externalTags[id]?
      pure <| labelForTeX link.htmlId
    go txt label?
  block goI goB b content := extensionBlockToTeX goI goB b content
  inline go i content := extensionInlineToTeX go i content

/--
HTML output for the minimal STEM genre.

Parts use the default headers, and blocks and inlines are rendered by their extensions.
-/
instance : Html.GenreHtml AnyStem (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) where
  part go _ txt := go txt
  block goI goB b content := extensionBlockToHtml goI goB b content
  inline go i content := extensionInlineToHtml go i content
