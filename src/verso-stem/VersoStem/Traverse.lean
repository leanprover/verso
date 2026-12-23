/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Std.Data.HashSet
import Std.Data.TreeSet
public import Verso.BuildLog
public import MultiVerso
public import MultiVerso.InternalId
public import MultiVerso.NameMap
public import MultiVerso.Slug
public import VersoSearch
public import VersoSearch.DomainSearch
public import VersoStem.Basic
public import VersoStem.Html.Config
public import VersoStem.Html.Features
public import VersoStem.LicenseInfo
public import Verso.BEq
public import Verso.Output.Html.CodeBlock

set_option doc.verso true

public section

open Lean (Name Json NameMap ToJson FromJson)
open Std (HashSet HashMap TreeSet)
open Verso.Multi
open Verso.BEq

namespace Verso.Stem

/--
Tags are used to refer to parts through tables of contents, cross-references, and the like.

During the traverse pass, the following steps occur:
 1. user-provided tags are ensured to be globally unique, and saved as xref targets
 2. internal tags are heuristically assigned to parts based on their section names
 3. internal tags are converted to unique external tags, but not provided for user-written xrefs
    (needed for automatic linking, e.g. in a table of contents)

Note that internal invariants about uniqueness of names can be violated by editing the JSON
serialization. This may lead to unexpected results.
-/
inductive Tag where
  | /-- A user-provided tag - respect this if possible -/ provided (name : String)
  | /-- A unique tag, suitable for inclusion in a document -/ private external (name : Slug)
  | /-- A machine-assigned tag -/ private internal (name : String)
deriving BEq, DecidableEq, Hashable, Repr, ToJson, FromJson

instance : Inhabited Tag where
  default := private .external "".sluggify

instance : ToString Tag where
  toString := toString ∘ repr

inductive Numbering where
  | /-- Ordinary numbering -/
    nat (n : Nat)
  | /-- Letter numbering, used e.g. for appendices -/
    letter (char : Char)
deriving DecidableEq, Hashable, Repr

instance : ToJson Numbering where
  toJson
    | .nat n => .num { mantissa := n, exponent := 0 }
    | .letter c => .str <| String.singleton c

instance : FromJson Numbering where
  fromJson?
    | v@(.num { mantissa, exponent }) =>
      if exponent = 0 then
        if let some n := mantissa.toNat? then
          return .nat n
        else throw s!"Expected natural number, got {v.compress}"
      else throw s!"Expected exponent 0 for {v.compress}"
    | v@(.str s) =>
      if h : s.length = 1 then
        return .letter <| s.startPos.get <| by
          grind => instantiate only [String.startPos_eq_endPos_iff, String.length_eq_zero_iff]
      else throw s!"Expected one-character string for {v.compress}"
    | other => throw s!"Expected number or string, got {other.compress}"

instance : ToString Numbering where
  toString
    | .nat n => toString n
    | .letter a => toString a

/-- Metadata for STEM documents. -/
structure PartMetadata where
  /--
  A shorter title to be shown in titlebars and tables of contents.
  -/
  shortTitle : Option String := none
  /--
  A shorter title to be shown in breadcrumbs for search results. Should typically be at least as
  short as {name (full := PartMetadata.shortTitle)}`shortTitle`.
  -/
  shortContextTitle : Option String := none
  /--
  This part's canonical name.

  The canonical name is used for stable cross references. It also serves as the basis
  for the section's HTML ID.
  -/
  tag : Option String := none
  /--
  This part's cross-referencing tag.

  This field is set during traversal, which derives a unique external tag from the part's
  canonical name.
  -/
  xrefTag : Option Tag := none
  /-- The internal unique ID, which is automatically assigned during traversal. -/
  id : Option InternalId := none
  /-- Should this section be numbered? If {name}`false`, then it's like {lit}`\section*` in LaTeX -/
  number : Bool := true
  /-- Which number has been assigned? This field is set during traversal. -/
  assignedNumber : Option Numbering := none
  /--
  Whether the part is an appendix.
  -/
  appendix : Bool := false
  /--
  Relative priority of this section in search results, on a scale from {lean (type := "Fin 100")}`0`
  to {lean (type := "Fin 100")}`99`. {lean (type := "Fin 100")}`50` is the default (no boost);
  higher values boost the section's rank and lower values de-emphasize it. The same priority
  influences both quick-jump and full-text matches for the section.

  Priorities set on ancestor parts are inherited: each ancestor's deviation from
  {lean (type := "Fin 100")}`50` accumulates into a section's effective priority. For example,
  setting {name (full := PartMetadata.searchPriority)}`searchPriority` to {lean (type := "Fin 100")}`25` on a top-level “Release Notes”
  part de-emphasizes every subsection beneath it, while an individual subsection can override by
  setting a higher value of its own (which is added to, not multiplied with, the ancestor
  contribution). A chain of neutral ({lean (type := "Fin 100")}`50`) ancestors contributes nothing.
  -/
  searchPriority : Fin 100 := 50
  /-- If {name}`true`, the part is only rendered in draft mode. -/
  draft : Bool := false
deriving BEq, Hashable, Repr, ToJson, FromJson

/-- Part metadata that contains STEM's part metadata. -/
class IsStemPartMetadata (α : Type) where
  /-- STEM's part of the metadata. -/
  toStemPartMetadata : α → PartMetadata
  /-- Replaces STEM's part of the metadata. -/
  withStemPartMetadata : α → PartMetadata → α

instance : IsStemPartMetadata PartMetadata := ⟨id, fun _ md => md⟩

@[expose] def Domains := NameMap Domain deriving Repr
def Domains.contents : Domains → NameMap Domain := id

instance : BEq Domains where
  beq := private ptrEqThen fun x y =>
    x.size == y.size &&
    x.all fun k v => y.get? k |>.isEqSome v

instance : GetElem Domains Name Domain (fun ds d => ds.contents.contains d) where
  getElem ds d _ok := ds.contents.get! d

instance : GetElem? Domains Name Domain (fun ds d => ds.contents.contains d) where
  getElem? ds d := ds.contents.get? d

instance : EmptyCollection Domains := ⟨({} : NameMap Domain)⟩

instance [Monad m] : ForIn m Domains (Name × Domain) where
  forIn doms init f := (inferInstance : ForIn m (NameMap Domain) (NameMap.PublicName × Domain)) |>.forIn doms init fun (n, dom) v =>
    -- Eta expansion uses a coercion
    f (n, dom) v

instance : ToJson Domains where
  toJson doms :=
    doms.foldl (init := Json.obj {}) fun json name dom => json.setObjVal! name.toString (ToJson.toJson dom)

instance : FromJson Domains where
  fromJson? j := do
    let jsonDoms ← j.getObj?
    jsonDoms.foldlM (init := ({} : Domains)) fun doms name dom => do
      if let some ⟨x, h⟩ := NameMap.PublicName.ofString name then
        pure <| doms.insert x (← FromJson.fromJson? dom) h
      else throw s!"The string {name.quote} is not a valid name for a domain"

structure Contents where
  contents : NameMap Json

instance : EmptyCollection Contents := ⟨⟨{}⟩⟩

instance : Repr Contents where
  reprPrec v _ :=
    .group <|
    .nestD
      ("{" ++
        .line ++
        .joinSep
          (v.contents.toList.map fun (k, v) =>
            Std.Format.group <|
            .nestD ("(" ++ k.toString ++ "," ++ Std.Format.line ++ "json%" ++ v.pretty ++ ")"))
          .line) ++
    .line ++ "}"

open Verso.Search in
structure TraverseState extends HtmlAssets where
  tags : HashMap Tag InternalId := {}
  externalTags : HashMap InternalId Link := {}
  domains : Domains := {}
  ids : TreeSet InternalId := {}
  quickJump : DomainMappers := {}
  /--
  TeX {lit}`\usepackage{…}` lines contributed by block and inline extensions whose blocks actually
  occur in the document. Populated during traversal at each block/inline occurrence so unused
  extensions don't pollute the preamble.
  -/
  texPackages : HashSet String := {}
  /--
  Free-form TeX preamble items contributed by block and inline extensions whose blocks actually
  occur in the document. Populated during traversal.
  -/
  texPreambleItems : HashSet String := {}
  private contents : Contents := {}
deriving Repr

/-- The script for code block actions, which adds buttons such as Copy to code blocks. -/
def codeBlockActionsJsFile : JsFile where
  filename := "code-block-actions.js"
  contents := JS.mk Verso.Output.Html.codeBlockActionsJs
  defer := true
  sourceMap? := none

/-- The stylesheet for code block actions. -/
def codeBlockActionsCssFile : CssFile where
  filename := "code-block-actions.css"
  contents := CSS.mk Verso.Output.Html.codeBlockActionsCss

/--
Creates the state at the start of traversal from the page's assets.

Every page also gets the script and stylesheet for code block actions, which add buttons such as
Copy to the page's code blocks.
-/
def TraverseState.initialize (htmlAssets : HtmlAssets) : TraverseState :=
  { toHtmlAssets := htmlAssets.combine
      { extraJsFiles := .ofArray #[codeBlockActionsJsFile],
        extraCssFiles := .ofArray #[codeBlockActionsCssFile] } }

def TraverseState.ofConfig (config : HtmlConfig) : TraverseState :=
  .initialize config.toHtmlAssets

section
variable [ToJson α] [ToJson β] [FromJson α] [FromJson β] [BEq α] [Hashable α]
private def jsonMap (xs : HashMap α β) : Json :=
  .arr (xs.toArray.map fun (x, y) => json%{"key": $x, "value": $y})

private def fromJsonMap (v : Json) (field : String) : Except String (HashMap α β) := do
    let v ← v.getObjValAs? (Array Json) field
    let v ← v.mapM fun j => do
      let k ← j.getObjValAs? _ "key"
      let v ← j.getObjValAs? _ "value"
      pure (k, v)
    return HashMap.insertMany {} v

instance : ToJson TraverseState where
  toJson st := private
    let { tags, externalTags, domains, ids, features, extraCss, extraJs, extraJsFiles, extraCssFiles, extraDataFiles, quickJump, licenseInfo, mathRenderer, texPackages, texPreambleItems, contents } := st
    json%{
      "tags": $(jsonMap tags),
      "externalTags": $(jsonMap externalTags),
      "domains": $domains,
      "ids": $ids.toArray,
      "features": $features,
      "mathRenderer": $mathRenderer,
      "extraCss": $extraCss.toArray,
      "extraJs": $extraJs.toArray,
      "extraJsFiles": $extraJsFiles,
      "extraDataFiles": $extraDataFiles,
      "extraCssFiles": $extraCssFiles,
      "quickJump": $quickJump.toArray,
      "licenseInfo": $licenseInfo.toArray,
      "texPackages": $texPackages.toArray,
      "texPreambleItems": $texPreambleItems.toArray,
      "contents": $contents.contents
    }

public instance : FromJson TraverseState where
  fromJson? v := private do
    let tags ← fromJsonMap v "tags"
    let externalTags ← fromJsonMap v "externalTags"
    let domains <- v.getObjValAs? _ "domains"
    let ids <- v.getObjValAs? (Array InternalId) "ids"
    let ids := .ofArray ids
    let features ← v.getObjValAs? _ "features"
    let mathRenderer ← v.getObjValAs? _ "mathRenderer"
    let extraCss <- v.getObjValAs? (Array CSS) "extraCss"
    let extraCss := .ofArray extraCss
    let extraJs <- v.getObjValAs? (Array JS) "extraJs"
    let extraJs := .ofArray extraJs
    let extraJsFiles <- v.getObjValAs? (AssetFiles JsFile) "extraJsFiles"
    let extraCssFiles <- v.getObjValAs? (AssetFiles CssFile) "extraCssFiles"
    let extraDataFiles ← v.getObjValAs? (AssetFiles DataFile) "extraDataFiles"
    let quickJump <- v.getObjValAs? (Array (String × Search.DomainMapper)) "quickJump"
    let quickJump := HashMap.insertMany {} quickJump
    let licenseInfo <- v.getObjValAs? (Array LicenseInfo) "licenseInfo"
    let licenseInfo := .ofArray licenseInfo
    let texPackages ← HashSet.ofArray <$> v.getObjValAs? (Array _) "texPackages"
    let texPreambleItems ← HashSet.ofArray <$> v.getObjValAs? (Array _) "texPreambleItems"
    let contents ← v.getObjValAs? (NameMap Json) "contents"
    let contents := ⟨contents⟩
    return { tags, externalTags, domains, ids, features, extraCss, extraJs, extraJsFiles, extraCssFiles, extraDataFiles, quickJump, licenseInfo, mathRenderer, texPackages, texPreambleItems, contents }
end
/--
Returns a fresh internal ID.
-/
def freshId [Monad m] [MonadStateOf TraverseState m] : m InternalId := do
  modifyGet fun st =>
    let (i, ids) := InternalId.fresh st.ids
    (i, {st with ids})

def freshTag [Monad m] [MonadStateOf TraverseState m] (hint : String) (id : InternalId) : m String := do
  let strPart : String := hint.sluggify.toString
  let mut numPart : Option Nat := none
  repeat
    let attempt := tagStr strPart numPart
    if (← get).tags.contains (Tag.internal attempt) then
      numPart := some <| numPart.map (· + 1) |>.getD 0
    else break
  let tag := tagStr strPart numPart
  modify fun st => {st with tags := st.tags.insert (Tag.internal tag) id}
  pure tag
where
  tagStr (strPart : String) (numPart : Option Nat) := s!"{strPart}{numPart.map (s!"-{·}") |>.getD ""}"

local instance [BEq α] [Hashable α] : BEq (HashSet α) where
  beq := private ptrEqThen fun xs ys => xs.size == ys.size && xs.all (ys.contains ·)

local instance [BEq α] [Ord α] : BEq (TreeSet α) where
  beq := private ptrEqThen fun xs ys => xs.size == ys.size && xs.all (ys.contains ·)

local instance [BEq α] [Hashable α] [BEq β] : BEq (HashMap α β) where
  beq := private ptrEqThen fun xs ys => xs.size == ys.size && xs.all (ys[·]?.isEqSome ·)

instance : BEq Contents where
  beq := ptrEqThen fun c1 c2 =>
    c1.contents.size == c2.contents.size &&
    c1.contents.all (c2.contents[·.toName]?.isEqSome ·)

instance : BEq TraverseState where
  beq := private ptrEqThen fun x y =>
    x.toHtmlAssets == y.toHtmlAssets &&
    ptrEqThen' x.tags y.tags (fun t1 t2 =>
      t1.size == t2.size && t1.all (t2[·]?.isEqSome ·)) &&
    x.externalTags == y.externalTags &&
    x.domains == y.domains &&
    x.ids == y.ids &&
    x.quickJump == y.quickJump &&
    x.contents == y.contents

namespace TraverseState

def set [ToJson α] (state : TraverseState) (name : Name) (value : α) (ok : NameMap.isPublic name := by first | grind | decide) : TraverseState :=
  { state with contents.contents := state.contents.contents.insert name (ToJson.toJson value) ok }

/--
{open Except}
{given -show}`e : String`

Returns {lean}`none` if the key is not found, or {lean}`some (error e)` if JSON deserialization failed.
-/
def get? [FromJson α] (state : TraverseState) (name : Name) : Option (Except String α) :=
  state.contents.contents.get? name |>.map FromJson.fromJson?

def saveDomainObject (state : TraverseState) (domain : Name) (canonicalName : String) (id : InternalId) : TraverseState :=
  {state with
    domains :=
      state.domains.insert! domain (state.domains.get? domain |>.getD {} |>.insertId canonicalName id)}

def saveDomainObjectData (state : TraverseState) (domain : Name) (canonicalName : String) (data : Json) : TraverseState :=
  {state with
    domains :=
      state.domains.insert! domain (state.domains.get? domain |>.getD {} |>.setData canonicalName data)}

def modifyDomainObjectData (state : TraverseState) (domain : Name) (canonicalName : String) (f : Json → Json) : TraverseState :=
  {state with
    domains :=
      state.domains.insert! domain (state.domains.get? domain |>.getD {} |>.modifyData canonicalName f)}

def getDomainObject? (state : TraverseState) (domain : Name) (canonicalName : String) : Option Object :=
  state.domains.get? domain >>= fun d => d.get? canonicalName

def setDomainTitle (state : TraverseState) (domain : Name) (title : String) : TraverseState :=
  {state with domains := state.domains.insert! domain {state.domains.get? domain |>.getD {} with title := some title} }

def setDomainDescription (state : TraverseState) (domain : Name) (description : String) : TraverseState :=
  {state with domains := state.domains.insert! domain {state.domains.get? domain |>.getD {} with description := some description} }

open Verso.Search in
def addQuickJumpMapper (state : TraverseState) (domain : Name) (domainMapper : DomainMapper) : TraverseState :=
  { state with quickJump := state.quickJump.insert domain.toString domainMapper }

def htmlId (state : TraverseState) (id : InternalId) : Array (String × String) :=
  if let some {htmlId, ..} := state.externalTags[id]? then
    #[("id", htmlId.toString)]
  else #[]

def modifyHtmlAssets (state : TraverseState) (f : HtmlAssets → HtmlAssets) : TraverseState :=
  { state with toHtmlAssets := f state.toHtmlAssets }

/-- Adds an open-source license used in the generated HTML/JavaScript. -/
def addLicenseInfo (state : TraverseState) (licenseInfo : LicenseInfo) : TraverseState :=
  {state with licenseInfo := state.licenseInfo.insert licenseInfo}

def addExtensionResources (state : TraverseState) (assets : HtmlAssets) (usePackages preamble : List String) : TraverseState :=
  { state with
    toHtmlAssets := state.toHtmlAssets.combine assets
    texPackages := state.texPackages.insertMany usePackages
    texPreambleItems := state.texPreambleItems.insertMany preamble
  }

@[inherit_doc HtmlAssets.writeFiles]
def writeFiles (state : TraverseState) (destination : System.FilePath) : IO Unit :=
  state.toHtmlAssets.writeFiles destination

end TraverseState

structure PartHeader where
  titleString : String
  metadata : Option PartMetadata
  /--
  A registry for properties that can be used to create ad-hoc protocols for coordination between
  parts and/or block elements in extensions.
  -/
  properties : NameMap String
deriving Repr

inductive BlockContext where
  | para
  | code
  | ul
  | ol (start : Int)
  | dl
  | blockquote
  | concat
  | other (container : Block)
deriving Repr

/-- An object that a permalink points to. -/
structure PermalinkTarget where
  /-- The object's internal ID. -/
  id : InternalId
  /-- The domain in which the object has a canonical name. -/
  domain : Name
  /-- The object's canonical name in the domain. -/
  canonicalName : String
  /-- The value of the object's {lit}`id` attribute, when it has one. -/
  htmlId : Option Slug

/-- Links to the object's anchor on the current page, when it has an {lit}`id` attribute. -/
def PermalinkTarget.anchor (target : PermalinkTarget) : Option String :=
  target.htmlId.map (s!"#{·}")

/-- How a counter numbers its blocks in HTML. -/
inductive NumberingScheme where
  /--
  Blocks are numbered within the sections at the given depth, such as 2.1 and 2.2 for depth 1. The
  count restarts in each such section. Blocks outside numbered sections at that depth are numbered
  through the document, as are all blocks at depth 0.
  -/
  | withinSections (depth : Nat)
deriving DecidableEq, Repr, Inhabited

/-- Blocks are numbered 1, 2, 3 through the document. -/
abbrev NumberingScheme.document : NumberingScheme := .withinSections 0

/-- Where a numbered block's caption goes, relative to its content. -/
inductive CaptionPlacement where
  /-- The caption comes before the content, as is usual for tables. -/
  | above
  /-- The caption comes after the content, as is usual for figures. -/
  | below
deriving DecidableEq, Hashable, Repr, ToJson, FromJson

/-- Information that tracks the current context of traversal for a document. -/
structure TraverseContext where
  /--
  The current URL path - will be {lean (type:="Path")}`Path.root` for non-HTML output or in the root
  -/
  path : Path := .root
  /-- The path from the root to the current header -/
  headers : Array PartHeader := #[]
  /-- The path from the current header to the current block -/
  blockContext : Array BlockContext := #[]
  /-- Whether the current build is a draft (used for hiding TODOs, etc from public builds) -/
  draft : Bool := false
  /--
  Turns a permalink's target into the link's URL. The genre that builds the context decides where
  permalinks point. The default makes no links, so the HTML doesn't show permalink widgets.
  -/
  permalinkHref : PermalinkTarget → Option String := fun _ => none
  /--
  The numbering scheme of each counter of numbered blocks. Counters have the full names of the
  directives of numbered blocks. The genre that builds the context decides them. Counters that
  aren't listed are numbered through the document.
  -/
  numberingSchemes : Lean.NameMap NumberingScheme := {}
  /--
  Where the captions of each counter's numbered blocks go. Counters that aren't listed use their
  kind's placement.
  -/
  captionPlacements : Lean.NameMap CaptionPlacement := {}
def TraverseContext.inFile (self : TraverseContext) (file : String) : TraverseContext :=
  {self with path := self.path.push file}

def BlockContext.ofBlock (block : Lean.Doc.Block i Block) : BlockContext :=
  match block with
  | .para .. => .para
  | .code .. => .code
  | .ul .. => .ul
  | .ol start .. => .ol start
  | .dl .. => .dl
  | .blockquote .. => .blockquote
  | .concat .. => .concat
  | .other container .. => .other container

def PartHeader.ofPart [IsStemPartMetadata α] (part : Lean.Doc.Part i b α) : PartHeader :=
  { titleString := part.titleString, metadata := part.metadata.map IsStemPartMetadata.toStemPartMetadata, properties := {} }

def TraverseContext.inPart [IsStemPartMetadata α] (self : TraverseContext) (part : Lean.Doc.Part i b α) : TraverseContext :=
  { self with headers := self.headers.push <| .ofPart part }

def TraverseContext.inBlock (self : TraverseContext) (block : Lean.Doc.Block i Block) : TraverseContext :=
  { self with blockContext := self.blockContext.push (.ofBlock block) }

def TraverseContext.sectionNumber (self : TraverseContext) : Array (Option Numbering) :=
  self.headers.map (·.metadata |>.getD {} |>.assignedNumber)

def TraverseContext.propertyValue (ctxt : TraverseContext) (name : Name) : Option String := Id.run do
  for b in ctxt.blockContext do
    match b with
    | .other x =>
      if let some v := x.properties[name]? then return some v
    | _ => continue
  for p in ctxt.headers do
      if let some v := p.properties[name]? then return some v
  return none

/--
Get or create the external tag assigned to an ID.

If the external tag already exists, it is returned. If it needs creating, then the provided path is
saved as its target and the string argument is used as a basis for the tag.
-/
def externalTag [Monad m] [MonadState TraverseState m] (id : InternalId) (path : Path) (name : String) : m Tag := do
  if let some { htmlId := t, .. } := (← get).externalTags[id]? then
    return Tag.external t
  else
    let mut attempt := name.sluggify
    repeat
      if (← get).tags.contains (Tag.external attempt) then attempt := attempt.toString ++ "-next" |>.sluggify
      else break
    let t' := Tag.external attempt
    modify fun st => {st with
      tags := st.tags.insert t' id,
      externalTags := st.externalTags.insert id { path, htmlId := attempt }
    }
    pure t'

/--
Assigns a tag that a user chose to the element with the given internal ID.

User-chosen tags become the element's external tag exactly as written, once sluggified. Any other
element already holding that tag makes this an error, whether a user chose it or
{name}`externalTag` assigned it, since both draw on one set of names. {name}`none` is returned in
that case, leaving this element without an external tag.

Providing the same tag to the same element again is not an error.
-/
def providedTag [Monad m] [MonadState TraverseState m] [MonadBuildLog m]
    (id : InternalId) (path : Path) (name : String) : m (Option Tag) := do
  let slug := name.sluggify
  let tag := Tag.external slug
  if let some id' := (← get).tags[tag]? then
    if id' != id then
      -- Another element holds this tag, so this one is left without an external tag.
      if slug.toString == name then
        reportError s!"Duplicate tag `{name}`"
      else
        reportError s!"Duplicate tag `{name}`: its slug `{slug.toString}` is already in use"
      return none
  modify fun st => { st with
    tags := st.tags.insert tag id,
    externalTags := st.externalTags.insert id { path, htmlId := slug }
  }
  return some tag

/-- The key of the internal tag that an element gets in the first round of {lit}`generatedTag`. -/
private def internalTagKey (id : InternalId) : Name := .str `Verso.Stem.internalTag (toString id)

/--
Assigns a tag that Verso generates to the element with the given internal ID, and returns its HTML
identifier once the tag is external.

In the first round, the element gets an internal tag based on {name}`hint`. A later round converts
it to an external tag, after the tags that users chose have been registered, so that generated
tags give way to them. {name}`none` is returned until then.
-/
def generatedTag
    [Monad m] [MonadStateOf TraverseState m] (id : InternalId) (path : Path) (hint : String)
    : m (Option Slug) := do
  if let some link := (← get).externalTags[id]? then
    return some link.htmlId
  match ((← get).get? (internalTagKey id) : Option (Except String String)) with
  | some (.ok tag) =>
    discard <| externalTag id path tag
    return (← get).externalTags[id]?.map (·.htmlId)
  | _ =>
    let tag ← freshTag hint id
    modify (·.set (internalTagKey id) tag (NameMap.PublicName.isPublic_str (by grind)))
    return none

/-- The key of the internal ID of a part of an element, such as an entry of a list it shows. -/
private def partIdKey (owner : InternalId) (part : String) : Name :=
  .str (.str `Verso.Stem.partId (toString owner)) part

/--
The internal ID of a part of the element {name}`owner`, such as an entry of a list that the element
shows. The ID is created the first time that it's requested, and stays the same in later rounds.
-/
def partId [Monad m] [MonadStateOf TraverseState m] (owner : InternalId) (part : String)
    : m InternalId := do
  match ((← get).get? (partIdKey owner part) : Option (Except String InternalId)) with
  | some (.ok id) => return id
  | _ =>
    let id ← freshId
    modify (·.set (partIdKey owner part) id
      (NameMap.PublicName.isPublic_str (NameMap.PublicName.isPublic_str (by grind))))
    return id

/-- The HTML identifier of a part of an element, once {name}`generatedTag` has made it external. -/
def TraverseState.partHtmlId? (state : TraverseState) (owner : InternalId) (part : String)
    : Option Slug := do
  let .ok id ← (state.get? (partIdKey owner part) : Option (Except String InternalId))
    | none
  return (← state.externalTags[id]?).htmlId

def TraverseState.resolveId (st : TraverseState) (id : InternalId) : Option Link :=
  if let some x := st.externalTags[id]? then
      pure x
  else none

def TraverseState.resolveDomainObject (st : TraverseState) (domain : Name) (canonicalName : String) : Except String Link := do
  if let some obj := st.getDomainObject? domain canonicalName then
    match obj.ids.size with
      | 0 =>
        throw s!"No link target registered for {canonicalName} in {domain}"
      | 1 =>
        let id := obj.ids.toArray[0]!
        if let some dest := st.resolveId id then
          return dest
        else
          throw s!"No link target registered for id {id} from {canonicalName} in {domain}"
      | more =>
        throw s!"Ref {canonicalName} in {domain} has {more} targets, can only link to one"
  else throw s!"Not found: {canonicalName} in {domain}"

-- def TraverseState.resolveRemoteObject (st : TraverseState) (domain : Name) (canonicalName : String) (remote : String) : Except String RemoteLink := do
--   let some data := st.remoteContent[remote]?
--     | throw s!"Remote {remote} not found"
--   let some dom := data.domains[domain]?
--     | throw s!"Remote {remote} has no domain `{domain}`"
--   let some v := dom.contents[canonicalName]?
--     | throw s!"Remote {remote} domain `{domain}` does not define `{canonicalName}`"
--   match h : v.size with
--   | 0 =>
--     throw s!"No link target registered for {canonicalName} in {domain} in remote {remote}"
--   | 1 =>
--     return v[0].link
--   | more =>
--     throw s!"Ref {canonicalName} in {domain} in remote {remote} has {more} targets, can only link to one"


def TraverseState.resolveTag (st : TraverseState) (tag : Slug) : Option Link :=
  if let some id := st.tags[Tag.external tag]? then
    if let some x := st.externalTags[id]? then
      pure x
    else panic! s!"No location for ID {id}, but it came from external tag `{tag}`"
  else none

/--
Assigns a tag to a part during traversal.

This operation is careful to preserve and prioritize user-chosen names. In the first round, the
following may occur:

 * If the part has a name (from {name}`getName`), its provided tag is converted to a unique
   external tag whose slug becomes the part's HTML id.

 * If the part has no name at all, then an internal tag is applied.

In subsequent rounds, the internal tags are converted to external tags. At this point, the
tags based on the user's {name (full := PartMetadata.tag)}`tag` field have already been made
external.
-/
def tagPart [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m] [MonadBuildLog m]
    (part : Lean.Doc.Part i b α) (metadata : α)
    (getId : α → Option InternalId) (getTag : α → Option Tag) (getName : α → Option String)
    (saveXref : String → InternalId → Lean.Doc.Part i b α → m Unit) :
    m Tag := do
  let some id := getId metadata
    | reportError "No internal ID assigned while tagging part"; return default
  match getTag metadata <|> (getName metadata).map .provided with
  | none =>
    -- Assign an internal tag - the next round will make it external. This is done in two rounds to
    -- give priority to user-provided tags that might otherwise anticipate the name-mangling scheme
    let what := (← read).headers.map (·.titleString ++ "--") |>.push part.titleString |>.foldl (init := "") (· ++ ·)
    let tag ← freshTag what id
    return Tag.internal tag
  | some t =>
    -- Ensure uniqueness
    if let some id' := (← get).tags[t]? then
      if id != id' then
        unless t matches Tag.provided _ do
          reportError s!"Duplicate tag `{t}`"
    else
      modify fun st => {st with tags := st.tags.insert t id}
    let path := (← readThe TraverseContext).path
    match t with
    | Tag.external name =>
      saveXref ((getName metadata).getD name.toString) id { part with metadata := some metadata }
      -- These are the actual IDs to use in generated HTML and links and such
      modify fun st : TraverseState => { st with externalTags := st.externalTags.insert id { path, htmlId := name } }
      return t
    | Tag.internal name =>
      return (← externalTag id path name)
    | Tag.provided n =>
      -- Convert to an external tag, and fail if we can't (users should control their link IDs)
      return (← providedTag id path n).getD t
