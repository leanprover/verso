/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

public import VersoStem.Extension
public import VersoStem.AnyStem
public import VersoStem.Sections
public import VersoStem.Ref
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab
public meta import Verso.Doc.Elab.Inline

set_option doc.verso true

open Lean Elab
open Verso ArgParse Doc Elab Html
open Verso.Doc.Html (HtmlT)
open Verso.Output
open Verso.Output.TeX (labelForTeX)
open Verso.Multi
open Verso.Search (DomainMapper)

namespace Verso.Stem

/-!
Counters for numbered things, such as figures, equations and theorems, and references to them.

Extensions number their blocks or inlines during traversal with {lit}`registerNumbered`, which
also makes the thing a target of references by its tag. Things can be numbered under a parent, such
as subfigures, which have the parent's number followed by a letter. A reference role refers to the
things in one domain, and its expander is {lit}`numberedRefRole` applied to the domain's name.
-/

/-- What references and the search box call a kind of numbered thing. -/
public structure NumberedName where
  /-- The name in HTML, such as {lit}`Figure`. -/
  htmlName : String
  /-- The plural of the name in HTML, such as {lit}`Figures`, which the search box shows. -/
  htmlPlural : String
  /-- The TeX command for the name, such as {lit}`\figurename`. -/
  texName : String
deriving Repr, ToJson, FromJson

public meta instance : Quote NumberedName where
  quote n :=
    Syntax.mkCApp ``NumberedName.mk #[quote n.htmlName, quote n.htmlPlural, quote n.texName]

/-- The text of some inline elements without their formatting, leaving out footnotes. -/
public partial def inlinesPlainText (inlines : Array (Doc.Inline g)) : String :=
  inlines.foldl (init := "") fun s i => s ++ go i
where
  go : Doc.Inline g → String
    | .text s | .math _ s | .linebreak s | .code s => s
    | .link inls _ | .concat inls | .bold inls | .emph inls | .other _ inls =>
      inls.foldl (init := "") (· ++ go ·)
    | .footnote .. | .image .. => ""

/-- The quick-jump search box's view of a domain of numbered things. -/
def numberedDomainMapper (domain : Name) (name : NumberedName) : DomainMapper where
  displayName := name.htmlName
  className := "numbered-domain"
  dataToSearchables :=
    "(domainData) =>\
        \n  Object.entries(domainData.contents).map(([key, value]) => ({\
        \n    searchKey: `${value[0].data.htmlName} ${value[0].data.number}` +\
        \n      (value[0].data.text ? `: ${value[0].data.text}` : ''),\
        \n    address: `${value[0].address}#${value[0].id}`,\
        \n    domainId: '"
      ++ domain.toString
      ++ "',\
        \n    ref: value,\
        \n  }))"

/-- The numbers of numbered things, and the state of their counters, saved during traversal. -/
structure NumberingState where
  /-- Each numbered thing's number. -/
  numbers : Array (InternalId × String) := #[]
  /-- Each counter's prefix, which is empty or a section number, and its latest count. -/
  counters : Array (Name × String × Nat) := #[]
  /-- The latest count of the things numbered under each parent. -/
  subCounters : Array (InternalId × Nat) := #[]
  /-- The letter of each thing that's numbered under a parent, such as {lit}`a`. -/
  subLabels : Array (InternalId × String) := #[]
deriving ToJson, FromJson

/-- The key of the numbering state in the traversal state. -/
abbrev numberingKey : Lean.Name := `Verso.Stem.numbering

/-- The numbering state, which is empty at first. -/
def numberingState (state : TraverseState) : NumberingState :=
  match state.get? numberingKey with
  | some (.ok s) => s
  | _ => {}

/-- The number of the numbered thing with the given ID, if it has one. -/
public def TraverseState.numberOf? (state : TraverseState) (id : InternalId) : Option String :=
  (numberingState state).numbers.find? (·.1 == id) |>.map (·.2)

/--
The letter of the thing with the given ID, if it's numbered under a parent. The letter is its
number's last part, such as {lit}`a` in {lit}`3a`.
-/
public def TraverseState.subLabel? (state : TraverseState) (id : InternalId) : Option String :=
  (numberingState state).subLabels.find? (·.1 == id) |>.map (·.2)

/--
The letters of the things numbered under a parent, given their count: {lit}`a` to {lit}`z`, then
{lit}`aa`, {lit}`ab` and so on.
-/
def subLetters (n : Nat) : String :=
  let last := Char.ofNat ('a'.toNat + (n - 1) % 26) |>.toString
  if n ≤ 26 then last else subLetters ((n - 1) / 26) ++ last
decreasing_by grind

/--
The section number that a counter's numbers start with in the current context, or the empty string
for numbering through the document.
-/
def counterPrefix (ctx : TraverseContext) (counter : Name) : String :=
  match ctx.numberingSchemes.find? counter with
  | some (.withinSections depth) =>
    -- The root section is unnumbered and comes first.
    let nums := ctx.sectionNumber.extract 1 (depth + 1)
    match nums.mapM id with
    | some nums => if nums.size == depth then sectionNumberString nums else ""
    | none => ""
  | none => ""

/--
Assigns the next number of a counter to the thing with the given ID, unless it already has one, and
returns its number.

Things keep their numbers in later traversal passes, so the first pass numbers things in document
order.
-/
public def assignNumber
    [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m]
    (id : InternalId) (counter : Name)
    : m String := do
  if let some n := (← get).numberOf? id then return n
  let st := numberingState (← get)
  let pre := counterPrefix (← read) counter
  let count :=
    match st.counters.find? (·.1 == counter) with
    | some (_, pre', n) => if pre' == pre then n + 1 else 1
    | none => 1
  let number := pre ++ toString count
  let counters := st.counters.filter (·.1 != counter) |>.push (counter, pre, count)
  modify (·.set numberingKey { st with numbers := st.numbers.push (id, number), counters })
  return number

/--
Assigns the next number under a parent to the thing with the given ID, unless it already has one, and
returns its number. The number is the parent's followed by a letter, such as {lit}`3a`, and it is
{name}`none` if the parent has no number.
-/
public def assignSubNumber [Monad m] [MonadStateOf TraverseState m] (id parent : InternalId)
    : m (Option String) := do
  if let some n := (← get).numberOf? id then return some n
  let some parentNumber := (← get).numberOf? parent
    | return none
  let st := numberingState (← get)
  let count := (st.subCounters.find? (·.1 == parent) |>.map (·.2) |>.getD 0) + 1
  let letter := subLetters count
  let number := parentNumber ++ letter
  let subCounters := st.subCounters.filter (·.1 != parent) |>.push (parent, count)
  let st := {
    st with
    numbers := st.numbers.push (id, number)
    subCounters
    subLabels := st.subLabels.push (id, letter)
  }
  modify (·.set numberingKey st)
  return some number

/--
Numbers the thing with the given ID with a counter, and makes it a target of references in a domain.
Returns its number.

A thing with a parent is numbered under it, unless the parent has no number.

With a tag, references in the domain find the thing by that tag. Without one, the thing still gets an
anchor in HTML and a label in TeX, but references can't find it.

The domain's things appear in the quick-jump search box, which shows each one's name, number and
text. The text is usually a caption or a statement, without formatting.
-/
public def registerNumbered
    [Monad m] [MonadReaderOf TraverseContext m] [MonadStateOf TraverseState m] [MonadBuildLog m]
    (id : InternalId) (domain counter : Name) (name : NumberedName) (tag? : Option String)
    (text : String := "") (parent? : Option InternalId := none)
    : m String := do
  let sub? ← parent?.bindM (assignSubNumber id)
  let number ← sub?.getDM (assignNumber id counter)
  let path ← (·.path) <$> read
  -- Untagged things are saved under their anchor, so that the search box finds them.
  let key? ←
    match tag? with
    | some tag => pure <| (← providedTag id path tag).map fun _ => tag
    | none => do
      let _ ← externalTag id path s!"{name.htmlName}-{number}"
      pure <| (← get).externalTags[id]?.map (·.htmlId.toString)
  if let some key := key? then
    let data :=
      json% {
        "number": $number,
        "htmlName": $name.htmlName,
        "texName": $name.texName,
        "text": $text,
        "tagged": $tag?.isSome
      }
    modify fun st =>
      st.saveDomainObject domain key id
        |>.saveDomainObjectData domain key data
        |>.setDomainTitle domain name.htmlPlural
        |>.addQuickJumpMapper domain (numberedDomainMapper domain name)
  return number

/-- The TeX label of the numbered thing with the given ID, if it has one. -/
public def TraverseState.numberedLabel? (state : TraverseState) (id : InternalId) : Option String :=
  state.externalTags[id]? |>.map (labelForTeX ·.htmlId)

/-- A reference's resolved target: its link, number and name. -/
public structure NumberedTarget where
  link : Link
  number : String
  htmlName : String
  texName : String
deriving ToJson, FromJson

public section
/--
A reference to a numbered thing by its tag.

A reference with text is a link with that text. A reference without text is a link that shows the
thing's name and number. In HTML, these are the name's HTML text and Verso's number, such as
{lit}`Figure 3`. In TeX, the reference is the name's command followed by {lit}`\ref`, so the
document class chooses both the wording and the number, such as {lit}`Fig. 3` in LNCS.
-/
inline_extension Inline.numberedRef (domain : Name) (tag : String)
    (target : Option NumberedTarget := none) where
  data := json%{"domain": $domain, "tag": $tag, "target": $target}
  traverse _ data content := do
    let .ok domain := data.getObjValAs? Name "domain" | pure none
    let .ok tag := data.getObjValAs? String "tag" | pure none
    if (data.getObjValAs? NumberedTarget "target").isOk then return none
    let st ← get
    let .ok link := st.resolveDomainObject domain tag | return none
    let some obj := st.getDomainObject? domain tag | return none
    -- Untagged things are in the domain only for the search box.
    let .ok true := obj.data.getObjValAs? Bool "tagged" | return none
    let .ok number := obj.data.getObjValAs? String "number" | return none
    let .ok htmlName := obj.data.getObjValAs? String "htmlName" | return none
    let .ok texName := obj.data.getObjValAs? String "texName" | return none
    let target := { link, number, htmlName, texName : NumberedTarget }
    return some <| .other (Inline.numberedRef domain tag (some target)) content
  toHtml :=
    open Verso.Output.Html in
    some <| fun go _ data content => do
      match data.getObjValAs? NumberedTarget "target" with
      | .ok t =>
        let text ← if content.isEmpty then pure (Lean.Html.text s!"{t.htmlName} {t.number}")
          else (.seq ·) <$> content.mapM go
        pure html%{<a href={t.link.link}>{text}</a>}
      | .error _ =>
        let domain := (data.getObjValAs? Name "domain").toOption.getD .anonymous
        let tag := (data.getObjValAs? String "tag").toOption.getD ""
        reportError (unresolvedRefMessage (← HtmlT.state) (some domain) tag)
        (.seq ·) <$> content.mapM go
  toTeX :=
    open Verso.Output.TeX in
    some <| fun go _ data content => do
      match data.getObjValAs? NumberedTarget "target" with
      | .ok t =>
        let label := labelForTeX t.link.htmlId
        if content.isEmpty then
          pure <| .raw s!"{t.texName}~\\ref\{{label}}"
        else
          pure <| .seq #[.raw s!"\\hyperref[{label}]\{", .seq (← content.mapM go), .raw "}"]
      | .error _ =>
        let domain := (data.getObjValAs? Name "domain").toOption.getD .anonymous
        let tag := (data.getObjValAs? String "tag").toOption.getD ""
        reportError (unresolvedRefMessage (← Doc.TeX.state) (some domain) tag)
        (.seq ·) <$> content.mapM go
end

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

/-- The arguments of a reference role for numbered things. -/
public structure NumberedRefArgs where
  /-- The tag of the thing. -/
  tag : String

public meta instance : FromArgs NumberedRefArgs m where
  fromArgs := NumberedRefArgs.mk <$> .positional `tag .string

end

/--
The expander of a reference role for the numbered things in a domain.

Each domain has its own reference role, which is a {lit}`role` definition whose value is this
function applied to the domain's name.
-/
public meta def numberedRefRole (domain : Name) : RoleExpanderOf NumberedRefArgs
  | { tag }, content => do
    let content ← content.mapM elabInline
    ``(Verso.Doc.Inline.other (Inline.numberedRef $(quote domain) $(quote tag)) #[ $content,* ])
