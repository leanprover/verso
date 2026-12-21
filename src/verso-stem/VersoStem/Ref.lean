/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso.Doc
public import Verso.Doc.TeX
public import Verso.Doc.Html
public import Verso.Doc.Elab
public import Verso.Output.TeX
public import Verso.Output.Html
public import Verso.SmartSuggestions
public import MultiVerso
public import VersoStem.Extension
public import VersoStem.Sections

public section

open Lean (Name Json ToJson FromJson quote)

open Verso.Doc Elab
open Verso.Multi
open Verso.ArgParse

namespace Verso.Stem

private structure RefInfo where
  canonicalName : String
  domain : Option Name
  remote : Option String
  resolvedDestination : Option Link := none
deriving BEq, ToJson, FromJson

/--
Renders the names among {name}`candidates` that are close to {name}`name`, as a suffix for the
error message about an unresolved cross-reference. Returns the empty string when no candidate is
close enough.
-/
def suggestRefTargets (candidates : Array String) (name : String) : String :=
  let suggestions := smartSuggestions candidates name (count := 5)
  if suggestions.isEmpty then ""
  else suggestions.foldl (init := "\nDid you mean one of these?") (· ++ s!"\n * `{·}`")

/--
The error message for a cross-reference to {name}`name` that traversal could not resolve.

When the name is absent from the domain, nearby names from the domain's contents in {name}`st`
are suggested. When the name is present, resolution failed for another reason, such as the name
having multiple targets. The resulting message preserves this.
-/
def unresolvedRefMessage (st : TraverseState) (domain : Option Name) (name : String) : String :=
  let domain := domain.getD sectionDomain
  if (st.getDomainObject? domain name).isSome then
    match st.resolveDomainObject domain name with
    | .error e => e
    | .ok _ =>
      s!"`{name}` in `{domain}` was not resolved during traversal; the document may need more traversal passes"
  else
    let candidates := st.domains[domain]?.map (·.canonicalNames) |>.getD #[]
    s!"No destination found for tag `{name}` in `{domain}`{suggestRefTargets candidates name}"

inline_extension Inline.ref (canonicalName : String) (domain : Option Name) (remote : Option String) (resolvedDestination : Option Link := none) where
  data := ToJson.toJson (RefInfo.mk canonicalName domain remote resolvedDestination)
  traverse := fun _ info content => do
    match FromJson.fromJson? (α := RefInfo) info with
    | .error e =>
      reportError e; pure none
    | .ok { canonicalName := name, domain, remote := none, resolvedDestination := none } =>
      let domain := domain.getD sectionDomain
      match (← get).resolveDomainObject domain name with
      | .error _ => return none
      | .ok dest =>
        return some <| .other (Inline.ref name (some domain) none (some dest)) content
    | .ok { canonicalName := name, domain := none, remote := some remote, resolvedDestination := none } =>
      return some <| .other (Inline.ref name (some sectionDomain) (some remote) none) content
    | .ok { resolvedDestination := some _, .. } | .ok { remote := some _, .. } =>
      pure none
  toTeX :=
    open Verso.Output.TeX in
    open Verso.Doc.TeX in
    some <| fun go _ info content => do
      match FromJson.fromJson? (α := RefInfo) info with
      | .error e =>
        reportError e; content.mapM go
      | .ok { canonicalName := name, domain, remote := none, resolvedDestination := none } =>
        reportError (unresolvedRefMessage (← Doc.TeX.state) domain name); content.mapM go
      | .ok { canonicalName := name, domain, remote := some remote, resolvedDestination := none } =>
        reportError ("No destination found for remote '" ++ remote ++ "' tag '" ++ name ++ "' in " ++ toString domain); content.mapM go
      | .ok {resolvedDestination := some dest, remote, ..} =>
        if remote.isSome then
          -- Inter-document links should be URLs
          pure <| makeLink dest.link (← content.mapM go)
        else
          -- Intra-document links should be page references
          let label := labelForTeX dest.htmlId
          pure \TeX{\hyperref[\Lean{label}]{\Lean{← content.mapM go}}" (p."~\pageref{\Lean{label}} ")"}

  toHtml :=
    open Verso.Output.Html in
    some <| fun go _ info content => do
      match FromJson.fromJson? (α := RefInfo) info with
      | .error e =>
        reportError e; content.mapM go
      | .ok { canonicalName := name, domain, remote := none, resolvedDestination := none } =>
        reportError (unresolvedRefMessage (← Doc.Html.HtmlT.state) domain name); content.mapM go
      | .ok { canonicalName := name, domain, remote := some remote, resolvedDestination := _ } =>
        let domain := domain |>.getD sectionDomain
        let remoteData ← readThe AllRemotes
        if let some r := remoteData[remote]? then
          if let some dom := r.domains[domain]? then
            if let some objs := dom[name]? then
              if h : objs.size = 1 then
                let obj := objs[0]
                let dest := obj.link.link
                return html%{<a href={dest} data-verso-remote={remote}>{← content.mapM go}</a>}
              else
                let dests := objs.map (s!" * {·.link.link}") |>.toList |> "\n".intercalate
                reportError s!"Remote `{remote}` domain `{domain}` contains multiple destinations for `{name}`:\n{dests}"
            else reportError s!"Remote `{remote}` contains domain `{domain}`, but not item `{name}`{suggestRefTargets dom.canonicalNames name}"
          else reportError s!"Remote `{remote}` does not contain domain `{domain}` (looking up `{name}`)"
        else reportError s!"Remote `{remote}` not found for tag `{name}` in domain `{domain}`"
        -- If any error was logged, just don't emit a link
        content.mapM go
      | .ok {resolvedDestination := some dest, ..} =>
        pure html%{<a href={dest.link}>{← content.mapM go}</a>}

section
open Lean
variable {m} [Monad m] [MonadError m]

structure RefArgs where
  canonicalName : String
  domain : Option Name
  remote : Option String := none

meta instance : FromArgs RefArgs m where
  fromArgs :=
    RefArgs.mk <$>
      .positional `canonicalName (ValDesc.string.as "canonical name (string literal)") <*>
      .named' `domain true <*>
      .named `remote stringOrName true
where
  stringOrName : ValDesc m String := {
    description := "remote name (string or identifier)"
    signature := .String ∪ .Ident
    get
      | .str s => pure s.getString
      | .name n => pure n.getId.toString
      | .num n => throwErrorAt n "Expected name or string literal, got {n.getNat}"
  }
end
/--
Inserts a reference to the provided tag.
-/
@[role]
meta def ref : RoleExpanderOf RefArgs
  | {canonicalName, domain, remote}, content => do
    let content ← content.mapM elabInline
    ``(Inline.other (Inline.ref $(quote canonicalName) $(quote domain) $(quote remote)) #[$content,*])
