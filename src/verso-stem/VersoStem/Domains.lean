/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Code.Highlighted
public import VersoStem.Traverse

set_option doc.verso true

public section

open Lean (Name)

namespace Verso.Stem

/-!
The names of the cross-reference domains for documented Lean entities. These names are part of
published cross-reference data.
-/

/-- The domain of documented constants. -/
def docstringDomain := `Verso.Genre.Manual.doc
/-- The domain of code suggestions. -/
def suggestionDomain := `Verso.Genre.Manual.doc.suggestion
/-- The domain of documented tactics. -/
def tacticDomain := `Verso.Genre.Manual.doc.tactic
/-- The domain of technical terms. -/
def technicalTermDomain := `Verso.Genre.Manual.doc.tech
/-- The domain of documented syntax kinds. -/
def syntaxKindDomain := `Verso.Genre.Manual.doc.syntaxKind
/-- The domain of documented options. -/
def optionDomain := `Verso.Genre.Manual.doc.option
/-- The domain of documented conversion tactics. -/
def convDomain := `Verso.Genre.Manual.doc.tactic.conv
/-- The domain of names that are defined in examples. -/
def exampleDomain := `Verso.Genre.Manual.example

def TraverseState.definitionIds (state : TraverseState) (ctxt : TraverseContext) : Lean.NameMap String := Id.run do
  let exampleBlock := ctxt.propertyValue `Verso.Genre.Manual.exampleDefContext
  let exampleDeco := exampleBlock.map (s!" (in {·})")
  if let some examples := state.domains.get? exampleDomain then
    let mut idMap := {}
    for (x, _) in examples.objects do
      -- Names can contain spaces inside `«»`, so the example's suffix is matched as a whole.
      let name? :=
        if let some deco := exampleDeco.filter (x.endsWith ·) then
          some (x.take (x.length - deco.length) |>.copy)
        else if x.endsWith ")" && (x.splitOn " (in ").length > 1 then none
        else some x
      if let some name := name? then
        if let .ok { htmlId := slug, .. } := state.resolveDomainObject exampleDomain x then
          idMap := idMap.insert name.toName slug.toString
    return idMap
  else return {}

def TraverseState.linksFromDomain
    (domain : Name) (canonicalName : String)
    (shortDescription description : String)
    (state : TraverseState) : Array Code.CodeLink :=
  state.resolveDomainObject domain canonicalName |>.toOption |>.toArray |>.map fun l =>
    { shortDescription, description, href := l.link }

def TraverseState.exampleLinks (name : String) (state : TraverseState) (ctxt? : Option TraverseContext) : Array Code.CodeLink := Id.run do
  let exampleBlock := ctxt?.bind (·.propertyValue `Verso.Genre.Manual.exampleDefContext)

  let name := exampleBlock.map (s!"{name} (in {·})") |>.getD name
  -- There's no `x` in the tooltip on the next line to avoid revealing suppressed namespaces
  state.linksFromDomain exampleDomain name "def" s!"Definition of example"

def TraverseState.localTargets (state : TraverseState) : Code.LinkTargets TraverseContext where
  const := fun x ctxt? =>
    state.linksFromDomain docstringDomain x.toString "doc" s!"Documentation for {x}" ++
    state.exampleLinks x.toString ctxt?
  option := fun x _ctxt? =>
    state.linksFromDomain optionDomain x.toString "doc" s!"Documentation for option {x}"
  keyword := fun k _ctxt? =>
    state.linksFromDomain tacticDomain k.toString "doc" "Documentation for tactic" ++
    state.linksFromDomain syntaxKindDomain k.toString "doc" "Documentation for syntax" ++
    state.linksFromDomain convDomain k.toString "doc" "Documentation for conv tactic"
