/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso.Code.Highlighted
public import VersoSearch.DomainSearch
public import VersoStem.Domains
public import VersoStem.Font
public import VersoStem.Traverse

set_option doc.verso true

public section

open Lean (Name Json ToJson)
open Verso.Multi
open Verso.Stem

namespace Verso.Stem

open Verso.Search in
/--
Quick jump configuration for definitions in examples
-/
def exampleDomainMapper : DomainMapper := {
  displayName := "Example Definition",
  className := "example-def",
  -- This is a bit of a hack. Examples with repeated names should really get differing canonical
  -- names, but it's unclear what to use for them. Perhaps it should be the concatenated tags of the
  -- containing sections, with a sequence number in case of further duplication? For now, this
  -- fairly complicated mapper does the job. It'd also be good to have a way to show metadata in the
  -- quick-jump box, with different styling.
  dataToSearchables :=
    "(domainData) => {
  const byName = Object.entries(domainData.contents).flatMap(([key, value]) =>
    value.map(v => ({
      context: v.data[`${v.address}#${v.id}`].context,
      name: v.data[`${v.address}#${v.id}`].display,
      address: `${v.address}#${v.id}`
    }))).reduce((acc, obj) => {
      const key = obj.name;
      if (!acc.hasOwnProperty(key)) acc[key] = [];
      acc[key].push(obj);
      return acc;
    }, {})
  return Object.entries(byName).flatMap(([key, value]) => {
    if (value.length === 0) { return []; }
    const firstCtxt = value[0].context;
    let prefixLength = 0;
    for (let i = 0; i < firstCtxt.length; i++) {
      if (value.every(v => i < v.context.length && v.context[i] === firstCtxt[i])) {
        prefixLength++;
      } else break;
    }
    return value.map((v) => ({
      searchKey: v.context.slice(prefixLength).concat(v.name).join(' › '),
      address: v.address,
      domainId: 'Verso.Genre.Manual.example',
      ref: value
    }));
  });
}"
  : DomainMapper }.setFont { family := .code }

section

open SubVerso.Highlighting

/--
Extracts all names that are marked as definition sites, with both their occurrence in the source and
the underlying name.
-/
partial def definedNames : Highlighted → Array (Name × String)
  | .token ⟨.const n _ _ true _, s⟩ => #[(n, s)]
  | .token _ => #[]
  | .span _ hl | .tactics _ _ _ hl => definedNames hl
  | .seq hls => hls.map definedNames |>.foldl (· ++ ·) #[]
  | .text .. | .point .. | .unparsed .. => #[]

variable [Monad m] [MonadReader TraverseContext m] [MonadStateOf TraverseState m]

/--
Saves a set of example definitions to the xref database with the expected metadata.
-/
def saveExampleDefs (id : InternalId) (definedNames : Array (Name × String)) : m Unit := do
  let key := (ToJson.toJson id).compress
  let assignedIds : Option (Except String Json) := (← get).get? `Verso.Genre.Manual.saveExampleDefs
  let assignedIds := assignedIds.bind (·.toOption) |>.getD (Json.mkObj [])
  let mut theseIds := if let .ok v@(.obj _) := assignedIds.getObjVal? key then v else Json.mkObj []

  let exampleBlock := (← read).propertyValue `Verso.Genre.Manual.exampleDefContext

  let context := (← read).headers.map (·.titleString)
  let context := exampleBlock.map context.push |>.getD context
  for (d, s) in definedNames do
    if d.isAnonymous then continue
    let thisId := theseIds.getObjValAs? InternalId d.toString |>.toOption
    let thisId ←
      if let some i := thisId then pure i
      else
        let i ← freshId
        theseIds := theseIds.setObjValAs! d.toString i
        pure i
    let d :=
      if let some ex := exampleBlock then s!"{d} (in {ex})" else d.toString
    let path ← (·.path) <$> read
    let _ ← externalTag thisId path d
    modify (·.saveDomainObject exampleDomain d thisId)
    if let some link := (← get).externalTags[thisId]? then
      modify (·.modifyDomainObjectData exampleDomain d fun v =>
        let v := if let .obj _ := v then v else .obj {}
        v.setObjVal! link.link (json%{"context": $context, "display": $s}))
  let assignedIds := assignedIds.setObjVal! key theseIds
  modify (·.set `Verso.Genre.Manual.saveExampleDefs assignedIds)
end
