/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Elab.Command
public meta import Verso.Doc.Concrete.Environment
meta import Verso.Doc.Elab.Monad

set_option doc.verso true

/-!
Digests of the values of a Verso document and of its top-level blocks, which the fuzzer's semantic
oracle compares between the re-elaborating server and a cold elaboration. Generated documents import
this module, and the fuzzer's servers set its option.

With the option {lit}`verso.valueDigest`, a linter reports an informational message with a
digest of the value of each top-level block of a {lit}`#doc` document that has a definition, at the
block, and a digest of the value of the document's constant. A digest covers the
type and value of the definition and, at any depth, the types and values of the constants of the
current module that they refer to. Of a theorem, it covers only the type. It doesn't depend on the
names of the current module's constants, on the names of bound variables or of universe parameters,
or on metadata.
-/

/-- Reports digests of the values of Verso documents and of their top-level blocks. -/
register_option verso.valueDigest : Bool := {
  defValue := false
  descr := "if true, report a digest of the value of each top-level block of a Verso document and \
    of the document"
}

namespace VersoGen.Fuzz.ValueDigest

open Lean Elab Command
open Verso.Doc.Concrete (docEnvironmentExt)
open Verso.Doc.Elab (blockDefinitionName)

/-- The first line of the message with the digest of a top-level block's value. -/
meta def blockHeading : String := "value digest of the top-level block"

/-- The first line of the message with the digest of a document's value. -/
meta def documentHeading : String := "value digest of the document"

/-- Computes digests, with the digests of constants and of expressions computed so far. -/
abbrev DigestM := StateT (Std.HashMap Name UInt64 × Std.HashMap Expr UInt64) CoreM

/-- The digest of a universe level, which leaves out the names of its parameters. -/
meta def levelDigest : Level → UInt64
  | .zero => 1
  | .succ l => mixHash 2 (levelDigest l)
  | .max l₁ l₂ => mixHash 3 (mixHash (levelDigest l₁) (levelDigest l₂))
  | .imax l₁ l₂ => mixHash 4 (mixHash (levelDigest l₁) (levelDigest l₂))
  | .param _ => 5
  | .mvar _ => 6

mutual

/--
The digest of the constant {name}`n`. A definition of the current module is digested by its type and
value, another constant of the current module by its type, and an imported constant by its name.
-/
meta partial def constDigest (n : Name) : DigestM UInt64 := do
  let env ← getEnv
  if env.getModuleIdxFor? n |>.isSome then return mixHash 7 (hash n)
  let some info := env.find? n | return mixHash 7 (hash n)
  if let some d := (← get).1[n]? then return d
  -- A constant that refers to itself has this digest inside its own value.
  modify fun (cs, es) => (cs.insert n 8, es)
  let d ← match info with
    | .defnInfo v => do pure <| mixHash (← exprDigest v.type) (← exprDigest v.value)
    | .thmInfo v => do pure <| mixHash 9 (← exprDigest v.type)
    | .opaqueInfo v => do pure <| mixHash 10 (← exprDigest v.type)
    | _ => do pure <| mixHash 11 (← exprDigest info.type)
  modify fun (cs, es) => (cs.insert n d, es)
  return d

/--
The digest of the expression {name}`e`, which leaves out the names of the current module's
constants, of bound variables and of universe parameters, and the metadata.
-/
meta partial def exprDigest (e : Expr) : DigestM UInt64 := do
  if let some d := (← get).2[e]? then return d
  let d ← match e with
    | .bvar i => pure <| mixHash 12 (hash i)
    | .fvar _ => pure 13
    | .mvar _ => pure 14
    | .sort l => pure <| mixHash 15 (levelDigest l)
    | .const n ls => do
      pure <| mixHash 16 (ls.foldl (fun h l => mixHash h (levelDigest l)) (← constDigest n))
    | .app f a => do pure <| mixHash 17 (mixHash (← exprDigest f) (← exprDigest a))
    | .lam _ t b bi => do
      pure <| mixHash (mixHash 18 (hash bi)) (mixHash (← exprDigest t) (← exprDigest b))
    | .forallE _ t b bi => do
      pure <| mixHash (mixHash 19 (hash bi)) (mixHash (← exprDigest t) (← exprDigest b))
    | .letE _ t v b nondep => do
      pure <| mixHash (mixHash 20 (hash nondep))
        (mixHash (← exprDigest t) (mixHash (← exprDigest v) (← exprDigest b)))
    | .lit l => pure <| mixHash 21 (hash l)
    | .mdata _ e => exprDigest e
    | .proj s i e => do pure <| mixHash (mixHash 22 (hash s)) (mixHash (hash i) (← exprDigest e))
  modify fun (cs, es) => (cs, es.insert e d)
  return d

end

/-- The digest {name}`d` as 16 hexadecimal digits. -/
meta def hex (d : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 d.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/--
Logs the digest of the constant {name}`n` at {name}`ref` with the first line {name}`heading`, if
the environment contains {name}`n`.
-/
meta def logDigest (ref : Syntax) (heading : String) (n : Name) : CommandElabM Unit := do
  unless (← getEnv).contains n do return
  let d ← liftCoreM <| (constDigest n).run' ({}, {})
  logInfoAt ref m!"{heading}\n{hex d}"

/--
Reports the digests of the document's values after a command of a {lit}`#doc` document, when the
option {lit}`verso.valueDigest` is set.

After a command with top-level blocks, it reports the digest of each block's definition at the
block. After the last block, it also reports the digest of the document's constant at the
document's end.
-/
meta def valueDigestLinter : Linter where
  run stx := do
    unless (← getOptions).getBool `verso.valueDigest false do return
    let versoEnv := docEnvironmentExt.getState (← getEnv)
    let docName := versoEnv.ctx.docConstName
    if docName.isAnonymous then return
    let endRef (pos : String.Pos.Raw) := Syntax.atom (.synthetic pos pos) ""
    -- The command's blocks are the last ones that received block definition names.
    let logBlockDigests (blocks : Array Syntax) : CommandElabM Unit := do
      let first := versoEnv.partState.nextBlockIndex - blocks.size
      for h : i in [0:blocks.size] do
        logDigest blocks[i] blockHeading (blockDefinitionName docName (first + i))
    match stx.getKind with
    | `Verso.Doc.Concrete.addBlockCmd | `Verso.Doc.Concrete.addLastBlockCmd =>
      logBlockDigests stx[0].getArgs
      if stx.getKind == `Verso.Doc.Concrete.addLastBlockCmd then
        logDigest (endRef (← getFileMap).source.rawEndPos) documentHeading docName
    | `Verso.Doc.Concrete.replaceDoc =>
      -- The blocks right after the arrow that begin with a Lean comment are in the command.
      logBlockDigests stx[6].getArgs
      logDigest (endRef (← getFileMap).source.rawEndPos) documentHeading docName
    | _ => pure ()

meta initialize addLinter valueDigestLinter
