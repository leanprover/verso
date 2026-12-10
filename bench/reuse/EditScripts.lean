/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Cli
import VersoGen.Edit.Script
import VersoGen.Server

set_option doc.verso true

open Cli VersoGen.Edit VersoGen.Genre VersoGen.TextEdit VersoGen.Server

def runGenerate (p : Parsed) : IO UInt32 := do
  let profile := p.positionalArg! "profile" |>.as! String
  let some genre := profile? profile
    | p.printError s!"unknown genre profile {profile}"; return 1
  let out := p.positionalArg! "out" |>.as! String
  let name := p.flag! "size" |>.as! String
  let some sizes := Sizes.ofName? name
    | p.printError s!"unknown size {name}"; return 1
  let sizes := { sizes with
    topLevelBlocks := (p.flag? "blocks").elim sizes.topLevelBlocks (·.as! Nat)
    parts := (p.flag? "parts").elim sizes.parts (·.as! Nat) }
  let params : Params := {
    sizes, proofWeight := p.flag! "proof-weight" |>.as! Nat
    reorderChance := p.flag! "reorder-chance" |>.as! Nat }
  let seed := p.positionalArg! "seed" |>.as! Nat
  let { script, outOfFuel } := generateScript genre params seed
    (p.positionalArg! "edits" |>.as! Nat)
  for warning in outOfFuel.warnings seed do
    IO.eprintln s!"warning: {warning}"
  script.save out
  IO.println s!"{out}: {script.edits.size} edits"
  return 0

def runWrite (p : Parsed) : IO UInt32 := do
  let input : System.FilePath := p.positionalArg! "edits" |>.as! String
  let dir : System.FilePath := p.positionalArg! "dir" |>.as! String
  let seqs ← EditSequences.load input
  let stem := input.fileStem.getD "doc"
  let mut text := seqs.base
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / s!"{stem}_0.lean") text
  for seq in seqs.sequences, i in 1...(seqs.sequences.size + 1) do
    text := seq.foldl applyTextEdit text
    IO.FS.writeFile (dir / s!"{stem}_{i}.lean") text
  return 0

def runRegenerate (_ : Parsed) : IO UInt32 := do
  let mut generated := #[]
  for input in ← corpusScripts benchCorpus do
    let script ← EditScript.load input
    match script.provenance with
    | .byPath | .shrunk _ =>
      IO.println s!"{input}: left unchanged, since it wasn't generated"
    | .generated params seed edits =>
      let some genre := profile? script.profile
        | IO.eprintln s!"{input}: unknown genre profile {script.profile}"; return 1
      let { script, outOfFuel } := generateScript genre params seed edits
      for warning in outOfFuel.warnings seed do
        IO.eprintln s!"warning: {input}: {warning}"
      script.save input
      IO.println s!"{input}"
      IO.println s!"{← writeSequences input}"
      generated := generated.push input
  if let some reason ← unsupportedHere? then
    IO.eprintln reason
    return 1
  for input in generated do
    IO.println s!"{← recordReuse input}"
  return 0

def generateCmd : Cmd := `[Cli|
  generate VIA runGenerate;
  "Generates a document from a genre profile and a seed, then edits it, and writes the edit script \
    to <out>."

  FLAGS:
    size : String;         "The named sizes of the document: small, medium or very-large. They set \
                             the numbers of top-level blocks and parts and of children of \
                             containers."
    blocks : Nat;          "The number of top-level blocks, in place of the one of the named sizes."
    parts : Nat;           "The number of parts below the document, at any depth, in place of the \
                             one of the named sizes."
    "proof-weight" : Nat;  "How long each proof in generated Lean code sleeps, in milliseconds."
    "reorder-chance" : Nat; "The chance, in percent, that each edit sends its replacements to the \
                             language server in a random order that gives the same text."

  ARGS:
    profile : String;      "The genre profile: minimal or manual."
    seed : Nat;            "The seed of the document and its edits."
    edits : Nat;           "The number of edits wanted, at places spread uniformly over the \
                             document's nodes. The script has at most this many edits, and exactly \
                             as many unless the document runs out of nodes that take an edit."
    out : String;          "The file that the edit script is written to."

  EXTENSIONS:
    defaultValues! #[("size", "small"),
      ("proof-weight", toString ({} : Params).proofWeight),
      ("reorder-chance", toString ({} : Params).reorderChance)]
]

def regenerateCmd : Cmd := `[Cli|
  regenerate VIA runRegenerate;
  "Generates each edit script in `bench/reuse/corpus` again from the genre profile, parameters, \
    seed and number of edits that it records, and writes it. For each of these scripts, it writes \
    its edit sequences and its reuse report to `bench/reuse/expected`. Scripts that weren't \
    generated stay unchanged. It runs from the repository root."
]

def writeCmd : Cmd := `[Cli|
  write VIA runWrite;
  "Reads an edit script or edit sequences, and writes the base document and the document after \
    each edit sequence as Lean files in <dir>."

  ARGS:
    edits : String;        "The file with the edit script or edit sequences."
    dir : String;          "The directory that the Lean files are written to."
]

/-- Prints the command's help and returns 1, for a command line without a subcommand. -/
def printHelp (p : Parsed) : IO UInt32 := do
  p.printHelp
  return 1

def editScriptsCmd : Cmd := `[Cli|
  "verso-internal-edit-scripts" VIA printHelp;
  "Generates the reuse benchmark's edit scripts, regenerates its corpus and writes the documents of \
    edit scripts as Lean files."

  SUBCOMMANDS:
    generateCmd;
    regenerateCmd;
    writeCmd
]

public def main (args : List String) : IO UInt32 :=
  editScriptsCmd.validate args
