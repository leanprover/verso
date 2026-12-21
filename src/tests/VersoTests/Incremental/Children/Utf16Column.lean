/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
import Errata
public import Verso
meta import Lean.Elab.Frontend
meta import Verso
meta import VersoTests.Incremental.DocsCommandSnapshots
meta import VersoTests.Incremental.Children.Reuse

set_option doc.verso true

/-!
Tests of the reuse of a child of a block after an edit before the child on its line. A failure means
that a reused child keeps a value or a message that depends on its column in UTF-16 code units or in
characters, while that column changed.

This module registers a block expander for paragraphs, which is tried before the built-in one. It
accepts the paragraphs that contain the role {lit}`lspColumn`, and it elaborates each role of the
paragraph as a child.
-/

namespace Verso.Tests.Incremental.Children.Utf16Column

open Lean Elab Command Language Verso.Doc.Elab
open Verso.Tests.Incremental.DocsCommandSnapshots (elabInput waitForAll)
open Verso.Tests.Incremental.Children.Reuse (reportedAt docs)

meta unsafe def evalDocUnsafe (env : Environment) (opts : Options) (n : Name) :
    IO (Verso.Doc.VersoDoc Verso.Doc.Genre.none) :=
  IO.ofExcept <| env.evalConst (Verso.Doc.VersoDoc Verso.Doc.Genre.none) opts n (checkMeta := false)

/--
Evaluates the document that the constant {name}`n` of {name}`env` defines. The constant needn't be
{lit}`meta`, since the test module imports Verso's code as {lit}`meta`.
-/
@[implemented_by evalDocUnsafe]
meta opaque evalDoc (env : Environment) (opts : Options) (n : Name) :
    IO (Verso.Doc.VersoDoc Verso.Doc.Genre.none)

/-- Logs the column of the role's start in UTF-16 code units and elaborates to that column as text. -/
@[role]
public meta def lspColumn : RoleExpanderOf Unit
  | (), _ => do
    let column := ((← getFileMap).utf8PosToLspPos (← getRef).getPos!).character
    logInfo m!"UTF-16 column {column}"
    ``(Verso.Doc.Inline.text $(quote (toString column)))

/-- Whether {name}`stx` is a role. -/
meta def isRoleInline (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Doc.Parser.Inline.role

/--
An incremental block expander for the paragraphs that contain the role {name}`lspColumn`. It
elaborates the paragraph's roles as children with {name}`Incremental.elabChildrenByPriority`, and
its other inlines itself.
-/
@[block_expander Lean.Doc.Parser.Block.para, incremental]
public meta def paragraphWithRolesAsChildren : BlockExpander
  | .para v => do
    unless v.content.any (·.raw.reprint.any (·.startsWith "{lspColumn")) do throwUnsupportedSyntax
    let genre := (← readThe DocElabContext).genreSyntax
    let roles ← Incremental.elabChildrenByPriority (v.content.map (·.raw) |>.filter isRoleInline)
      fun stx _ => elabInline ⟨stx⟩
    let mut inlines := #[]
    let mut next := 0
    for i in v.content do
      if isRoleInline i.raw then
        inlines := inlines.push roles[next]!
        next := next + 1
      else inlines := inlines.push (← elabInline i)
    ``(Verso.Doc.Block.para (genre := $(⟨genre⟩)) #[$inlines,*])
  | _ => throwUnsupportedSyntax

/-- A document with a list item whose paragraph starts with {name}`before`, followed by the role. -/
meta def document (before : String) : String :=
  "open Verso.Tests.Incremental.Children.Utf16Column\n" ++
    docs s!"* Ivy {before}\{lspColumn}[] climbs.\n\n* Moss covers the stones.\n"

/-
After an edit before a child on its line that keeps the child's byte position, the child's value and
messages equal a fresh elaboration's. The edits change the column in UTF-16 code units and keep the
column in characters, or the reverse.
-/
/--
info: 😀é to 漢字: same messages true, same value true
漢字 to 😀é: same messages true, same value true
😀 to éé: same messages true, same value true
éé to 😀: same messages true, same value true
-/
#test_msgs in
run_cmd do
  let mut out := #[]
  for (old, new) in [("😀é ", "漢字 "), ("漢字 ", "😀é "), ("😀 ", "éé "), ("éé ", "😀 ")] do
    let before ← elabInput (document old) none
    waitForAll (toSnapshotTree before.initialSnap)
    let after ← elabInput (document new) (some before)
    let afterTree := toSnapshotTree after.initialSnap
    waitForAll afterTree
    let fresh ← elabInput (document new) none
    let freshTree := toSnapshotTree fresh.initialSnap
    waitForAll freshTree
    -- The document's constant is private, so it is found by its name in the source.
    let value (st : IncrementalState) : CommandElabM String := do
      let env := st.commandState.env
      let some name := env.constants.map₂.toList.findSome? fun (c, _) =>
          if privateToUserName c == `trees then some c else none
        | return "the document is not defined"
      return toString (repr (← evalDoc env (← getOptions) name).toPart)
    let a ← reportedAt afterTree
    let f ← reportedAt freshTree
    out := out.push s!"{old.trimAsciiEnd} to {new.trimAsciiEnd}: same messages {a == f}, \
      same value {(← value after) == (← value fresh)}"
    unless a == f do
      out := out.push s!"after the edit: {a.map (·.2)}\nfresh: {f.map (·.2)}"
  logInfo ("\n".intercalate out.toList)
