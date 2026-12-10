/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso
public meta import Verso

set_option doc.verso true

/-!
A small genre for generated test documents. Its extensions accept any valid arguments and contents,
so generated documents elaborate without errors whatever their structure.
-/

namespace VersoGen.Genre

open Lean Verso Doc Elab ArgParse

/-- The metadata that a part of a test document may set. -/
public structure TestGenre.PartMetadata where
  tag : Option String := none
  draft : Bool := false
  shortTitle : Option String := none
deriving Repr

/-- A genre with no extensions of its own, used by the minimal genre profile. -/
@[expose] public def TestGenre : Genre where
  PartMetadata := TestGenre.PartMetadata
  Block := Empty
  Inline := Empty
  TraverseContext := Unit
  TraverseState := Unit

/-- The arguments of the {lit}`aside` directive. -/
public structure AsideArgs where
  title : String

section

variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

public meta instance : FromArgs AsideArgs m := ⟨AsideArgs.mk <$> .positional `title .string⟩

end

/-- Groups its blocks, and discards their changes to the environment. -/
@[directive]
public meta def note : IncrementalDirectiveExpanderOf Unit
  | (), blocks => do
    return Incremental.elabChildrenThen blocks (fun xs => ``(Verso.Doc.Block.concat $xs))
      (withoutModifyingEnv := true)

/-- Groups its blocks under a title. -/
@[directive]
public meta def aside : IncrementalDirectiveExpanderOf AsideArgs
  | {title}, blocks => do
    return Incremental.elabChildrenThen blocks fun xs =>
      ``(Verso.Doc.Block.concat
          (#[Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote title)]] ++ $xs))

/--
The titles of the {lit}`topic` directives that contain the block being elaborated, innermost first.
-/
meta initialize topicTitlesExt : EnvExtension (List String) ← registerEnvExtension (pure [])

/--
Groups its blocks under a title, which the role {lit}`inTopic` in its blocks reports.
-/
@[directive]
public meta def topic : IncrementalDirectiveExpanderOf AsideArgs
  | {title}, blocks => do
    modifyEnv (topicTitlesExt.modifyState · (title :: ·))
    let popTitle : DocElabM Unit := modifyEnv (topicTitlesExt.modifyState · (·.drop 1))
    return Incremental.elabChildrenThen blocks (fun xs => ``(Verso.Doc.Block.concat $xs))
      (cleanup := popTitle)

/--
Logs the title of the innermost {lit}`topic` directive that contains it, and inserts its contents
unchanged.
-/
@[role]
public meta def inTopic : RoleExpanderOf Unit
  | (), contents => do
    match topicTitlesExt.getState (← getEnv) with
    | title :: _ => logInfo m!"in the topic {title}"
    | [] => logInfo "outside of any topic"
    let contents ← contents.mapM elabInline
    ``(Verso.Doc.Inline.concat #[$contents,*])

/-- The words defined by the {lit}`defines` code blocks elaborated so far. -/
meta initialize definedWordsExt : EnvExtension (List String) ← registerEnvExtension (pure [])

/--
Defines each line of its contents as a word, logs the words at its contents, and shows its contents
as a code block.
-/
@[code_block]
public meta def defines : CodeBlockExpanderOf Unit
  | (), str => do
    let words := str.getVersoCodeBlock.splitOn "\n" |>.filter (!·.isEmpty)
    modifyEnv (definedWordsExt.modifyState · (words ++ ·))
    logInfoAt str m!"defines {", ".intercalate words}"
    ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock))

/-- Priority 1 for a code block {name}`defines`, and 0 for every other block. -/
meta def definesFirst (b : Lean.Doc.VersoBlock) : CallbackM Nat :=
  return if (Lean.Doc.CodeBlockView.of b).any (·.name?.any (·.getId == `defines)) then 1 else 0

/--
Groups its blocks, elaborates its {name}`defines` code blocks first, and discards its blocks'
changes to the environment.
-/
@[directive]
public meta def exhibit : IncrementalDirectiveExpanderOf Unit
  | (), blocks => do
    return Incremental.elabChildrenThen blocks (fun xs => ``(Verso.Doc.Block.concat $xs))
      (withoutModifyingEnv := true) (priority := definesFirst)

/--
Logs whether its text is a word defined by a {name}`defines` code block, and inserts its contents
unchanged.
-/
@[role]
public meta def mention : RoleExpanderOf Unit
  | (), contents => do
    let word := inlinesToString (← getEnv) (contents.map (·.raw))
    if (definedWordsExt.getState (← getEnv)).contains word then logInfo m!"{word} is defined"
    else logInfo m!"{word} isn't defined"
    let contents ← contents.mapM elabInline
    ``(Verso.Doc.Inline.concat #[$contents,*])

/-- Emphasizes its contents. -/
@[role]
public meta def highlight : RoleExpanderOf Unit
  | (), contents => do
    let contents ← contents.mapM elabInline
    ``(Verso.Doc.Inline.emph #[$contents,*])

/-- The text of the last use of the role {lit}`term` that the environment records. -/
meta initialize lastTermExt : EnvExtension (Option String) ← registerEnvExtension (pure none)

/--
Logs the text of the last use of {lit}`term` that the environment records, records its own text in
the environment, and inserts its contents unchanged.
-/
@[role]
public meta def term : RoleExpanderOf Unit
  | (), contents => do
    match lastTermExt.getState (← getEnv) with
    | some text => logInfo m!"the last term was {text}"
    | none => logInfo "the first term"
    let text := inlinesToString (← getEnv) (contents.map (·.raw))
    modifyEnv (lastTermExt.setState · (some text))
    let contents ← contents.mapM elabInline
    ``(Verso.Doc.Inline.concat #[$contents,*])

/-- The number of uses of the role {lit}`elaborationCount` that this process has elaborated. -/
meta initialize elaborationCountRef : IO.Ref Nat ← IO.mkRef 0

/--
Inserts the number of uses of this role that the process has elaborated, this use included, in
place of its contents.

After an edit before a use, the language server elaborates the use again and inserts a larger
number than an elaboration from scratch, with the same messages.
-/
@[role]
public meta def elaborationCount : RoleExpanderOf Unit
  | (), _ => do
    let count ← elaborationCountRef.modifyGet fun n => (n + 1, n + 1)
    ``(Verso.Doc.Inline.text $(quote (toString count)))

/-- Shows its contents as a code block. -/
@[code_block]
public meta def plain : CodeBlockExpanderOf Unit
  | (), str => ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock))

/-- A thematic break, which elaborates to an empty block. -/
@[block_command]
public meta def separator : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.concat #[])

/-! # A Directive With Extraction -/

namespace Harvest

/-- The state of a {lit}`harvest`: its crops so far and the result of its count of the sowings. -/
public meta structure Basket where
  crops : Array String := #[]
  count? : Option String := none
deriving TypeName

/-- The first line of a code block's contents. -/
meta def firstLine (str : Lean.Doc.VersoCodeBlock) : String :=
  (str.getVersoCodeBlock.splitOn "\n")[0]?.getD ""

/--
Shows its contents as a code block. Inside a {lit}`harvest`, the directive extracts it and shows
the count of the sowings after it.
-/
@[code_block]
public meta def sowing : CodeBlockExpanderOf Unit
  | (), str => ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock))

/--
Shows its code. Inside a {lit}`harvest`, the directive extracts it and shows the count of the
sowings after it.
-/
@[role]
public meta def crop : RoleExpanderOf Unit
  | (), contents => do
    ``(Verso.Doc.Inline.code $(quote (inlinesToString (← getEnv) (contents.map (·.raw)))))

/-- Priority 2 for a code block {name}`sowing`, priority 0 for a role {name}`crop`. -/
meta def select : Incremental.ContentView → CallbackM (Option Nat)
  | .block (.codeblock v) => return if v.name?.any (·.getId == `sowing) then some 2 else none
  | .inline (.role v) => return if v.name.getId == `crop then some 0 else none
  | _ => return none

/--
Elaborates a sowing or a crop. Each logs the crops before it, and a crop logs the count, which runs
after the sowings and before the crops. Both show the count's result.
-/
meta def elabPiece (results : Array Ident) :
    Incremental.ContentView → StateT Basket DocElabM Term
  | .block (.codeblock v) => do
    let line := firstLine v.content
    logInfoAt v.content m!"sowing {line} after {(← get).crops}"
    modify fun s => { s with crops := s.crops.push line }
    let some count := (results[0]? : Option Ident) | throwError "A harvest has a count"
    ``(Verso.Doc.Block.code ($(quote v.content.getVersoCodeBlock) ++ $count))
  | .inline (.role v) => do
    let text := inlinesToString (← getEnv) (v.content.map (·.raw))
    logInfo m!"crop {text} after {(← get).crops}, {(← get).count?.getD "before the count"}"
    modify fun s => { s with crops := s.crops.push text }
    let some count := (results[0]? : Option Ident) | throwError "A harvest has a count"
    ``(Verso.Doc.Inline.code ($(quote text) ++ " " ++ $count))
  | _ => throwUnsupportedSyntax

/-- The count of the sowings, which runs after them and before the crops. -/
meta def count : Incremental.Step Basket where
  priority := 1
  run := do
    let result := s!"{(← get).crops.size} sown"
    modify fun s => { s with count? := some result }
    ``($(quote result))

/-- The list of every crop, which runs after the crops. -/
meta def gather : Incremental.Step Basket where
  run := do
    logInfo m!"gathered {(← get).crops}"
    ``($(quote s!"gathered {(← get).crops.size}"))

/--
Groups its blocks under a paragraph that lists its sowings and crops. It extracts its code blocks
{name}`sowing` and roles {name}`crop` at any depth.
-/
@[directive]
public meta def harvest : IncrementalDirectiveExpanderOf Unit
  | (), blocks =>
    return Incremental.extractThen blocks select {} elabPiece (steps := #[count, gather])
      fun basket blocks => return Incremental.elabChildrenThen blocks fun xs =>
        let title := s!"harvest of {basket.crops}"
        ``(Verso.Doc.Block.concat
          (#[Verso.Doc.Block.para #[Verso.Doc.Inline.text $(quote title)]] ++ $xs))
