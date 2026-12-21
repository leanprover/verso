/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Lean.DocString.Syntax
import VersoManual

open Verso Genre Manual
open InlineLean

#doc (Manual) "Extensions" =>
%%%
tag := "extensions"
htmlSplit := .never
%%%

Verso's markup language features four extension points:
 * {tech}[Roles]
 * {tech}[Directives]
 * {tech}[Code blocks]
 * {tech}[Commands]

These can be used to extend Verso to support new documentation features.

# Syntax
%%%
tag := "extension-syntax"
%%%

All four extension points share a common syntax.
They are invoked by name, with a sequence of arguments.
These arguments may be positional or by name, and their values may be identifiers, string literals, or numbers.
Boolean flags may be passed by preceding their name with `-` or `+` for {lean}`false` or {lean}`true`, respectively.

:::paragraph
In this example, the directive `syntax` is invoked with the positional argument `term` and the named argument `title` set to `"Example"`.
The flag `check` is set to `false`.
It contains a descriptive paragraph and the code block `grammar`, which is invoked with no arguments:
````
:::syntax term (title := example) -check
This is an example grammar:
```grammar
term ::= term "<+-+>" term
```
:::
````
:::

:::paragraph
More formally, an invocation of an extension should match this grammar:
```
CALL := IDENT ARG*
ARG := VAL | "(" IDENT ":=" VAL ")" | "+" IDENT | "-" IDENT
VAL := IDENT | STRING | NUM
```
A `CALL` may occur after an opening fence on a code block.
It is mandatory after the opening colons of a directive, in the opening curly braces of a role, or in a command.
:::

# Elaborating Extensions
%%%
tag := "elab-extensions"
%%%

Each kind of extension has a table that maps names to expanders.
An {deftech}_expander_ converts Verso's syntax to Lean terms.
When the elaborator encounters a code block, role, directive, or command invocation, it resolves the name and looks up an expander in the table.
Expanders are attempted until one of them either throws an error or succeeds.
Expanders use the monad {name Verso.Doc.Elab.DocElabM}`DocElabM`, which is an extension of Lean's term elaboration monad {name Lean.Elab.Term.TermElabM}`TermElabM` with document-specific features.
Expanders first {ref "ArgParse"}[parse] their arguments into a suitable configuration type, typically via a {name Verso.ArgParse.FromArgs}`FromArgs` instance, after which they return Lean syntax.

There are two ways to associate an expander with a name: the `@[code_block]`, `@[role]`, `@[directive]`, and `@[block_command]` attributes (preferred) or the `@[code_block_expander]`, `@[role_expander]`, and `@[directive_expander]` attributes.
Using the former attributes results in an expander that invokes the argument parser automatically, and they enable Verso to automatically compute usage information from a {name Verso.ArgParse.FromArgs}`FromArgs` instance.
The latter are lower-level, and require manual parsing of arguments.

## Parsing Arguments
%%%
tag := "ArgParse"
%%%

This grammar is fairly restrictive, so each extension is responsible for parsing their arguments in order to afford sufficient flexibility.
Arguments are parsed via instances of {name Verso.ArgParse.FromArgs}`FromArgs`:

{docstring Verso.ArgParse.FromArgs}

Implementations of {name Verso.ArgParse.FromArgs.fromArgs}`FromArgs.fromArgs` specify parsers written using {name Verso.ArgParse}`ArgParse`:

{docstring Verso.ArgParse}

Individual argument values are matched using {name Verso.ArgParse.ValDesc}`ValDesc`:

{docstring Verso.ArgParse.ValDesc}

A canonical value description for a Lean type can be registered via an instance of {name Verso.ArgParse.FromArgVal}`FromArgVal`:

{docstring Verso.ArgParse.FromArgVal}


In addition to the constructors of {name Verso.ArgParse}`ArgParse`, the {name}`Applicative` and {name}`Functor` instances are important, as well as the following helpers:

{docstring Verso.ArgParse.namedD}

{docstring Verso.ArgParse.positional'}

{docstring Verso.ArgParse.named'}

{docstring Verso.ArgParse.namedD'}

# Incremental Directives
%%%
tag := "incremental-directives"
%%%

{tech}[Directives] may be made incremental, in which case editing child blocks may reuse the elaboration results from prior children of the directive.
Editing any child of a non-incremental directive results in a full re-elaboration of the entire directive.
Any directive that elaborates all of its child blocks and then wraps the result with some expression can be made incremental.
However, elaborating the child blocks in an order other than source order can impede reuse, because source positions are considered when determining whether a block has been modified.

## Writing an Incremental Directive
%%%
tag := "writing-incremental-directives"
%%%

To make a directive incremental, implement its expander with the type {name Verso.Doc.Elab.IncrementalDirectiveExpanderOf}`IncrementalDirectiveExpanderOf`.
The expander may perform any necessary setup actions, after which it should invoke {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen` as its last action.
For example, this directive puts its contents in a block quote:

```lean -keep
open Verso.Doc.Elab in
@[directive]
def quotation : IncrementalDirectiveExpanderOf Unit
  | (), contents =>
    return Incremental.elabChildrenThen contents fun xs =>
      ``(Verso.Doc.Block.blockquote $xs)
```

{docstring Verso.Doc.Elab.Incremental.elabChildrenThen}

{docstring Verso.Doc.Elab.IncrementalDirectiveExpanderOf}

Legacy expanders that use the `directive_expander` attribute have a corresponding incremental expander type {name Verso.Doc.Elab.IncrementalDirectiveExpander}`IncrementalDirectiveExpander`.

{docstring Verso.Doc.Elab.IncrementalDirectiveExpander}

The value of the named parameter `cleanup` is run after the incremental expander, whether it succeeded or failed, as if in a `finally` block.
This can be used to clean up after changes made prior to the call to {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen`. For example, this directive elaborates the Lean code in its contents with the option `pp.all`, and restores the Lean scopes in its cleanup action:

```lean -keep
open Verso.Doc.Elab Verso.Stem.InlineLean.Scopes in
@[directive]
def ppAll : IncrementalDirectiveExpanderOf Unit
  | (), contents => do
    let scopes ← getScopes
    let some scope := scopes.head?
      | throwError "There are no Lean scopes"
    let opts := scope.opts.setBool `pp.all true
    setScopes ({ scope with opts } :: scopes)
    return Incremental.elabChildrenThen contents
      (fun xs => ``(Verso.Doc.Block.concat $xs))
      (cleanup := setScopes scopes)
```

Incremental expanders can't be wrapped in {name Lean.withoutModifyingEnv}`withoutModifyingEnv`.
Instead, pass `withoutModifyingEnv := true`.

Use the `priority` argument to assign an elaboration priority to the child blocks.
Higher-priority blocks are elaborated first.
Verso runs the children's expanders in priority order.
The terms that they return are elaborated afterwards, so an effect that a lower-priority child needs belongs in the expander itself.
By default, all blocks have priority {lean}`0`.

## Extraction
%%%
tag := "incremental-extraction"
%%%

Some directives cannot be expressed using only prioritization.
These directives need to have a greater degree of control over elaboration order (for example, they may need to schedule certain inline elements for early elaboration) and they may have a higher degree of interaction between sub-components.
The most expressive API for custom incremental directives is that based on _extraction_, in which the elaborator first extracts some subcomponents of the original syntax and elaborates them as it pleases, with placeholders left for the extracted syntax.
After that, the rest of the code is elaborated according to source order.

The {name Verso.Stem.InlineLean.ioExample}`ioExample` directive of the manual genre is a directive that requires extraction: its code blocks specify a Lean program, the program's input and its expected output, and the program is built and run once for the whole example.
It is also highlighted for HTML.

A directive expander can use extraction by calling {name Verso.Doc.Elab.Incremental.extractThen}`Incremental.extractThen` as its final step.
Anything prioritized by the `select` parameter will be extracted and elaborated according to the assigned priority.
This elaboration may use additional state of some arbitrary type.
Additionally, the function may receive any number of steps, which also have access to the state.
After a particular priority of elaboration, the steps for that priority are run.

Finally, the `body` parameter receives the accumulated state and the directive's contents, in which each extracted element is replaced by a placeholder.
It must return the result of {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen` for these contents, which elaborates the remaining blocks in source order.
Each placeholder elaborates to the term of the element that it replaces.

{docstring Verso.Doc.Elab.Incremental.extractThen}

{docstring Verso.Doc.Elab.Incremental.Step}

{docstring Verso.Doc.Elab.Incremental.ContentView}

# Lean Code Blocks
%%%
tag := "lean-code-blocks"
%%%

Verso provides low-level support for incremental elaboration of {tech}[code blocks].
This allows Lean code blocks to provide the same affordances as for Lean code that's not in Verso code blocks: proof states and diagnostics appear promptly, as they would in an ordinary Lean file.
However, this incrementality requires careful use of internal Lean elaborator APIs.
The main use case for this feature is incrementally elaborating Lean code in Verso code blocks, so Verso additionally provides a helper ({name Verso.Doc.Elab.elabLeanCode}`elabLeanCode`) that correctly interfaces with the Lean elaborator.


## Writing a Lean Code Block
%%%
tag := "writing-lean-code-blocks"
%%%

The simplest code block expander that supports incremental Lean elaboration is this:

```lean -keep
open Lean Elab Verso.Doc.Elab in
@[incremental, code_block]
def leanCommands : CodeBlockExpanderOf Unit
  | (), str => do
    let cmdState := Command.mkState (← getEnv)
    let result ← elabLeanCode str cmdState
    let highlighted ← IO.wait result.highlighted
    ``(Verso.Doc.Block.code $(quote highlighted.toString))
```

Incremental expanders must have the `incremental` attribute.
The expander establishes an initial Lean parsing and elaboration context with {name}`Lean.Elab.Command.mkState`.
Genres that support multiple code blocks should instead save and restore this state as needed, rather than creating it each time.
This state, along with the code block's contents, should be passed to {name Verso.Doc.Elab.elabLeanCode}`elabLeanCode`, which returns a result object.
The highlighted code for display in HTML is produced in a background task.
Expanders should either await the result or arrange for it to be saved for later.

{docstring Verso.Doc.Elab.elabLeanCode}

{docstring Verso.Doc.Elab.LeanCodeConfig}

{docstring Verso.Doc.Elab.MessageReport}

{docstring Verso.Doc.Elab.LeanCodeResult}

{docstring Verso.Doc.Elab.LeanCodeCommand}

## Asynchronous Code Highlighting
%%%
tag := "lean-code-blocks-async-highlight"
%%%

To avoid waiting for the highlighted code, pass the highlighting task to {name Verso.Doc.Elab.quoteDelayedHighlight}`quoteDelayedHighlight`.
It returns a term that denotes the highlighted code and that can be used immediately.
In documents that support delayed highlights, Verso waits for the task when the document is finished.
In other documents, {name Verso.Doc.Elab.quoteDelayedHighlight}`quoteDelayedHighlight` waits for the task itself.

```lean -keep
open Lean Elab Verso.Doc.Elab in
@[incremental, code_block]
def leanCommandsDelayed : CodeBlockExpanderOf Unit
  | (), str => do
    let cmdState := Command.mkState (← getEnv)
    let result ← elabLeanCode str cmdState
    let hl ← quoteDelayedHighlight result.highlighted
    ``(Verso.Doc.Block.code
        (SubVerso.Highlighting.Highlighted.toString $hl))
```

{docstring Verso.Doc.Elab.quoteDelayedHighlight}

## Code Blocks That Call `elabCommands`
%%%
tag := "lean-code-blocks-elabCommands"
%%%

The manual genre's {name Verso.Stem.InlineLean.elabCommands}`elabCommands` elaborates Lean commands with the manual's handling of scopes, messages and options.
{name Verso.Stem.InlineLean.elabCommands}`elabCommands` uses {name Verso.Doc.Elab.elabLeanCode}`elabLeanCode` behind the scenes.
It passes the task that computes the highlighted code to a function provided by the caller.
This function can wait for the task or pass it to {name Verso.Doc.Elab.quoteDelayedHighlight}`quoteDelayedHighlight`.
Custom Lean code blocks in the {name}`Manual` genre that use this helper and have the `incremental` attribute are elaborated incrementally.

{docstring Verso.Stem.InlineLean.elabCommands}
