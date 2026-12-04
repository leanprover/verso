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

In the language server, an edit inside an incremental {tech}[directive] reuses the child blocks before the edit, with their messages and hovers.
An edit inside a directive that isn't incremental elaborates the whole directive again.
A directive whose expander elaborates its contents with {name Verso.Doc.Elab.elabBlock}`elabBlock` can be made incremental.

## Writing an Incremental Directive
%%%
tag := "writing-incremental-directives"
%%%

An incremental directive's expander has the type {name Verso.Doc.Elab.IncrementalDirectiveExpanderOf}`IncrementalDirectiveExpanderOf` and returns the result of {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen`.
This directive puts its contents in a block quote:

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

The expander doesn't elaborate the blocks that it passes to {name Verso.Doc.Elab.Incremental.elabChildrenThen}`Incremental.elabChildrenThen`.
The attribute `@[directive_expander]` accepts an {name Verso.Doc.Elab.IncrementalDirectiveExpander}`IncrementalDirectiveExpander`, which receives its arguments unparsed.

## Undoing Changes After the Children
%%%
tag := "incremental-directives-after"
%%%

This directive elaborates the Lean code in its contents with the option `pp.all`, and restores the Lean scopes in its cleanup action:

```lean -keep
open Verso.Doc.Elab Verso.Genre.Manual.InlineLean.Scopes in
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

A directive whose children's definitions are only for its own contents, such as an example, passes `withoutModifyingEnv := true`.

## Part Commands
%%%
tag := "incremental-part-commands"
%%%

A part command with the attribute `incremental` elaborates a directive's children incrementally with {name Verso.Doc.Elab.Incremental.ChildrenThen.elab}`Incremental.ChildrenThen.elab`.
It follows three rules:
 * It decides whether it accepts the block before it calls {name Verso.Doc.Elab.Incremental.ChildrenThen.elab}`Incremental.ChildrenThen.elab`.
 * It doesn't change link definitions, footnote definitions or the part's state before the children are elaborated, because a reused child keeps what it read of them.
 * It adds its block with {name Verso.Doc.Elab.PartElabM.elabAndAddBlock}`elabAndAddBlock`.

This part command adds the directive `fold` to the current part:

```lean -keep
open Lean Elab Verso.Doc.Elab PartElabM in
@[part_command Lean.Doc.Parser.Block.directive, incremental]
def fold : PartCommand
  | .directive v => do
    unless v.name.getId == `fold do throwUnsupportedSyntax
    let children :=
      Incremental.elabChildrenThen v.content fun xs =>
        ``(Verso.Doc.Block.concat $xs)
    elabAndAddBlock (liftDocElabM (children.elab v.stx))
  | _ => throwUnsupportedSyntax
```

## While a Directive Is Being Typed
%%%
tag := "incremental-directives-partial"
%%%

While a directive's syntax is incomplete, Verso elaborates as much of it as the parser recovered:
 * When the closing `:::` is missing, the expander runs on the blocks that were parsed.
 * When the opening line has a parse error, the parser often discards the directive's name, for instance while a string argument lacks its closing quotation mark.
   The contents are then elaborated as blocks in order, as if there were no directive around them.
 * When the name is kept and an argument is incomplete, the expander runs if its argument parser accepts the complete arguments.
   Otherwise, the contents aren't elaborated until the opening line is complete.

In each case, errors from the directive's own code aren't reported, and its children report their messages.
A directive that isn't incremental is elaborated in the same way.
