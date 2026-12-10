/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import VersoManual.Basic
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab
public meta import Verso.Doc.Elab.Block

public section

open Verso Doc Elab
open Verso.Genre Manual
open Verso.ArgParse
open Lean.Doc (UnorderedListView)

open Lean Elab

set_option pp.rawOnError true

namespace Verso.Genre.Manual

inductive TableConfig.Alignment where
  | left | right | center
deriving ToJson, FromJson, DecidableEq, Repr, Ord

open Syntax in
open TableConfig.Alignment in
meta instance : Quote TableConfig.Alignment where
  quote
    | .left => mkCApp ``left #[]
    | .center => mkCApp ``center #[]
    | .right => mkCApp ``right #[]

namespace TableConfig

/-- HTML class name for alignment -/
def Alignment.htmlClass : Alignment → String
  | .left => "left-align"
  | .right => "right-align"
  | .center => "center-align"

end TableConfig


structure TableConfig where
  /-- Name for refs -/
  name : Option String := none
  header : Bool := false
  /-- Alignment in the text (`none` means defer to stylesheet default) -/
  alignment : Option TableConfig.Alignment := none
  /-- A caption describing the table. -/
  caption : Option String := none

private abbrev TableData :=
  Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment × Option String

/-- Reads table data from current and older traversals. -/
private def decodeTable (data : Json) : Except String TableData :=
  FromJson.fromJson? data <|> do
    let (columns, header, tag, assignedTag, align) ←
      FromJson.fromJson? (α := Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment) data
    return (columns, header, tag, assignedTag, align, none)

block_extension Block.table (columns : Nat) (header : Bool) (tag : Option String)
    (alignment : Option TableConfig.Alignment) (assignedTag : Option Tag := none)
    (caption : Option String := none) where
  data := ToJson.toJson ((columns, header, tag, assignedTag, alignment, caption) : TableData)

  traverse id data contents := do
    match decodeTable data with
    | .error e => reportError s!"Error deserializing table data: {e}"; pure none
    | .ok (c, hdr, some x, none, align, cap) =>
      let path ← (·.path) <$> read
      let tag ← Verso.Genre.Manual.externalTag id path x
      let block := Block.table c hdr (some x) align (assignedTag := some tag) (caption := cap)
      pure (some (.other { block with id := some id } contents))
    | .ok _ => pure none

  toTeX := some <| fun _ goB _ data blocks =>
      open Verso.Output.TeX in do
      match decodeTable data with
      | .error e =>
        IO.println s!"Error deserializing table data: {e}"
        return .empty
      | .ok (columns, header, _, _, _align, cap) =>
      if let #[.ul items] := blocks then
        let mut items := items
        let mut rows := #[]
        while items.size > 0 do
          rows := rows.push (items.take columns |>.map (·.contents))
          items := items.extract columns items.size

        let rowsOut : TeX.TeXT Manual (ReaderT ExtensionImpls (BuildLogT IO)) (Array Output.TeX) := do
          rows.mapIdxM fun i r => do
            let cols ← r.mapM fun c => do
              let cell : Output.TeX ← TeX.withBlocksNotAsParagraphs <| Array.mapM goB c
              if header && i == 0 then
                pure cell -- TODO: bold?
              else
                pure cell
            cols.toList |> List.intersperse (Output.TeX.raw "&") |>.toArray |> Output.TeX.seq |> pure
        let columnSpec : Output.TeX := String.join (List.replicate columns "l") -- TODO: get this from align?
        let tableContent : Output.TeX := (← rowsOut).map (· ++ Output.TeX.raw "\\\\\n")
        let table := \TeX{\begin{tabular}{\Lean{columnSpec}} \Lean{tableContent} \end{tabular} }
        if let some cap := cap then
          pure \TeX{\begin{table} \caption{\Lean{Output.TeX.text cap}} \Lean{table} \end{table}}
        else
          pure table
      else
        IO.println "Malformed table"
        pure .empty
  toHtml :=
    open Verso.Doc.Html in
    open Verso.Output.Html in
    some <| fun _goI goB id data blocks => do
      match decodeTable data with
      | .error e =>
        reportError s!"Error deserializing table data: {e}"
        return .empty
      | .ok (columns, header, _, _, align, cap) =>
      if let #[.ul items] := blocks then
        let xref ← HtmlT.state
        let attrs := xref.htmlId id
        let «class» := "tabular" ++ (align.map (" " ++ ·.htmlClass)).getD ""
        let mut items := items
        let mut rows := #[]
        while items.size > 0 do
          rows := rows.push (items.take columns |>.map (·.contents))
          items := items.extract columns items.size

        return html%{
          <table class={«class»} {...attrs}>
            {cap.map (fun text => html%{<caption>{text}</caption>})}
            {← rows.mapIdxM fun i r => do
              let cols ← Html.seq <$> r.mapM fun c => do
                let cell : Html ← c.mapM goB
                if header && i == 0 then
                  pure html%{<th scope="col">{cell}</th>}
                else
                  pure html%{<td>{cell}</td>}
              if header && i == 0 then
                pure html%{<thead><tr>{cols}</tr></thead>}
              else
                pure html%{<tr>{cols}</tr>}
            }
          </table>
        }

      else
        reportError "Malformed table"
        return .empty

  extraCss := [
r##"
table.tabular {
  margin: auto;
  border-spacing: 1rem;
}
table.tabular.left-align {
  margin-right: auto;
  margin-left: 0;
}
table.tabular.center-align {
  margin: auto;
}
table.tabular.right-align {
  margin-left auto;
  margin-right: 0;
}
table.tabular td, table.tabular th {
  text-align: left;
  vertical-align: top;
}
table.tabular td > p:first-child, table.tabular th > p:first-child {
  margin-top: 0;
}
table.tabular td > p:last-child, table.tabular th > p:first-child {
  margin-bottom: 0;
}
"##
  ]

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] [MonadFileMap m]

meta def TableConfig.parse : ArgParse m TableConfig :=
  TableConfig.mk <$> .named `tag .string true <*> .flag `header true <*> .named `align alignment true
    <*> .named `caption .string true
where
  alignment := {
    description := "Alignment of the table ('left', 'right', or 'center')"
    signature := .Ident
    get
      | .name x =>
        match x.getId with
        | `left => pure .left
        | `right => pure .right
        | `center => pure .center
        | _ => throwErrorAt x "Expected 'left', 'right', or 'center'"
      | .num x | .str x => throwErrorAt x "Expected 'left', 'right', or 'center'"
  }

meta instance : FromArgs TableConfig m := ⟨TableConfig.parse⟩

end

@[directive]
meta def table : DirectiveExpanderOf TableConfig
  | cfg, contents => do
    -- The table should be a list of lists. Extract them!
    let #[oneBlock] := contents
      | throwError "Expected a single unordered list"
    let some outer := UnorderedListView.of oneBlock
      | throwErrorAt oneBlock "Expected a single unordered list"
    let preRows := outer.items.map (·.contents)
    let rows ← preRows.mapM fun blks => do
      let #[inner] := blks.filterMap UnorderedListView.of
        | throwError "Each row should have exactly one list in it"
      pure (inner.items.map (·.contents))
    if h : rows.size = 0 then
      throwErrorAt oneBlock "Expected at least one row"
    else
      let columns := rows[0].size
      if columns = 0 then
        throwErrorAt oneBlock "Expected at least one column"
      if rows.any (·.size != columns) then

        throwErrorAt oneBlock s!"Expected all rows to have same number of columns, but got {rows.map (·.size)}"

      let flattened := rows.flatten
      let blocks : Array (Syntax.TSepArray `term ",") ← flattened.mapM (·.mapM elabBlock)
      ``(Block.other
        (Block.table $(quote columns) $(quote cfg.header) $(quote cfg.name) $(quote cfg.alignment)
          (caption := $(quote cfg.caption)))
        #[Block.ul #[$[Verso.Doc.ListItem.mk #[$blocks,*]],*]])
