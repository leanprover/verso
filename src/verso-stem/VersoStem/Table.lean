/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import VersoStem.Extension
public import Verso.Doc.ArgParse
public import Verso.Doc.Elab
public meta import Verso.Doc.Elab.Block

public section

open Verso Doc Elab
open Verso.ArgParse
open Lean.Doc (UnorderedListView)
open Verso.Stem
open Verso.Genre (AnyStem)

open Lean Elab

set_option pp.rawOnError true

namespace Verso.Stem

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

block_extension Block.table (columns : Nat) (header : Bool) (tag : Option String) (alignment : Option TableConfig.Alignment) (assignedTag : Option Tag := none) where
  data := ToJson.toJson (columns, header, tag, assignedTag, alignment)

  traverse id data contents := do
    match FromJson.fromJson? data (α := Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment) with
    | .error e => reportError s!"Error deserializing table data: {e}"; pure none
    | .ok (_, _, none, _) => pure none
    | .ok (c, hdr, some x, none, align) =>
      let path ← (·.path) <$> read
      let tag ← externalTag id path x
      pure <| some <| Block.other {Block.table c hdr (some x) (assignedTag := some tag) align with id := some id} contents
    | .ok (_, _, some _, some _, _) => pure none

  toTeX := some <| fun _ goB _ data blocks =>
      open Verso.Output.TeX in do
      match FromJson.fromJson? data (α := Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment) with
      | .error e =>
        IO.println s!"Error deserializing table data: {e}"
        return .empty
      | .ok (columns, header, _, _, _align) =>
      if let #[.ul items] := blocks then
        let mut items := items
        let mut rows := #[]
        while items.size > 0 do
          rows := rows.push (items.take columns |>.map (·.contents))
          items := items.extract columns items.size

        let rowsOut : TeX.TeXT AnyStem (BuildLogT IO) (Array Output.TeX) := do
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
        pure \TeX{\begin{tabular}{\Lean{columnSpec}} \Lean{tableContent} \end{tabular} }
      else
        IO.println "Malformed table"
        pure .empty
  toHtml :=
    open Verso.Doc.Html in
    open Verso.Output.Html in
    some <| fun _goI goB id data blocks => do
      match FromJson.fromJson? data (α := Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment) with
      | .error e =>
        reportError s!"Error deserializing table data: {e}"
        return .empty
      | .ok (columns, header, _, _, align) =>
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
            {← rows.mapIdxM fun i r => do
              let cols ← Html.seq <$> r.mapM fun c => do
                let cell : Html ← c.mapM goB
                if header && i == 0 then
                  pure html%{<th>{cell}</th>}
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

/--
Builds a table from an array of constituent blocks.

`blocks` contains the blocks that are one level below the cells of the table. Their division into
cells is given by `cellSizes`, which tracks the number of blocks in each cell; this can be used to
slice the blocks into single cells, which can then be turned into rows based on the column count in
`columns`.
-/
def tableOfCells {g : Doc.Genre} [StemGenre g] (columns : Nat) (header : Bool) (tag : Option String)
    (alignment : Option TableConfig.Alignment) (cellSizes : Array Nat)
    (blocks : Array (Doc.Block g)) : Doc.Block g :=
  let cells := cellSizes.foldl (init := (#[], 0)) fun (cells, start) size =>
    (cells.push (Doc.ListItem.mk (blocks.extract start (start + size))), start + size)
  .other (StemGenre.ofBlock (Block.table columns header tag alignment)) #[.ul cells.1]

@[directive]
meta def table : IncrementalDirectiveExpanderOf TableConfig
  | cfg, contents => do
    -- The table should be a list of lists. Extract them!
    let #[oneBlock] := contents
      | throwError "Expected a single unordered list"
    let some outer := UnorderedListView.of oneBlock
      | throwErrorAt oneBlock "Expected a single unordered list"
    let rows ← outer.items.mapM fun row => do
      let #[inner] := row.contents.filterMap UnorderedListView.of
        | throwErrorAt row.stx "Each row should have exactly one list in it"
      if let some stray := row.contents.find? (UnorderedListView.of · |>.isNone) then
        throwErrorAt stray "Each row should contain only its list of cells"
      pure (inner.items.map (·.contents))
    if h : rows.size = 0 then
      throwErrorAt oneBlock "Expected at least one row"
    else
      let columns := rows[0].size
      if columns = 0 then
        throwErrorAt oneBlock "Expected at least one column"
      if rows.any (·.size != columns) then

        throwErrorAt oneBlock s!"Expected all rows to have same number of columns, but got {rows.map (·.size)}"

      let cells := rows.flatten
      return Incremental.elabChildrenThen cells.flatten fun xs =>
        ``(tableOfCells $(quote columns) $(quote cfg.header) $(quote cfg.name)
          $(quote cfg.alignment) $(quote (cells.map (·.size))) $xs)
