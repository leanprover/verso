import Verso

/-!
This test checks, through the language server, that an edit in a list of a top-level block with a
parse error reuses the list items before the edited item.

The last item ends with the role `{mark}` without contents, which is a parse error, and the option
`showPartialSyntaxErrors` makes the language server report the block's messages. Each item has the
role `{mark}[]`, whose message lists the days that follow the words "met on" in the file when the
role is elaborated. The edit changes the third item's day from "Tuesday" to "Fridays". A message
that lists the old day after the edit shows that its item was reused. In prior versions of Verso,
every message listed the new day.
-/

open Lean Elab Verso Doc Elab

/--
Logs the days that follow the words "met on" in the file, and elaborates to an empty inline.
-/
@[role]
def mark : RoleExpanderOf Unit
  | (), _ => do
    let days := (← getFileMap).source.splitOn "met on " |>.drop 1 |>.filterMap fun s =>
      let day := s.takeWhile Char.isAlpha |>.toString
      if day.isEmpty then none else some day
    logInfo m!"Elaborated while the meetings were on: {", ".intercalate days}"
    ``(Verso.Doc.Inline.concat #[])

set_option showPartialSyntaxErrors true

#doc (.none) "Meetings" =>

--^ collectDiagnostics

* The first meeting {mark}[] was short.

* The second meeting {mark}[] was long.

* We met on Tuesday {mark}[] for the third meeting.
          --^ change: "Tuesday" "Fridays"

* The last meeting {mark}[] was in the {mark}

--^ collectDiagnostics
