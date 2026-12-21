import Verso

/-!
This test checks, through the language server, that an edit inside a list, a description list, a
block quote or a list inside a list item reuses the container's children before the edited child.

Each child has the role `{mark}[]`, whose message lists the days that follow the words "met on" in
the file when the role is elaborated. The edits change the day in each container's third child, one
container at a time, from "Tuesday" to "Fridays". A message that lists the day from before the edit
in its container shows that its child was reused. A message that lists the new day shows that its
child was elaborated after the edit.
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

#doc (.none) "Meetings" =>

* The first meeting {mark}[] was short.

* The second meeting {mark}[] was long.

* We met on Tuesday {mark}[] for the third meeting.
          --^ sync
          --^ change: "Tuesday" "Fridays"
          --^ sync

* The last meeting {mark}[] was in the evening.

: The first speaker

  She spoke {mark}[] briefly.

: The second speaker

  He spoke {mark}[] at length.

: The third speaker

  We met on Tuesday {mark}[] to hear her.
          --^ change: "Tuesday" "Fridays"
          --^ sync

> The first letter {mark}[] was about the garden.

  The second letter {mark}[] was about the orchard.

  We met on Tuesday {mark}[] to read the third.
          --^ change: "Tuesday" "Fridays"
          --^ sync

* The first walk {mark}[] was in the morning.

* The other walks {mark}[] were in the afternoon:

  * The second walk {mark}[] was short.

  * The third walk {mark}[] was long.

  * We met on Tuesday {mark}[] for the fourth walk.
            --^ change: "Tuesday" "Fridays"

--^ collectDiagnostics
