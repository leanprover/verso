import Verso

/-!
This test checks, through the language server, the diagnostics after a parse error is typed into a
list item and deleted again. One edit types an asterisk, which opens bold text that isn't closed.
The other types a role without contents at the end of a line, after which error recovery gives the
list as a null node. A failure means that another item's elaboration error is missing in some
state, or that the diagnostics after a deletion differ from those before the insertion. The edits'
strings are escaped, since the lines of the test runner's commands are part of the document's text.
-/

#doc (.none) "Meetings" =>

* The first meeting {nosuchrole}[x] was short.

* The second meeting was long.

* The third meeting was on Tuesday.
                   --^ collectDiagnostics
                   --^ insert: "\x2a"
                   --^ collectDiagnostics
                   --^ delete: "\x2a"
                   --^ collectDiagnostics

* A meeting about roles {nosuchrole}[y] took place.

* The roles were discussed on Friday.
                                   --^ insert: " \x7bnote\x7d"
                                   --^ collectDiagnostics
                                   --^ delete: " \x7bnote\x7d"
                                   --^ collectDiagnostics

* The meeting ended.
