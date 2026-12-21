import VersoManual
--^ collectDiagnostics

/-!
Tests that the correct quick fix warnings are added for the missing tags linter. The request is at
the end of the paragraph after the header and targets the header's line, so the header and the
paragraph are separate commands.
-/

set_option linter.verso.manual.headerTags true

#doc (Verso.Genre.Manual) "Trees" =>

%%%
tag := "trees"
%%%

# Leaves
Oaks --^ codeAction
