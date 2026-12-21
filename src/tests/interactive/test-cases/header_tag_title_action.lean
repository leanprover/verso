import VersoManual
--^ sync

/-!
Tests that `headerTagActions` offers the header tag linter's quick fixes for the document's title on
the title's line. The request is at the end of the document's first block and targets the title's
line, so the fixes insert a metadata block before that block.
-/

set_option linter.verso.manual.headerTags true

#doc (Verso.Genre.Manual) "Fallen Leaves" =>
Leaves fall from the trees --^ codeAction
