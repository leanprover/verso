import Verso

/-!
Checks that formatting a `#doc` document doesn't panic, before and after edits. The test runner
records the language server's stderr, so any panic shows up in the produced output and the test
fails.

This test incidentally pins the specific formatting rules applied to Verso content. This is merely
incidental and doesn't express correctness per se.
-/

#doc (.none) "Formatting" =>

First paragraph.

-- A line that looks like a comment.
   --^ change: "line" "row"
--^ textDocument/formatting

/- A block that looks like a comment. -/

# Section

More text.
--^ sync
--^ textDocument/formatting
   --^ change: "text" "words"
--^ textDocument/formatting
