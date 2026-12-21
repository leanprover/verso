/-!
# Guarded Messages

{lit}`#guard_msgs` takes the messages that it expects as a doc comment. That comment is not really
documentation, so the declaration in the guarded command keeps its own docstring, and only that.
-/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- A theorem whose proof is left open. -/
theorem guarded : 1 + 1 = 2 := sorry

/-- warning: declaration uses `sorry` -/
-- A comment can come between the expected messages and the command.
#guard_msgs in
theorem guardedAfterComment : 2 + 2 = 4 := sorry
