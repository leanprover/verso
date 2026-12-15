module

import LibC.Private

/-!
# Core of Library C

Some core definitions for library C.
-/

public section

/-- Doubles a number. -/
def doubleC (n : Nat) : Nat := helperC n

end
