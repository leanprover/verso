/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import VersoGen.Fuzz.Execute
import all VersoGen.Fuzz.Execute
import VersoGen.Edit.Script.Lemmas

set_option doc.verso true

namespace VersoGen.Fuzz

open VersoGen.Edit VersoGen.Genre

/--
{name}`prepare` succeeds for a fuzz run whose genre profile is known and whose edit script replays.
It gives that genre profile, the replay's base text, and each LSP edit sequence of the replay paired
with the surface document after it and the edit's splitting strategy.
-/
theorem prepare_eq_ok {run : Run} {p : GenreProfile} {r : Replayed}
    (hp : profile? run.script.profile = some p) (hr : run.script.replay = .ok r) :
    ∃ docs, run.script.editedDocs = .ok docs ∧ docs.size = r.sequences.size ∧
      prepare run =
        .ok (p, r.base, r.sequences.zip (docs.zip (run.script.edits.map (·.split)))) := by
  let ⟨docs, hdocs, hsize⟩ := EditScript.editedDocs_of_replay_eq_ok hr
  exact ⟨docs, hdocs, hsize, by simp only [prepare, hp, hr, hdocs]; rfl⟩

end VersoGen.Fuzz
