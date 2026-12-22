/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoStem.Unicode.Case

namespace Verso.Tests.VersoStem.UnicodeCase

open Verso.Stem.Unicode

/-!
Tests for Unicode letter case. The sample has letters from many of the generated functions, from
Latin-1 to Adlam, as well as a titlecase letter, digits and an ideograph, which have neither case.
-/

/-- Characters with both cases and with neither. -/
def sample : String := "aéßªāıǆαжḁⓐ𝐚𞤢AÉĀΩЖⒶ𝐀𞤀Აǅ1٣中"

/-- info: "aéßªāıǆαжḁⓐ𝐚𞤢" -/
#test_msgs in
#eval (sample.chars.filter isUnicodeLower).fold (init := "") String.push

/-- info: "AÉĀΩЖⒶ𝐀𞤀Ა" -/
#test_msgs in
#eval (sample.chars.filter isUnicodeUpper).fold (init := "") String.push
