/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
import Errata
import VersoStem.Unicode.Accents
import VersoStem.Unicode.Fold

namespace Verso.Tests.VersoStem.UnicodeCompose

open Verso.Stem.Unicode

/-!
Tests for composing letters with combining marks, TeX's accent commands, and folding for sorting.
-/

/-- info: #[some 'á', some 'ǻ', some 'ệ', some '𐗉', none, none] -/
#test_msgs in
#eval #[
  compose? 'a' '\u0301', compose? 'å' '\u0301', compose? 'ẹ' '\u0302', compose? '𐗒' '\u0307',
  -- Q has no precomposed form with an acute accent, and U+0344 is excluded from composition.
  compose? 'q' '\u0301', compose? '\u0308' '\u0301'
]

/-- info: #[some ('a', '́'), some ('å', '́'), some ('ẹ', '̂'), none, none] -/
#test_msgs in
#eval #[decompose? 'á', decompose? 'ǻ', decompose? 'ệ', decompose? 'a', decompose? 'ß']

/-- info: #["é", "q́", "ǐ", "ǰ"] -/
#test_msgs in
#eval #[accented '\u0301' 'e', accented '\u0301' 'q', accented '\u030C' 'ı', accented '\u030C' 'ȷ']

/-- info: #[some ("'", 'e'), some ("^", 'ẹ'), some ("r", 'A'), none, none] -/
#test_msgs in
#eval #[accentOf? 'é', accentOf? 'ệ', accentOf? 'Å', accentOf? 'ả', accentOf? 'x']

/-- info: #[some "ss", some "aa", none] -/
#test_msgs in
#eval #[letterCommand? 'ß', letterCommand? 'å', letterCommand? 'a']

/-- info: #[some '́', some '͡', none] -/
#test_msgs in
#eval #[accentMark? "'", accentMark? "t", accentMark? "q"]

/-- info: "angstrom erdos oeuvre strasse" -/
#test_msgs in
#eval foldForSort "Ǻngström Ệrdős Œuvre Straße"
