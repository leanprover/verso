/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

set_option doc.verso true

/-!
The accents and letters that TeX writes with commands, and their Unicode characters.
-/

namespace Verso.Stem.Unicode

public section

/--
The accent commands of TeX.

Each one has its name, its combining character, the letters that have a composed form with it, and
those composed forms in the same order.
-/
def accents : List (String × Char × String × String) := [
  ("'", '́', "ACEGIKLMNOPRSUWYZacegiklmnoprsuwyzÆØÅæøå",
    "ÁĆÉǴÍḰĹḾŃÓṔŔŚÚẂÝŹáćéǵíḱĺḿńóṕŕśúẃýźǼǾǺǽǿǻ"),
  ("`", '̀', "AEINOUWYaeinouwy", "ÀÈÌǸÒÙẀỲàèìǹòùẁỳ"),
  ("^", '̂', "ACEGHIJOSUWYZaceghijosuwyz", "ÂĈÊĜĤÎĴÔŜÛŴŶẐâĉêĝĥîĵôŝûŵŷẑ"),
  ("\"", '̈', "AEHIOUWXYaehiotuwxy", "ÄËḦÏÖÜẄẌŸäëḧïöẗüẅẍÿ"),
  ("~", '̃', "AEINOUVYaeinouvy", "ÃẼĨÑÕŨṼỸãẽĩñõũṽỹ"),
  ("=", '̄', "AEGIOUYaegiouyÆæ", "ĀĒḠĪŌŪȲāēḡīōūȳǢǣ"),
  (".", '̇', "ABCDEFGHIMNOPRSTWXYZabcdefghmnoprstwxyz",
    "ȦḂĊḊĖḞĠḢİṀṄȮṖṘṠṪẆẊẎŻȧḃċḋėḟġḣṁṅȯṗṙṡṫẇẋẏż"),
  ("u", '̆', "AEGIOUaegiou", "ĂĔĞĬŎŬăĕğĭŏŭ"),
  ("v", '̌', "ACDEGHIKLNORSTUZacdeghijklnorstuz", "ǍČĎĚǦȞǏǨĽŇǑŘŠŤǓŽǎčďěǧȟǐǰǩľňǒřšťǔž"),
  ("H", '̋', "OUou", "ŐŰőű"),
  ("c", '̧', "CDEGHKLNRSTcdeghklnrst", "ÇḐȨĢḨĶĻŅŖŞŢçḑȩģḩķļņŗşţ"),
  ("d", '̣', "ABDEHIKLMNORSTUVWYZabdehiklmnorstuvwyz",
    "ẠḄḌẸḤỊḲḶṂṆỌṚṢṬỤṾẈỴẒạḅḍẹḥịḳḷṃṇọṛṣṭụṿẉỵẓ"),
  ("b", '̱', "BDKLNRTZbdhklnrtz", "ḆḎḴḺṈṞṮẔḇḏẖḵḻṉṟṯẕ"),
  ("r", '̊', "AUauwy", "ÅŮåůẘẙ"),
  ("k", '̨', "AEIOUaeiou", "ĄĘĮǪŲąęįǫų"),
  ("t", '͡', "", "")
]

/-- The letter commands of TeX that stand for one character, with that character. -/
def letterCommands : List (String × Char) := [
  ("ss", 'ß'), ("o", 'ø'), ("O", 'Ø'), ("l", 'ł'), ("L", 'Ł'), ("ae", 'æ'), ("AE", 'Æ'),
  ("oe", 'œ'), ("OE", 'Œ'), ("aa", 'å'), ("AA", 'Å'), ("i", 'ı'), ("j", 'ȷ'), ("dh", 'ð'),
  ("DH", 'Ð'), ("th", 'þ'), ("TH", 'Þ'), ("dj", 'đ'), ("DJ", 'Đ'), ("ng", 'ŋ'), ("NG", 'Ŋ')
]

/-- Puts an accent command's accent on a letter, as one composed character when one exists. -/
def accented (accent : String) (base : Char) : Option String := do
  let (_, combining, bases, composed) ← accents.find? (·.1 == accent)
  -- An accent replaces the dot of a dotless letter.
  let base := if base == 'ı' then 'i' else if base == 'ȷ' then 'j' else base
  match bases.toList.idxOf? base with
  | some i => composed.toList[i]?.map String.singleton
  | none => some (String.singleton base |>.push combining)

/--
Splits a composed character into the accent command and the letter that write it in TeX.

Characters that aren't composed with one of TeX's accents have no result.
-/
def decompose? (c : Char) : Option (String × Char) :=
  accents.findSome? fun (accent, _, bases, composed) =>
    (composed.toList.idxOf? c).bind fun i => (bases.toList[i]?).map (accent, ·)

/-- The TeX letter command for a character, such as {lit}`ss` for {lit}`ß`. -/
def letterCommand? (c : Char) : Option String :=
  letterCommands.findSome? fun (cmd, ch) => if ch == c then some cmd else none

end

end Verso.Stem.Unicode
