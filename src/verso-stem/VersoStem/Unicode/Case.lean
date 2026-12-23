/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
Unicode letter case.

`scripts/unicode-case.lean` generates this file from `DerivedCoreProperties-18.0.0.txt`.
-/

namespace Verso.Stem.Unicode

-- The functions below form a binary search tree over the 695 ranges of characters above U+007F
-- that have the Unicode `Lowercase` property, in increasing order.

def lowercase_00AA_0109 (v : UInt32) : Bool :=
  v == 0x00AA ||
  v == 0x00B5 ||
  v == 0x00BA ||
  (0x00DF ≤ v && v ≤ 0x00F6) ||
  (0x00F8 ≤ v && v ≤ 0x00FF) ||
  v == 0x0101 ||
  v == 0x0103 ||
  v == 0x0105 ||
  v == 0x0107 ||
  v == 0x0109

def lowercase_010B_011F (v : UInt32) : Bool :=
  v == 0x010B ||
  v == 0x010D ||
  v == 0x010F ||
  v == 0x0111 ||
  v == 0x0113 ||
  v == 0x0115 ||
  v == 0x0117 ||
  v == 0x0119 ||
  v == 0x011B ||
  v == 0x011D ||
  v == 0x011F

def lowercase_00AA_011F (v : UInt32) : Bool :=
  if v < 0x010B then lowercase_00AA_0109 v else lowercase_010B_011F v

def lowercase_0121_0135 (v : UInt32) : Bool :=
  v == 0x0121 ||
  v == 0x0123 ||
  v == 0x0125 ||
  v == 0x0127 ||
  v == 0x0129 ||
  v == 0x012B ||
  v == 0x012D ||
  v == 0x012F ||
  v == 0x0131 ||
  v == 0x0133 ||
  v == 0x0135

def lowercase_0137_014D (v : UInt32) : Bool :=
  (0x0137 ≤ v && v ≤ 0x0138) ||
  v == 0x013A ||
  v == 0x013C ||
  v == 0x013E ||
  v == 0x0140 ||
  v == 0x0142 ||
  v == 0x0144 ||
  v == 0x0146 ||
  (0x0148 ≤ v && v ≤ 0x0149) ||
  v == 0x014B ||
  v == 0x014D

def lowercase_0121_014D (v : UInt32) : Bool :=
  if v < 0x0137 then lowercase_0121_0135 v else lowercase_0137_014D v

def lowercase_00AA_014D (v : UInt32) : Bool :=
  if v < 0x0121 then lowercase_00AA_011F v else lowercase_0121_014D v

def lowercase_014F_0161 (v : UInt32) : Bool :=
  v == 0x014F ||
  v == 0x0151 ||
  v == 0x0153 ||
  v == 0x0155 ||
  v == 0x0157 ||
  v == 0x0159 ||
  v == 0x015B ||
  v == 0x015D ||
  v == 0x015F ||
  v == 0x0161

def lowercase_0163_0177 (v : UInt32) : Bool :=
  v == 0x0163 ||
  v == 0x0165 ||
  v == 0x0167 ||
  v == 0x0169 ||
  v == 0x016B ||
  v == 0x016D ||
  v == 0x016F ||
  v == 0x0171 ||
  v == 0x0173 ||
  v == 0x0175 ||
  v == 0x0177

def lowercase_014F_0177 (v : UInt32) : Bool :=
  if v < 0x0163 then lowercase_014F_0161 v else lowercase_0163_0177 v

def lowercase_017A_019E (v : UInt32) : Bool :=
  v == 0x017A ||
  v == 0x017C ||
  (0x017E ≤ v && v ≤ 0x0180) ||
  v == 0x0183 ||
  v == 0x0185 ||
  v == 0x0188 ||
  (0x018C ≤ v && v ≤ 0x018D) ||
  v == 0x0192 ||
  v == 0x0195 ||
  (0x0199 ≤ v && v ≤ 0x019B) ||
  v == 0x019E

def lowercase_01A1_01BF (v : UInt32) : Bool :=
  v == 0x01A1 ||
  v == 0x01A3 ||
  v == 0x01A5 ||
  v == 0x01A8 ||
  (0x01AA ≤ v && v ≤ 0x01AB) ||
  v == 0x01AD ||
  v == 0x01B0 ||
  v == 0x01B4 ||
  v == 0x01B6 ||
  (0x01B9 ≤ v && v ≤ 0x01BA) ||
  (0x01BD ≤ v && v ≤ 0x01BF)

def lowercase_017A_01BF (v : UInt32) : Bool :=
  if v < 0x01A1 then lowercase_017A_019E v else lowercase_01A1_01BF v

def lowercase_014F_01BF (v : UInt32) : Bool :=
  if v < 0x017A then lowercase_014F_0177 v else lowercase_017A_01BF v

def lowercase_00AA_01BF (v : UInt32) : Bool :=
  if v < 0x014F then lowercase_00AA_014D v else lowercase_014F_01BF v

def lowercase_01C6_01DA (v : UInt32) : Bool :=
  v == 0x01C6 ||
  v == 0x01C9 ||
  v == 0x01CC ||
  v == 0x01CE ||
  v == 0x01D0 ||
  v == 0x01D2 ||
  v == 0x01D4 ||
  v == 0x01D6 ||
  v == 0x01D8 ||
  v == 0x01DA

def lowercase_01DC_01F3 (v : UInt32) : Bool :=
  (0x01DC ≤ v && v ≤ 0x01DD) ||
  v == 0x01DF ||
  v == 0x01E1 ||
  v == 0x01E3 ||
  v == 0x01E5 ||
  v == 0x01E7 ||
  v == 0x01E9 ||
  v == 0x01EB ||
  v == 0x01ED ||
  (0x01EF ≤ v && v ≤ 0x01F0) ||
  v == 0x01F3

def lowercase_01C6_01F3 (v : UInt32) : Bool :=
  if v < 0x01DC then lowercase_01C6_01DA v else lowercase_01DC_01F3 v

def lowercase_01F5_020B (v : UInt32) : Bool :=
  v == 0x01F5 ||
  v == 0x01F9 ||
  v == 0x01FB ||
  v == 0x01FD ||
  v == 0x01FF ||
  v == 0x0201 ||
  v == 0x0203 ||
  v == 0x0205 ||
  v == 0x0207 ||
  v == 0x0209 ||
  v == 0x020B

def lowercase_020D_0221 (v : UInt32) : Bool :=
  v == 0x020D ||
  v == 0x020F ||
  v == 0x0211 ||
  v == 0x0213 ||
  v == 0x0215 ||
  v == 0x0217 ||
  v == 0x0219 ||
  v == 0x021B ||
  v == 0x021D ||
  v == 0x021F ||
  v == 0x0221

def lowercase_01F5_0221 (v : UInt32) : Bool :=
  if v < 0x020D then lowercase_01F5_020B v else lowercase_020D_0221 v

def lowercase_01C6_0221 (v : UInt32) : Bool :=
  if v < 0x01F5 then lowercase_01C6_01F3 v else lowercase_01F5_0221 v

def lowercase_0223_0240 (v : UInt32) : Bool :=
  v == 0x0223 ||
  v == 0x0225 ||
  v == 0x0227 ||
  v == 0x0229 ||
  v == 0x022B ||
  v == 0x022D ||
  v == 0x022F ||
  v == 0x0231 ||
  (0x0233 ≤ v && v ≤ 0x0239) ||
  v == 0x023C ||
  (0x023F ≤ v && v ≤ 0x0240)

def lowercase_0242_0371 (v : UInt32) : Bool :=
  v == 0x0242 ||
  v == 0x0247 ||
  v == 0x0249 ||
  v == 0x024B ||
  v == 0x024D ||
  (0x024F ≤ v && v ≤ 0x0293) ||
  (0x0296 ≤ v && v ≤ 0x02B8) ||
  (0x02C0 ≤ v && v ≤ 0x02C1) ||
  (0x02E0 ≤ v && v ≤ 0x02E4) ||
  v == 0x0345 ||
  v == 0x0371

def lowercase_0223_0371 (v : UInt32) : Bool :=
  if v < 0x0242 then lowercase_0223_0240 v else lowercase_0242_0371 v

def lowercase_0373_03DF (v : UInt32) : Bool :=
  v == 0x0373 ||
  v == 0x0377 ||
  (0x037A ≤ v && v ≤ 0x037D) ||
  v == 0x0390 ||
  (0x03AC ≤ v && v ≤ 0x03CE) ||
  (0x03D0 ≤ v && v ≤ 0x03D1) ||
  (0x03D5 ≤ v && v ≤ 0x03D7) ||
  v == 0x03D9 ||
  v == 0x03DB ||
  v == 0x03DD ||
  v == 0x03DF

def lowercase_03E1_03FC (v : UInt32) : Bool :=
  v == 0x03E1 ||
  v == 0x03E3 ||
  v == 0x03E5 ||
  v == 0x03E7 ||
  v == 0x03E9 ||
  v == 0x03EB ||
  v == 0x03ED ||
  (0x03EF ≤ v && v ≤ 0x03F3) ||
  v == 0x03F5 ||
  v == 0x03F8 ||
  (0x03FB ≤ v && v ≤ 0x03FC)

def lowercase_0373_03FC (v : UInt32) : Bool :=
  if v < 0x03E1 then lowercase_0373_03DF v else lowercase_03E1_03FC v

def lowercase_0223_03FC (v : UInt32) : Bool :=
  if v < 0x0373 then lowercase_0223_0371 v else lowercase_0373_03FC v

def lowercase_01C6_03FC (v : UInt32) : Bool :=
  if v < 0x0223 then lowercase_01C6_0221 v else lowercase_0223_03FC v

def lowercase_00AA_03FC (v : UInt32) : Bool :=
  if v < 0x01C6 then lowercase_00AA_01BF v else lowercase_01C6_03FC v

def lowercase_0430_0471 (v : UInt32) : Bool :=
  (0x0430 ≤ v && v ≤ 0x045F) ||
  v == 0x0461 ||
  v == 0x0463 ||
  v == 0x0465 ||
  v == 0x0467 ||
  v == 0x0469 ||
  v == 0x046B ||
  v == 0x046D ||
  v == 0x046F ||
  v == 0x0471

def lowercase_0473_048F (v : UInt32) : Bool :=
  v == 0x0473 ||
  v == 0x0475 ||
  v == 0x0477 ||
  v == 0x0479 ||
  v == 0x047B ||
  v == 0x047D ||
  v == 0x047F ||
  v == 0x0481 ||
  v == 0x048B ||
  v == 0x048D ||
  v == 0x048F

def lowercase_0430_048F (v : UInt32) : Bool :=
  if v < 0x0473 then lowercase_0430_0471 v else lowercase_0473_048F v

def lowercase_0491_04A5 (v : UInt32) : Bool :=
  v == 0x0491 ||
  v == 0x0493 ||
  v == 0x0495 ||
  v == 0x0497 ||
  v == 0x0499 ||
  v == 0x049B ||
  v == 0x049D ||
  v == 0x049F ||
  v == 0x04A1 ||
  v == 0x04A3 ||
  v == 0x04A5

def lowercase_04A7_04BB (v : UInt32) : Bool :=
  v == 0x04A7 ||
  v == 0x04A9 ||
  v == 0x04AB ||
  v == 0x04AD ||
  v == 0x04AF ||
  v == 0x04B1 ||
  v == 0x04B3 ||
  v == 0x04B5 ||
  v == 0x04B7 ||
  v == 0x04B9 ||
  v == 0x04BB

def lowercase_0491_04BB (v : UInt32) : Bool :=
  if v < 0x04A7 then lowercase_0491_04A5 v else lowercase_04A7_04BB v

def lowercase_0430_04BB (v : UInt32) : Bool :=
  if v < 0x0491 then lowercase_0430_048F v else lowercase_0491_04BB v

def lowercase_04BD_04D3 (v : UInt32) : Bool :=
  v == 0x04BD ||
  v == 0x04BF ||
  v == 0x04C2 ||
  v == 0x04C4 ||
  v == 0x04C6 ||
  v == 0x04C8 ||
  v == 0x04CA ||
  v == 0x04CC ||
  (0x04CE ≤ v && v ≤ 0x04CF) ||
  v == 0x04D1 ||
  v == 0x04D3

def lowercase_04D5_04E9 (v : UInt32) : Bool :=
  v == 0x04D5 ||
  v == 0x04D7 ||
  v == 0x04D9 ||
  v == 0x04DB ||
  v == 0x04DD ||
  v == 0x04DF ||
  v == 0x04E1 ||
  v == 0x04E3 ||
  v == 0x04E5 ||
  v == 0x04E7 ||
  v == 0x04E9

def lowercase_04BD_04E9 (v : UInt32) : Bool :=
  if v < 0x04D5 then lowercase_04BD_04D3 v else lowercase_04D5_04E9 v

def lowercase_04EB_04FF (v : UInt32) : Bool :=
  v == 0x04EB ||
  v == 0x04ED ||
  v == 0x04EF ||
  v == 0x04F1 ||
  v == 0x04F3 ||
  v == 0x04F5 ||
  v == 0x04F7 ||
  v == 0x04F9 ||
  v == 0x04FB ||
  v == 0x04FD ||
  v == 0x04FF

def lowercase_0501_0515 (v : UInt32) : Bool :=
  v == 0x0501 ||
  v == 0x0503 ||
  v == 0x0505 ||
  v == 0x0507 ||
  v == 0x0509 ||
  v == 0x050B ||
  v == 0x050D ||
  v == 0x050F ||
  v == 0x0511 ||
  v == 0x0513 ||
  v == 0x0515

def lowercase_04EB_0515 (v : UInt32) : Bool :=
  if v < 0x0501 then lowercase_04EB_04FF v else lowercase_0501_0515 v

def lowercase_04BD_0515 (v : UInt32) : Bool :=
  if v < 0x04EB then lowercase_04BD_04E9 v else lowercase_04EB_0515 v

def lowercase_0430_0515 (v : UInt32) : Bool :=
  if v < 0x04BD then lowercase_0430_04BB v else lowercase_04BD_0515 v

def lowercase_0517_0529 (v : UInt32) : Bool :=
  v == 0x0517 ||
  v == 0x0519 ||
  v == 0x051B ||
  v == 0x051D ||
  v == 0x051F ||
  v == 0x0521 ||
  v == 0x0523 ||
  v == 0x0525 ||
  v == 0x0527 ||
  v == 0x0529

def lowercase_052B_1C8A (v : UInt32) : Bool :=
  v == 0x052B ||
  v == 0x052D ||
  v == 0x052F ||
  v == 0x0558 ||
  (0x0560 ≤ v && v ≤ 0x0588) ||
  (0x058B ≤ v && v ≤ 0x058C) ||
  (0x10D0 ≤ v && v ≤ 0x10FA) ||
  (0x10FC ≤ v && v ≤ 0x10FF) ||
  (0x13F8 ≤ v && v ≤ 0x13FD) ||
  (0x1C80 ≤ v && v ≤ 0x1C88) ||
  v == 0x1C8A

def lowercase_0517_1C8A (v : UInt32) : Bool :=
  if v < 0x052B then lowercase_0517_0529 v else lowercase_052B_1C8A v

def lowercase_1D00_1E13 (v : UInt32) : Bool :=
  (0x1D00 ≤ v && v ≤ 0x1DBF) ||
  v == 0x1E01 ||
  v == 0x1E03 ||
  v == 0x1E05 ||
  v == 0x1E07 ||
  v == 0x1E09 ||
  v == 0x1E0B ||
  v == 0x1E0D ||
  v == 0x1E0F ||
  v == 0x1E11 ||
  v == 0x1E13

def lowercase_1E15_1E29 (v : UInt32) : Bool :=
  v == 0x1E15 ||
  v == 0x1E17 ||
  v == 0x1E19 ||
  v == 0x1E1B ||
  v == 0x1E1D ||
  v == 0x1E1F ||
  v == 0x1E21 ||
  v == 0x1E23 ||
  v == 0x1E25 ||
  v == 0x1E27 ||
  v == 0x1E29

def lowercase_1D00_1E29 (v : UInt32) : Bool :=
  if v < 0x1E15 then lowercase_1D00_1E13 v else lowercase_1E15_1E29 v

def lowercase_0517_1E29 (v : UInt32) : Bool :=
  if v < 0x1D00 then lowercase_0517_1C8A v else lowercase_1D00_1E29 v

def lowercase_1E2B_1E3F (v : UInt32) : Bool :=
  v == 0x1E2B ||
  v == 0x1E2D ||
  v == 0x1E2F ||
  v == 0x1E31 ||
  v == 0x1E33 ||
  v == 0x1E35 ||
  v == 0x1E37 ||
  v == 0x1E39 ||
  v == 0x1E3B ||
  v == 0x1E3D ||
  v == 0x1E3F

def lowercase_1E41_1E55 (v : UInt32) : Bool :=
  v == 0x1E41 ||
  v == 0x1E43 ||
  v == 0x1E45 ||
  v == 0x1E47 ||
  v == 0x1E49 ||
  v == 0x1E4B ||
  v == 0x1E4D ||
  v == 0x1E4F ||
  v == 0x1E51 ||
  v == 0x1E53 ||
  v == 0x1E55

def lowercase_1E2B_1E55 (v : UInt32) : Bool :=
  if v < 0x1E41 then lowercase_1E2B_1E3F v else lowercase_1E41_1E55 v

def lowercase_1E57_1E6B (v : UInt32) : Bool :=
  v == 0x1E57 ||
  v == 0x1E59 ||
  v == 0x1E5B ||
  v == 0x1E5D ||
  v == 0x1E5F ||
  v == 0x1E61 ||
  v == 0x1E63 ||
  v == 0x1E65 ||
  v == 0x1E67 ||
  v == 0x1E69 ||
  v == 0x1E6B

def lowercase_1E6D_1E81 (v : UInt32) : Bool :=
  v == 0x1E6D ||
  v == 0x1E6F ||
  v == 0x1E71 ||
  v == 0x1E73 ||
  v == 0x1E75 ||
  v == 0x1E77 ||
  v == 0x1E79 ||
  v == 0x1E7B ||
  v == 0x1E7D ||
  v == 0x1E7F ||
  v == 0x1E81

def lowercase_1E57_1E81 (v : UInt32) : Bool :=
  if v < 0x1E6D then lowercase_1E57_1E6B v else lowercase_1E6D_1E81 v

def lowercase_1E2B_1E81 (v : UInt32) : Bool :=
  if v < 0x1E57 then lowercase_1E2B_1E55 v else lowercase_1E57_1E81 v

def lowercase_0517_1E81 (v : UInt32) : Bool :=
  if v < 0x1E2B then lowercase_0517_1E29 v else lowercase_1E2B_1E81 v

def lowercase_0430_1E81 (v : UInt32) : Bool :=
  if v < 0x0517 then lowercase_0430_0515 v else lowercase_0517_1E81 v

def lowercase_00AA_1E81 (v : UInt32) : Bool :=
  if v < 0x0430 then lowercase_00AA_03FC v else lowercase_0430_1E81 v

def lowercase_1E83_1E9D (v : UInt32) : Bool :=
  v == 0x1E83 ||
  v == 0x1E85 ||
  v == 0x1E87 ||
  v == 0x1E89 ||
  v == 0x1E8B ||
  v == 0x1E8D ||
  v == 0x1E8F ||
  v == 0x1E91 ||
  v == 0x1E93 ||
  (0x1E95 ≤ v && v ≤ 0x1E9D)

def lowercase_1E9F_1EB3 (v : UInt32) : Bool :=
  v == 0x1E9F ||
  v == 0x1EA1 ||
  v == 0x1EA3 ||
  v == 0x1EA5 ||
  v == 0x1EA7 ||
  v == 0x1EA9 ||
  v == 0x1EAB ||
  v == 0x1EAD ||
  v == 0x1EAF ||
  v == 0x1EB1 ||
  v == 0x1EB3

def lowercase_1E83_1EB3 (v : UInt32) : Bool :=
  if v < 0x1E9F then lowercase_1E83_1E9D v else lowercase_1E9F_1EB3 v

def lowercase_1EB5_1EC9 (v : UInt32) : Bool :=
  v == 0x1EB5 ||
  v == 0x1EB7 ||
  v == 0x1EB9 ||
  v == 0x1EBB ||
  v == 0x1EBD ||
  v == 0x1EBF ||
  v == 0x1EC1 ||
  v == 0x1EC3 ||
  v == 0x1EC5 ||
  v == 0x1EC7 ||
  v == 0x1EC9

def lowercase_1ECB_1EDF (v : UInt32) : Bool :=
  v == 0x1ECB ||
  v == 0x1ECD ||
  v == 0x1ECF ||
  v == 0x1ED1 ||
  v == 0x1ED3 ||
  v == 0x1ED5 ||
  v == 0x1ED7 ||
  v == 0x1ED9 ||
  v == 0x1EDB ||
  v == 0x1EDD ||
  v == 0x1EDF

def lowercase_1EB5_1EDF (v : UInt32) : Bool :=
  if v < 0x1ECB then lowercase_1EB5_1EC9 v else lowercase_1ECB_1EDF v

def lowercase_1E83_1EDF (v : UInt32) : Bool :=
  if v < 0x1EB5 then lowercase_1E83_1EB3 v else lowercase_1EB5_1EDF v

def lowercase_1EE1_1EF5 (v : UInt32) : Bool :=
  v == 0x1EE1 ||
  v == 0x1EE3 ||
  v == 0x1EE5 ||
  v == 0x1EE7 ||
  v == 0x1EE9 ||
  v == 0x1EEB ||
  v == 0x1EED ||
  v == 0x1EEF ||
  v == 0x1EF1 ||
  v == 0x1EF3 ||
  v == 0x1EF5

def lowercase_1EF7_1F67 (v : UInt32) : Bool :=
  v == 0x1EF7 ||
  v == 0x1EF9 ||
  v == 0x1EFB ||
  v == 0x1EFD ||
  (0x1EFF ≤ v && v ≤ 0x1F07) ||
  (0x1F10 ≤ v && v ≤ 0x1F15) ||
  (0x1F20 ≤ v && v ≤ 0x1F27) ||
  (0x1F30 ≤ v && v ≤ 0x1F37) ||
  (0x1F40 ≤ v && v ≤ 0x1F45) ||
  (0x1F50 ≤ v && v ≤ 0x1F57) ||
  (0x1F60 ≤ v && v ≤ 0x1F67)

def lowercase_1EE1_1F67 (v : UInt32) : Bool :=
  if v < 0x1EF7 then lowercase_1EE1_1EF5 v else lowercase_1EF7_1F67 v

def lowercase_1F70_1FD7 (v : UInt32) : Bool :=
  (0x1F70 ≤ v && v ≤ 0x1F7D) ||
  (0x1F80 ≤ v && v ≤ 0x1F87) ||
  (0x1F90 ≤ v && v ≤ 0x1F97) ||
  (0x1FA0 ≤ v && v ≤ 0x1FA7) ||
  (0x1FB0 ≤ v && v ≤ 0x1FB4) ||
  (0x1FB6 ≤ v && v ≤ 0x1FB7) ||
  v == 0x1FBE ||
  (0x1FC2 ≤ v && v ≤ 0x1FC4) ||
  (0x1FC6 ≤ v && v ≤ 0x1FC7) ||
  (0x1FD0 ≤ v && v ≤ 0x1FD3) ||
  (0x1FD6 ≤ v && v ≤ 0x1FD7)

def lowercase_1FE0_2134 (v : UInt32) : Bool :=
  (0x1FE0 ≤ v && v ≤ 0x1FE7) ||
  (0x1FF2 ≤ v && v ≤ 0x1FF4) ||
  (0x1FF6 ≤ v && v ≤ 0x1FF7) ||
  v == 0x2071 ||
  v == 0x207F ||
  (0x2090 ≤ v && v ≤ 0x209F) ||
  v == 0x210A ||
  (0x210E ≤ v && v ≤ 0x210F) ||
  v == 0x2113 ||
  v == 0x212F ||
  v == 0x2134

def lowercase_1F70_2134 (v : UInt32) : Bool :=
  if v < 0x1FE0 then lowercase_1F70_1FD7 v else lowercase_1FE0_2134 v

def lowercase_1EE1_2134 (v : UInt32) : Bool :=
  if v < 0x1F70 then lowercase_1EE1_1F67 v else lowercase_1F70_2134 v

def lowercase_1E83_2134 (v : UInt32) : Bool :=
  if v < 0x1EE1 then lowercase_1E83_1EDF v else lowercase_1EE1_2134 v

def lowercase_2139_2C66 (v : UInt32) : Bool :=
  v == 0x2139 ||
  (0x213C ≤ v && v ≤ 0x213D) ||
  (0x2146 ≤ v && v ≤ 0x2149) ||
  v == 0x214E ||
  (0x2170 ≤ v && v ≤ 0x217F) ||
  v == 0x2184 ||
  (0x24D0 ≤ v && v ≤ 0x24E9) ||
  (0x2C30 ≤ v && v ≤ 0x2C5F) ||
  v == 0x2C61 ||
  (0x2C65 ≤ v && v ≤ 0x2C66)

def lowercase_2C68_2C89 (v : UInt32) : Bool :=
  v == 0x2C68 ||
  v == 0x2C6A ||
  v == 0x2C6C ||
  v == 0x2C71 ||
  (0x2C73 ≤ v && v ≤ 0x2C74) ||
  (0x2C76 ≤ v && v ≤ 0x2C7D) ||
  v == 0x2C81 ||
  v == 0x2C83 ||
  v == 0x2C85 ||
  v == 0x2C87 ||
  v == 0x2C89

def lowercase_2139_2C89 (v : UInt32) : Bool :=
  if v < 0x2C68 then lowercase_2139_2C66 v else lowercase_2C68_2C89 v

def lowercase_2C8B_2C9F (v : UInt32) : Bool :=
  v == 0x2C8B ||
  v == 0x2C8D ||
  v == 0x2C8F ||
  v == 0x2C91 ||
  v == 0x2C93 ||
  v == 0x2C95 ||
  v == 0x2C97 ||
  v == 0x2C99 ||
  v == 0x2C9B ||
  v == 0x2C9D ||
  v == 0x2C9F

def lowercase_2CA1_2CB5 (v : UInt32) : Bool :=
  v == 0x2CA1 ||
  v == 0x2CA3 ||
  v == 0x2CA5 ||
  v == 0x2CA7 ||
  v == 0x2CA9 ||
  v == 0x2CAB ||
  v == 0x2CAD ||
  v == 0x2CAF ||
  v == 0x2CB1 ||
  v == 0x2CB3 ||
  v == 0x2CB5

def lowercase_2C8B_2CB5 (v : UInt32) : Bool :=
  if v < 0x2CA1 then lowercase_2C8B_2C9F v else lowercase_2CA1_2CB5 v

def lowercase_2139_2CB5 (v : UInt32) : Bool :=
  if v < 0x2C8B then lowercase_2139_2C89 v else lowercase_2C8B_2CB5 v

def lowercase_2CB7_2CCB (v : UInt32) : Bool :=
  v == 0x2CB7 ||
  v == 0x2CB9 ||
  v == 0x2CBB ||
  v == 0x2CBD ||
  v == 0x2CBF ||
  v == 0x2CC1 ||
  v == 0x2CC3 ||
  v == 0x2CC5 ||
  v == 0x2CC7 ||
  v == 0x2CC9 ||
  v == 0x2CCB

def lowercase_2CCD_2CE1 (v : UInt32) : Bool :=
  v == 0x2CCD ||
  v == 0x2CCF ||
  v == 0x2CD1 ||
  v == 0x2CD3 ||
  v == 0x2CD5 ||
  v == 0x2CD7 ||
  v == 0x2CD9 ||
  v == 0x2CDB ||
  v == 0x2CDD ||
  v == 0x2CDF ||
  v == 0x2CE1

def lowercase_2CB7_2CE1 (v : UInt32) : Bool :=
  if v < 0x2CCD then lowercase_2CB7_2CCB v else lowercase_2CCD_2CE1 v

def lowercase_2CE3_A647 (v : UInt32) : Bool :=
  (0x2CE3 ≤ v && v ≤ 0x2CE4) ||
  v == 0x2CEC ||
  v == 0x2CEE ||
  v == 0x2CF3 ||
  (0x2D00 ≤ v && v ≤ 0x2D25) ||
  v == 0x2D27 ||
  v == 0x2D2D ||
  v == 0xA641 ||
  v == 0xA643 ||
  v == 0xA645 ||
  v == 0xA647

def lowercase_A649_A65D (v : UInt32) : Bool :=
  v == 0xA649 ||
  v == 0xA64B ||
  v == 0xA64D ||
  v == 0xA64F ||
  v == 0xA651 ||
  v == 0xA653 ||
  v == 0xA655 ||
  v == 0xA657 ||
  v == 0xA659 ||
  v == 0xA65B ||
  v == 0xA65D

def lowercase_2CE3_A65D (v : UInt32) : Bool :=
  if v < 0xA649 then lowercase_2CE3_A647 v else lowercase_A649_A65D v

def lowercase_2CB7_A65D (v : UInt32) : Bool :=
  if v < 0x2CE3 then lowercase_2CB7_2CE1 v else lowercase_2CE3_A65D v

def lowercase_2139_A65D (v : UInt32) : Bool :=
  if v < 0x2CB7 then lowercase_2139_2CB5 v else lowercase_2CB7_A65D v

def lowercase_1E83_A65D (v : UInt32) : Bool :=
  if v < 0x2139 then lowercase_1E83_2134 v else lowercase_2139_A65D v

def lowercase_A65F_A683 (v : UInt32) : Bool :=
  v == 0xA65F ||
  v == 0xA661 ||
  v == 0xA663 ||
  v == 0xA665 ||
  v == 0xA667 ||
  v == 0xA669 ||
  v == 0xA66B ||
  v == 0xA66D ||
  v == 0xA681 ||
  v == 0xA683

def lowercase_A685_A699 (v : UInt32) : Bool :=
  v == 0xA685 ||
  v == 0xA687 ||
  v == 0xA689 ||
  v == 0xA68B ||
  v == 0xA68D ||
  v == 0xA68F ||
  v == 0xA691 ||
  v == 0xA693 ||
  v == 0xA695 ||
  v == 0xA697 ||
  v == 0xA699

def lowercase_A65F_A699 (v : UInt32) : Bool :=
  if v < 0xA685 then lowercase_A65F_A683 v else lowercase_A685_A699 v

def lowercase_A69B_A737 (v : UInt32) : Bool :=
  (0xA69B ≤ v && v ≤ 0xA69D) ||
  v == 0xA723 ||
  v == 0xA725 ||
  v == 0xA727 ||
  v == 0xA729 ||
  v == 0xA72B ||
  v == 0xA72D ||
  (0xA72F ≤ v && v ≤ 0xA731) ||
  v == 0xA733 ||
  v == 0xA735 ||
  v == 0xA737

def lowercase_A739_A74D (v : UInt32) : Bool :=
  v == 0xA739 ||
  v == 0xA73B ||
  v == 0xA73D ||
  v == 0xA73F ||
  v == 0xA741 ||
  v == 0xA743 ||
  v == 0xA745 ||
  v == 0xA747 ||
  v == 0xA749 ||
  v == 0xA74B ||
  v == 0xA74D

def lowercase_A69B_A74D (v : UInt32) : Bool :=
  if v < 0xA739 then lowercase_A69B_A737 v else lowercase_A739_A74D v

def lowercase_A65F_A74D (v : UInt32) : Bool :=
  if v < 0xA69B then lowercase_A65F_A699 v else lowercase_A69B_A74D v

def lowercase_A74F_A763 (v : UInt32) : Bool :=
  v == 0xA74F ||
  v == 0xA751 ||
  v == 0xA753 ||
  v == 0xA755 ||
  v == 0xA757 ||
  v == 0xA759 ||
  v == 0xA75B ||
  v == 0xA75D ||
  v == 0xA75F ||
  v == 0xA761 ||
  v == 0xA763

def lowercase_A765_A783 (v : UInt32) : Bool :=
  v == 0xA765 ||
  v == 0xA767 ||
  v == 0xA769 ||
  v == 0xA76B ||
  v == 0xA76D ||
  (0xA76F ≤ v && v ≤ 0xA778) ||
  v == 0xA77A ||
  v == 0xA77C ||
  v == 0xA77F ||
  v == 0xA781 ||
  v == 0xA783

def lowercase_A74F_A783 (v : UInt32) : Bool :=
  if v < 0xA765 then lowercase_A74F_A763 v else lowercase_A765_A783 v

def lowercase_A785_A79F (v : UInt32) : Bool :=
  v == 0xA785 ||
  v == 0xA787 ||
  v == 0xA78C ||
  v == 0xA78E ||
  v == 0xA791 ||
  (0xA793 ≤ v && v ≤ 0xA795) ||
  v == 0xA797 ||
  v == 0xA799 ||
  v == 0xA79B ||
  v == 0xA79D ||
  v == 0xA79F

def lowercase_A7A1_A7BD (v : UInt32) : Bool :=
  v == 0xA7A1 ||
  v == 0xA7A3 ||
  v == 0xA7A5 ||
  v == 0xA7A7 ||
  v == 0xA7A9 ||
  v == 0xA7AF ||
  v == 0xA7B5 ||
  v == 0xA7B7 ||
  v == 0xA7B9 ||
  v == 0xA7BB ||
  v == 0xA7BD

def lowercase_A785_A7BD (v : UInt32) : Bool :=
  if v < 0xA7A1 then lowercase_A785_A79F v else lowercase_A7A1_A7BD v

def lowercase_A74F_A7BD (v : UInt32) : Bool :=
  if v < 0xA785 then lowercase_A74F_A783 v else lowercase_A785_A7BD v

def lowercase_A65F_A7BD (v : UInt32) : Bool :=
  if v < 0xA74F then lowercase_A65F_A74D v else lowercase_A74F_A7BD v

def lowercase_A7BF_A7D5 (v : UInt32) : Bool :=
  v == 0xA7BF ||
  v == 0xA7C1 ||
  v == 0xA7C3 ||
  v == 0xA7C8 ||
  v == 0xA7CA ||
  v == 0xA7CD ||
  v == 0xA7CF ||
  v == 0xA7D1 ||
  v == 0xA7D3 ||
  v == 0xA7D5

def lowercase_A7D7_FB17 (v : UInt32) : Bool :=
  v == 0xA7D7 ||
  v == 0xA7D9 ||
  v == 0xA7DB ||
  (0xA7F1 ≤ v && v ≤ 0xA7F4) ||
  v == 0xA7F6 ||
  (0xA7F8 ≤ v && v ≤ 0xA7FA) ||
  (0xAB30 ≤ v && v ≤ 0xAB5A) ||
  (0xAB5C ≤ v && v ≤ 0xAB69) ||
  (0xAB70 ≤ v && v ≤ 0xABBF) ||
  (0xFB00 ≤ v && v ≤ 0xFB06) ||
  (0xFB13 ≤ v && v ≤ 0xFB17)

def lowercase_A7BF_FB17 (v : UInt32) : Bool :=
  if v < 0xA7D7 then lowercase_A7BF_A7D5 v else lowercase_A7D7_FB17 v

def lowercase_FF41_107BF (v : UInt32) : Bool :=
  (0xFF41 ≤ v && v ≤ 0xFF5A) ||
  (0x10428 ≤ v && v ≤ 0x1044F) ||
  (0x104D8 ≤ v && v ≤ 0x104FB) ||
  (0x10597 ≤ v && v ≤ 0x105A1) ||
  (0x105A3 ≤ v && v ≤ 0x105B1) ||
  (0x105B3 ≤ v && v ≤ 0x105B9) ||
  (0x105BB ≤ v && v ≤ 0x105BC) ||
  v == 0x10780 ||
  (0x10783 ≤ v && v ≤ 0x10785) ||
  (0x10787 ≤ v && v ≤ 0x107B0) ||
  (0x107B2 ≤ v && v ≤ 0x107BF)

def lowercase_10CC0_1D4BB (v : UInt32) : Bool :=
  (0x10CC0 ≤ v && v ≤ 0x10CF2) ||
  (0x10D70 ≤ v && v ≤ 0x10D85) ||
  (0x118C0 ≤ v && v ≤ 0x118DF) ||
  (0x16E60 ≤ v && v ≤ 0x16E7F) ||
  (0x16EBB ≤ v && v ≤ 0x16ED3) ||
  (0x1D41A ≤ v && v ≤ 0x1D433) ||
  (0x1D44E ≤ v && v ≤ 0x1D454) ||
  (0x1D456 ≤ v && v ≤ 0x1D467) ||
  (0x1D482 ≤ v && v ≤ 0x1D49B) ||
  (0x1D4B6 ≤ v && v ≤ 0x1D4B9) ||
  v == 0x1D4BB

def lowercase_FF41_1D4BB (v : UInt32) : Bool :=
  if v < 0x10CC0 then lowercase_FF41_107BF v else lowercase_10CC0_1D4BB v

def lowercase_A7BF_1D4BB (v : UInt32) : Bool :=
  if v < 0xFF41 then lowercase_A7BF_FB17 v else lowercase_FF41_1D4BB v

def lowercase_1D4BD_1D6A6 (v : UInt32) : Bool :=
  (0x1D4BD ≤ v && v ≤ 0x1D4C3) ||
  (0x1D4C5 ≤ v && v ≤ 0x1D4CF) ||
  (0x1D4EA ≤ v && v ≤ 0x1D503) ||
  (0x1D51E ≤ v && v ≤ 0x1D537) ||
  (0x1D552 ≤ v && v ≤ 0x1D56B) ||
  (0x1D586 ≤ v && v ≤ 0x1D59F) ||
  (0x1D5BA ≤ v && v ≤ 0x1D5D3) ||
  (0x1D5EE ≤ v && v ≤ 0x1D607) ||
  (0x1D622 ≤ v && v ≤ 0x1D63B) ||
  (0x1D656 ≤ v && v ≤ 0x1D66F) ||
  (0x1D68A ≤ v && v ≤ 0x1D6A6)

def lowercase_1D6C2_1D7CB (v : UInt32) : Bool :=
  (0x1D6C2 ≤ v && v ≤ 0x1D6DA) ||
  (0x1D6DC ≤ v && v ≤ 0x1D6E1) ||
  (0x1D6FC ≤ v && v ≤ 0x1D714) ||
  (0x1D716 ≤ v && v ≤ 0x1D71B) ||
  (0x1D736 ≤ v && v ≤ 0x1D74E) ||
  (0x1D750 ≤ v && v ≤ 0x1D755) ||
  (0x1D770 ≤ v && v ≤ 0x1D788) ||
  (0x1D78A ≤ v && v ≤ 0x1D78F) ||
  (0x1D7AA ≤ v && v ≤ 0x1D7C2) ||
  (0x1D7C4 ≤ v && v ≤ 0x1D7C9) ||
  v == 0x1D7CB

def lowercase_1D4BD_1D7CB (v : UInt32) : Bool :=
  if v < 0x1D6C2 then lowercase_1D4BD_1D6A6 v else lowercase_1D6C2_1D7CB v

def lowercase_1DF00_1DF71 (v : UInt32) : Bool :=
  (0x1DF00 ≤ v && v ≤ 0x1DF09) ||
  (0x1DF0B ≤ v && v ≤ 0x1DF3F) ||
  (0x1DF41 ≤ v && v ≤ 0x1DF47) ||
  v == 0x1DF49 ||
  (0x1DF4B ≤ v && v ≤ 0x1DF4C) ||
  (0x1DF4E ≤ v && v ≤ 0x1DF50) ||
  (0x1DF52 ≤ v && v ≤ 0x1DF67) ||
  v == 0x1DF69 ||
  v == 0x1DF6B ||
  v == 0x1DF6D ||
  (0x1DF6F ≤ v && v ≤ 0x1DF71)

def lowercase_1DF73_1E943 (v : UInt32) : Bool :=
  v == 0x1DF73 ||
  v == 0x1DF75 ||
  v == 0x1DF77 ||
  v == 0x1DF79 ||
  v == 0x1DF7B ||
  v == 0x1DF7D ||
  v == 0x1DF7F ||
  (0x1DF90 ≤ v && v ≤ 0x1DF96) ||
  (0x1DFCD ≤ v && v ≤ 0x1DFFF) ||
  (0x1E030 ≤ v && v ≤ 0x1E06D) ||
  (0x1E922 ≤ v && v ≤ 0x1E943)

def lowercase_1DF00_1E943 (v : UInt32) : Bool :=
  if v < 0x1DF73 then lowercase_1DF00_1DF71 v else lowercase_1DF73_1E943 v

def lowercase_1D4BD_1E943 (v : UInt32) : Bool :=
  if v < 0x1DF00 then lowercase_1D4BD_1D7CB v else lowercase_1DF00_1E943 v

def lowercase_A7BF_1E943 (v : UInt32) : Bool :=
  if v < 0x1D4BD then lowercase_A7BF_1D4BB v else lowercase_1D4BD_1E943 v

def lowercase_A65F_1E943 (v : UInt32) : Bool :=
  if v < 0xA7BF then lowercase_A65F_A7BD v else lowercase_A7BF_1E943 v

def lowercase_1E83_1E943 (v : UInt32) : Bool :=
  if v < 0xA65F then lowercase_1E83_A65D v else lowercase_A65F_1E943 v

def lowercase_00AA_1E943 (v : UInt32) : Bool :=
  if v < 0x1E83 then lowercase_00AA_1E81 v else lowercase_1E83_1E943 v

/-- Checks whether a character has the Unicode `Lowercase` property. -/
public def isUnicodeLower (c : Char) : Bool :=
  if c.val < 0x80 then c.isLower else lowercase_00AA_1E943 c.val

-- The functions below form a binary search tree over the 677 ranges of characters above U+007F
-- that have the Unicode `Uppercase` property, in increasing order.

def uppercase_00C0_010E (v : UInt32) : Bool :=
  (0x00C0 ≤ v && v ≤ 0x00D6) ||
  (0x00D8 ≤ v && v ≤ 0x00DE) ||
  v == 0x0100 ||
  v == 0x0102 ||
  v == 0x0104 ||
  v == 0x0106 ||
  v == 0x0108 ||
  v == 0x010A ||
  v == 0x010C ||
  v == 0x010E

def uppercase_0110_0124 (v : UInt32) : Bool :=
  v == 0x0110 ||
  v == 0x0112 ||
  v == 0x0114 ||
  v == 0x0116 ||
  v == 0x0118 ||
  v == 0x011A ||
  v == 0x011C ||
  v == 0x011E ||
  v == 0x0120 ||
  v == 0x0122 ||
  v == 0x0124

def uppercase_00C0_0124 (v : UInt32) : Bool :=
  if v < 0x0110 then uppercase_00C0_010E v else uppercase_0110_0124 v

def uppercase_0126_0139 (v : UInt32) : Bool :=
  v == 0x0126 ||
  v == 0x0128 ||
  v == 0x012A ||
  v == 0x012C ||
  v == 0x012E ||
  v == 0x0130 ||
  v == 0x0132 ||
  v == 0x0134 ||
  v == 0x0136 ||
  v == 0x0139

def uppercase_013B_0150 (v : UInt32) : Bool :=
  v == 0x013B ||
  v == 0x013D ||
  v == 0x013F ||
  v == 0x0141 ||
  v == 0x0143 ||
  v == 0x0145 ||
  v == 0x0147 ||
  v == 0x014A ||
  v == 0x014C ||
  v == 0x014E ||
  v == 0x0150

def uppercase_0126_0150 (v : UInt32) : Bool :=
  if v < 0x013B then uppercase_0126_0139 v else uppercase_013B_0150 v

def uppercase_00C0_0150 (v : UInt32) : Bool :=
  if v < 0x0126 then uppercase_00C0_0124 v else uppercase_0126_0150 v

def uppercase_0152_0164 (v : UInt32) : Bool :=
  v == 0x0152 ||
  v == 0x0154 ||
  v == 0x0156 ||
  v == 0x0158 ||
  v == 0x015A ||
  v == 0x015C ||
  v == 0x015E ||
  v == 0x0160 ||
  v == 0x0162 ||
  v == 0x0164

def uppercase_0166_017B (v : UInt32) : Bool :=
  v == 0x0166 ||
  v == 0x0168 ||
  v == 0x016A ||
  v == 0x016C ||
  v == 0x016E ||
  v == 0x0170 ||
  v == 0x0172 ||
  v == 0x0174 ||
  v == 0x0176 ||
  (0x0178 ≤ v && v ≤ 0x0179) ||
  v == 0x017B

def uppercase_0152_017B (v : UInt32) : Bool :=
  if v < 0x0166 then uppercase_0152_0164 v else uppercase_0166_017B v

def uppercase_017D_01A0 (v : UInt32) : Bool :=
  v == 0x017D ||
  (0x0181 ≤ v && v ≤ 0x0182) ||
  v == 0x0184 ||
  (0x0186 ≤ v && v ≤ 0x0187) ||
  (0x0189 ≤ v && v ≤ 0x018B) ||
  (0x018E ≤ v && v ≤ 0x0191) ||
  (0x0193 ≤ v && v ≤ 0x0194) ||
  (0x0196 ≤ v && v ≤ 0x0198) ||
  (0x019C ≤ v && v ≤ 0x019D) ||
  (0x019F ≤ v && v ≤ 0x01A0)

def uppercase_01A2_01C4 (v : UInt32) : Bool :=
  v == 0x01A2 ||
  v == 0x01A4 ||
  (0x01A6 ≤ v && v ≤ 0x01A7) ||
  v == 0x01A9 ||
  v == 0x01AC ||
  (0x01AE ≤ v && v ≤ 0x01AF) ||
  (0x01B1 ≤ v && v ≤ 0x01B3) ||
  v == 0x01B5 ||
  (0x01B7 ≤ v && v ≤ 0x01B8) ||
  v == 0x01BC ||
  v == 0x01C4

def uppercase_017D_01C4 (v : UInt32) : Bool :=
  if v < 0x01A2 then uppercase_017D_01A0 v else uppercase_01A2_01C4 v

def uppercase_0152_01C4 (v : UInt32) : Bool :=
  if v < 0x017D then uppercase_0152_017B v else uppercase_017D_01C4 v

def uppercase_00C0_01C4 (v : UInt32) : Bool :=
  if v < 0x0152 then uppercase_00C0_0150 v else uppercase_0152_01C4 v

def uppercase_01C7_01DB (v : UInt32) : Bool :=
  v == 0x01C7 ||
  v == 0x01CA ||
  v == 0x01CD ||
  v == 0x01CF ||
  v == 0x01D1 ||
  v == 0x01D3 ||
  v == 0x01D5 ||
  v == 0x01D7 ||
  v == 0x01D9 ||
  v == 0x01DB

def uppercase_01DE_01F4 (v : UInt32) : Bool :=
  v == 0x01DE ||
  v == 0x01E0 ||
  v == 0x01E2 ||
  v == 0x01E4 ||
  v == 0x01E6 ||
  v == 0x01E8 ||
  v == 0x01EA ||
  v == 0x01EC ||
  v == 0x01EE ||
  v == 0x01F1 ||
  v == 0x01F4

def uppercase_01C7_01F4 (v : UInt32) : Bool :=
  if v < 0x01DE then uppercase_01C7_01DB v else uppercase_01DE_01F4 v

def uppercase_01F6_020A (v : UInt32) : Bool :=
  (0x01F6 ≤ v && v ≤ 0x01F8) ||
  v == 0x01FA ||
  v == 0x01FC ||
  v == 0x01FE ||
  v == 0x0200 ||
  v == 0x0202 ||
  v == 0x0204 ||
  v == 0x0206 ||
  v == 0x0208 ||
  v == 0x020A

def uppercase_020C_0220 (v : UInt32) : Bool :=
  v == 0x020C ||
  v == 0x020E ||
  v == 0x0210 ||
  v == 0x0212 ||
  v == 0x0214 ||
  v == 0x0216 ||
  v == 0x0218 ||
  v == 0x021A ||
  v == 0x021C ||
  v == 0x021E ||
  v == 0x0220

def uppercase_01F6_0220 (v : UInt32) : Bool :=
  if v < 0x020C then uppercase_01F6_020A v else uppercase_020C_0220 v

def uppercase_01C7_0220 (v : UInt32) : Bool :=
  if v < 0x01F6 then uppercase_01C7_01F4 v else uppercase_01F6_0220 v

def uppercase_0222_023B (v : UInt32) : Bool :=
  v == 0x0222 ||
  v == 0x0224 ||
  v == 0x0226 ||
  v == 0x0228 ||
  v == 0x022A ||
  v == 0x022C ||
  v == 0x022E ||
  v == 0x0230 ||
  v == 0x0232 ||
  (0x023A ≤ v && v ≤ 0x023B)

def uppercase_023D_037F (v : UInt32) : Bool :=
  (0x023D ≤ v && v ≤ 0x023E) ||
  v == 0x0241 ||
  (0x0243 ≤ v && v ≤ 0x0246) ||
  v == 0x0248 ||
  v == 0x024A ||
  v == 0x024C ||
  v == 0x024E ||
  v == 0x0370 ||
  v == 0x0372 ||
  v == 0x0376 ||
  v == 0x037F

def uppercase_0222_037F (v : UInt32) : Bool :=
  if v < 0x023D then uppercase_0222_023B v else uppercase_023D_037F v

def uppercase_0386_03DC (v : UInt32) : Bool :=
  v == 0x0386 ||
  (0x0388 ≤ v && v ≤ 0x038A) ||
  v == 0x038C ||
  (0x038E ≤ v && v ≤ 0x038F) ||
  (0x0391 ≤ v && v ≤ 0x03A1) ||
  (0x03A3 ≤ v && v ≤ 0x03AB) ||
  v == 0x03CF ||
  (0x03D2 ≤ v && v ≤ 0x03D4) ||
  v == 0x03D8 ||
  v == 0x03DA ||
  v == 0x03DC

def uppercase_03DE_03F7 (v : UInt32) : Bool :=
  v == 0x03DE ||
  v == 0x03E0 ||
  v == 0x03E2 ||
  v == 0x03E4 ||
  v == 0x03E6 ||
  v == 0x03E8 ||
  v == 0x03EA ||
  v == 0x03EC ||
  v == 0x03EE ||
  v == 0x03F4 ||
  v == 0x03F7

def uppercase_0386_03F7 (v : UInt32) : Bool :=
  if v < 0x03DE then uppercase_0386_03DC v else uppercase_03DE_03F7 v

def uppercase_0222_03F7 (v : UInt32) : Bool :=
  if v < 0x0386 then uppercase_0222_037F v else uppercase_0386_03F7 v

def uppercase_01C7_03F7 (v : UInt32) : Bool :=
  if v < 0x0222 then uppercase_01C7_0220 v else uppercase_0222_03F7 v

def uppercase_00C0_03F7 (v : UInt32) : Bool :=
  if v < 0x01C7 then uppercase_00C0_01C4 v else uppercase_01C7_03F7 v

def uppercase_03F9_046E (v : UInt32) : Bool :=
  (0x03F9 ≤ v && v ≤ 0x03FA) ||
  (0x03FD ≤ v && v ≤ 0x042F) ||
  v == 0x0460 ||
  v == 0x0462 ||
  v == 0x0464 ||
  v == 0x0466 ||
  v == 0x0468 ||
  v == 0x046A ||
  v == 0x046C ||
  v == 0x046E

def uppercase_0470_048C (v : UInt32) : Bool :=
  v == 0x0470 ||
  v == 0x0472 ||
  v == 0x0474 ||
  v == 0x0476 ||
  v == 0x0478 ||
  v == 0x047A ||
  v == 0x047C ||
  v == 0x047E ||
  v == 0x0480 ||
  v == 0x048A ||
  v == 0x048C

def uppercase_03F9_048C (v : UInt32) : Bool :=
  if v < 0x0470 then uppercase_03F9_046E v else uppercase_0470_048C v

def uppercase_048E_04A0 (v : UInt32) : Bool :=
  v == 0x048E ||
  v == 0x0490 ||
  v == 0x0492 ||
  v == 0x0494 ||
  v == 0x0496 ||
  v == 0x0498 ||
  v == 0x049A ||
  v == 0x049C ||
  v == 0x049E ||
  v == 0x04A0

def uppercase_04A2_04B6 (v : UInt32) : Bool :=
  v == 0x04A2 ||
  v == 0x04A4 ||
  v == 0x04A6 ||
  v == 0x04A8 ||
  v == 0x04AA ||
  v == 0x04AC ||
  v == 0x04AE ||
  v == 0x04B0 ||
  v == 0x04B2 ||
  v == 0x04B4 ||
  v == 0x04B6

def uppercase_048E_04B6 (v : UInt32) : Bool :=
  if v < 0x04A2 then uppercase_048E_04A0 v else uppercase_04A2_04B6 v

def uppercase_03F9_04B6 (v : UInt32) : Bool :=
  if v < 0x048E then uppercase_03F9_048C v else uppercase_048E_04B6 v

def uppercase_04B8_04CB (v : UInt32) : Bool :=
  v == 0x04B8 ||
  v == 0x04BA ||
  v == 0x04BC ||
  v == 0x04BE ||
  (0x04C0 ≤ v && v ≤ 0x04C1) ||
  v == 0x04C3 ||
  v == 0x04C5 ||
  v == 0x04C7 ||
  v == 0x04C9 ||
  v == 0x04CB

def uppercase_04CD_04E2 (v : UInt32) : Bool :=
  v == 0x04CD ||
  v == 0x04D0 ||
  v == 0x04D2 ||
  v == 0x04D4 ||
  v == 0x04D6 ||
  v == 0x04D8 ||
  v == 0x04DA ||
  v == 0x04DC ||
  v == 0x04DE ||
  v == 0x04E0 ||
  v == 0x04E2

def uppercase_04B8_04E2 (v : UInt32) : Bool :=
  if v < 0x04CD then uppercase_04B8_04CB v else uppercase_04CD_04E2 v

def uppercase_04E4_04F6 (v : UInt32) : Bool :=
  v == 0x04E4 ||
  v == 0x04E6 ||
  v == 0x04E8 ||
  v == 0x04EA ||
  v == 0x04EC ||
  v == 0x04EE ||
  v == 0x04F0 ||
  v == 0x04F2 ||
  v == 0x04F4 ||
  v == 0x04F6

def uppercase_04F8_050C (v : UInt32) : Bool :=
  v == 0x04F8 ||
  v == 0x04FA ||
  v == 0x04FC ||
  v == 0x04FE ||
  v == 0x0500 ||
  v == 0x0502 ||
  v == 0x0504 ||
  v == 0x0506 ||
  v == 0x0508 ||
  v == 0x050A ||
  v == 0x050C

def uppercase_04E4_050C (v : UInt32) : Bool :=
  if v < 0x04F8 then uppercase_04E4_04F6 v else uppercase_04F8_050C v

def uppercase_04B8_050C (v : UInt32) : Bool :=
  if v < 0x04E4 then uppercase_04B8_04E2 v else uppercase_04E4_050C v

def uppercase_03F9_050C (v : UInt32) : Bool :=
  if v < 0x04B8 then uppercase_03F9_04B6 v else uppercase_04B8_050C v

def uppercase_050E_0520 (v : UInt32) : Bool :=
  v == 0x050E ||
  v == 0x0510 ||
  v == 0x0512 ||
  v == 0x0514 ||
  v == 0x0516 ||
  v == 0x0518 ||
  v == 0x051A ||
  v == 0x051C ||
  v == 0x051E ||
  v == 0x0520

def uppercase_0522_10CD (v : UInt32) : Bool :=
  v == 0x0522 ||
  v == 0x0524 ||
  v == 0x0526 ||
  v == 0x0528 ||
  v == 0x052A ||
  v == 0x052C ||
  v == 0x052E ||
  (0x0531 ≤ v && v ≤ 0x0556) ||
  (0x10A0 ≤ v && v ≤ 0x10C5) ||
  v == 0x10C7 ||
  v == 0x10CD

def uppercase_050E_10CD (v : UInt32) : Bool :=
  if v < 0x0522 then uppercase_050E_0520 v else uppercase_0522_10CD v

def uppercase_13A0_1E0A (v : UInt32) : Bool :=
  (0x13A0 ≤ v && v ≤ 0x13F5) ||
  v == 0x1C89 ||
  (0x1C90 ≤ v && v ≤ 0x1CBA) ||
  (0x1CBD ≤ v && v ≤ 0x1CBF) ||
  v == 0x1E00 ||
  v == 0x1E02 ||
  v == 0x1E04 ||
  v == 0x1E06 ||
  v == 0x1E08 ||
  v == 0x1E0A

def uppercase_1E0C_1E20 (v : UInt32) : Bool :=
  v == 0x1E0C ||
  v == 0x1E0E ||
  v == 0x1E10 ||
  v == 0x1E12 ||
  v == 0x1E14 ||
  v == 0x1E16 ||
  v == 0x1E18 ||
  v == 0x1E1A ||
  v == 0x1E1C ||
  v == 0x1E1E ||
  v == 0x1E20

def uppercase_13A0_1E20 (v : UInt32) : Bool :=
  if v < 0x1E0C then uppercase_13A0_1E0A v else uppercase_1E0C_1E20 v

def uppercase_050E_1E20 (v : UInt32) : Bool :=
  if v < 0x13A0 then uppercase_050E_10CD v else uppercase_13A0_1E20 v

def uppercase_1E22_1E34 (v : UInt32) : Bool :=
  v == 0x1E22 ||
  v == 0x1E24 ||
  v == 0x1E26 ||
  v == 0x1E28 ||
  v == 0x1E2A ||
  v == 0x1E2C ||
  v == 0x1E2E ||
  v == 0x1E30 ||
  v == 0x1E32 ||
  v == 0x1E34

def uppercase_1E36_1E4A (v : UInt32) : Bool :=
  v == 0x1E36 ||
  v == 0x1E38 ||
  v == 0x1E3A ||
  v == 0x1E3C ||
  v == 0x1E3E ||
  v == 0x1E40 ||
  v == 0x1E42 ||
  v == 0x1E44 ||
  v == 0x1E46 ||
  v == 0x1E48 ||
  v == 0x1E4A

def uppercase_1E22_1E4A (v : UInt32) : Bool :=
  if v < 0x1E36 then uppercase_1E22_1E34 v else uppercase_1E36_1E4A v

def uppercase_1E4C_1E60 (v : UInt32) : Bool :=
  v == 0x1E4C ||
  v == 0x1E4E ||
  v == 0x1E50 ||
  v == 0x1E52 ||
  v == 0x1E54 ||
  v == 0x1E56 ||
  v == 0x1E58 ||
  v == 0x1E5A ||
  v == 0x1E5C ||
  v == 0x1E5E ||
  v == 0x1E60

def uppercase_1E62_1E76 (v : UInt32) : Bool :=
  v == 0x1E62 ||
  v == 0x1E64 ||
  v == 0x1E66 ||
  v == 0x1E68 ||
  v == 0x1E6A ||
  v == 0x1E6C ||
  v == 0x1E6E ||
  v == 0x1E70 ||
  v == 0x1E72 ||
  v == 0x1E74 ||
  v == 0x1E76

def uppercase_1E4C_1E76 (v : UInt32) : Bool :=
  if v < 0x1E62 then uppercase_1E4C_1E60 v else uppercase_1E62_1E76 v

def uppercase_1E22_1E76 (v : UInt32) : Bool :=
  if v < 0x1E4C then uppercase_1E22_1E4A v else uppercase_1E4C_1E76 v

def uppercase_050E_1E76 (v : UInt32) : Bool :=
  if v < 0x1E22 then uppercase_050E_1E20 v else uppercase_1E22_1E76 v

def uppercase_03F9_1E76 (v : UInt32) : Bool :=
  if v < 0x050E then uppercase_03F9_050C v else uppercase_050E_1E76 v

def uppercase_00C0_1E76 (v : UInt32) : Bool :=
  if v < 0x03F9 then uppercase_00C0_03F7 v else uppercase_03F9_1E76 v

def uppercase_1E78_1E8A (v : UInt32) : Bool :=
  v == 0x1E78 ||
  v == 0x1E7A ||
  v == 0x1E7C ||
  v == 0x1E7E ||
  v == 0x1E80 ||
  v == 0x1E82 ||
  v == 0x1E84 ||
  v == 0x1E86 ||
  v == 0x1E88 ||
  v == 0x1E8A

def uppercase_1E8C_1EA8 (v : UInt32) : Bool :=
  v == 0x1E8C ||
  v == 0x1E8E ||
  v == 0x1E90 ||
  v == 0x1E92 ||
  v == 0x1E94 ||
  v == 0x1E9E ||
  v == 0x1EA0 ||
  v == 0x1EA2 ||
  v == 0x1EA4 ||
  v == 0x1EA6 ||
  v == 0x1EA8

def uppercase_1E78_1EA8 (v : UInt32) : Bool :=
  if v < 0x1E8C then uppercase_1E78_1E8A v else uppercase_1E8C_1EA8 v

def uppercase_1EAA_1EBC (v : UInt32) : Bool :=
  v == 0x1EAA ||
  v == 0x1EAC ||
  v == 0x1EAE ||
  v == 0x1EB0 ||
  v == 0x1EB2 ||
  v == 0x1EB4 ||
  v == 0x1EB6 ||
  v == 0x1EB8 ||
  v == 0x1EBA ||
  v == 0x1EBC

def uppercase_1EBE_1ED2 (v : UInt32) : Bool :=
  v == 0x1EBE ||
  v == 0x1EC0 ||
  v == 0x1EC2 ||
  v == 0x1EC4 ||
  v == 0x1EC6 ||
  v == 0x1EC8 ||
  v == 0x1ECA ||
  v == 0x1ECC ||
  v == 0x1ECE ||
  v == 0x1ED0 ||
  v == 0x1ED2

def uppercase_1EAA_1ED2 (v : UInt32) : Bool :=
  if v < 0x1EBE then uppercase_1EAA_1EBC v else uppercase_1EBE_1ED2 v

def uppercase_1E78_1ED2 (v : UInt32) : Bool :=
  if v < 0x1EAA then uppercase_1E78_1EA8 v else uppercase_1EAA_1ED2 v

def uppercase_1ED4_1EE6 (v : UInt32) : Bool :=
  v == 0x1ED4 ||
  v == 0x1ED6 ||
  v == 0x1ED8 ||
  v == 0x1EDA ||
  v == 0x1EDC ||
  v == 0x1EDE ||
  v == 0x1EE0 ||
  v == 0x1EE2 ||
  v == 0x1EE4 ||
  v == 0x1EE6

def uppercase_1EE8_1EFC (v : UInt32) : Bool :=
  v == 0x1EE8 ||
  v == 0x1EEA ||
  v == 0x1EEC ||
  v == 0x1EEE ||
  v == 0x1EF0 ||
  v == 0x1EF2 ||
  v == 0x1EF4 ||
  v == 0x1EF6 ||
  v == 0x1EF8 ||
  v == 0x1EFA ||
  v == 0x1EFC

def uppercase_1ED4_1EFC (v : UInt32) : Bool :=
  if v < 0x1EE8 then uppercase_1ED4_1EE6 v else uppercase_1EE8_1EFC v

def uppercase_1EFE_1F5F (v : UInt32) : Bool :=
  v == 0x1EFE ||
  (0x1F08 ≤ v && v ≤ 0x1F0F) ||
  (0x1F18 ≤ v && v ≤ 0x1F1D) ||
  (0x1F28 ≤ v && v ≤ 0x1F2F) ||
  (0x1F38 ≤ v && v ≤ 0x1F3F) ||
  (0x1F48 ≤ v && v ≤ 0x1F4D) ||
  v == 0x1F59 ||
  v == 0x1F5B ||
  v == 0x1F5D ||
  v == 0x1F5F

def uppercase_1F68_2115 (v : UInt32) : Bool :=
  (0x1F68 ≤ v && v ≤ 0x1F6F) ||
  (0x1FB8 ≤ v && v ≤ 0x1FBB) ||
  (0x1FC8 ≤ v && v ≤ 0x1FCB) ||
  (0x1FD8 ≤ v && v ≤ 0x1FDB) ||
  (0x1FE8 ≤ v && v ≤ 0x1FEC) ||
  (0x1FF8 ≤ v && v ≤ 0x1FFB) ||
  v == 0x2102 ||
  v == 0x2107 ||
  (0x210B ≤ v && v ≤ 0x210D) ||
  (0x2110 ≤ v && v ≤ 0x2112) ||
  v == 0x2115

def uppercase_1EFE_2115 (v : UInt32) : Bool :=
  if v < 0x1F68 then uppercase_1EFE_1F5F v else uppercase_1F68_2115 v

def uppercase_1ED4_2115 (v : UInt32) : Bool :=
  if v < 0x1EFE then uppercase_1ED4_1EFC v else uppercase_1EFE_2115 v

def uppercase_1E78_2115 (v : UInt32) : Bool :=
  if v < 0x1ED4 then uppercase_1E78_1ED2 v else uppercase_1ED4_2115 v

def uppercase_2119_2183 (v : UInt32) : Bool :=
  (0x2119 ≤ v && v ≤ 0x211D) ||
  v == 0x2124 ||
  v == 0x2126 ||
  v == 0x2128 ||
  (0x212A ≤ v && v ≤ 0x212D) ||
  (0x2130 ≤ v && v ≤ 0x2133) ||
  (0x213E ≤ v && v ≤ 0x213F) ||
  v == 0x2145 ||
  (0x2160 ≤ v && v ≤ 0x216F) ||
  v == 0x2183

def uppercase_24B6_2C80 (v : UInt32) : Bool :=
  (0x24B6 ≤ v && v ≤ 0x24CF) ||
  (0x2C00 ≤ v && v ≤ 0x2C2F) ||
  v == 0x2C60 ||
  (0x2C62 ≤ v && v ≤ 0x2C64) ||
  v == 0x2C67 ||
  v == 0x2C69 ||
  v == 0x2C6B ||
  (0x2C6D ≤ v && v ≤ 0x2C70) ||
  v == 0x2C72 ||
  v == 0x2C75 ||
  (0x2C7E ≤ v && v ≤ 0x2C80)

def uppercase_2119_2C80 (v : UInt32) : Bool :=
  if v < 0x24B6 then uppercase_2119_2183 v else uppercase_24B6_2C80 v

def uppercase_2C82_2C94 (v : UInt32) : Bool :=
  v == 0x2C82 ||
  v == 0x2C84 ||
  v == 0x2C86 ||
  v == 0x2C88 ||
  v == 0x2C8A ||
  v == 0x2C8C ||
  v == 0x2C8E ||
  v == 0x2C90 ||
  v == 0x2C92 ||
  v == 0x2C94

def uppercase_2C96_2CAA (v : UInt32) : Bool :=
  v == 0x2C96 ||
  v == 0x2C98 ||
  v == 0x2C9A ||
  v == 0x2C9C ||
  v == 0x2C9E ||
  v == 0x2CA0 ||
  v == 0x2CA2 ||
  v == 0x2CA4 ||
  v == 0x2CA6 ||
  v == 0x2CA8 ||
  v == 0x2CAA

def uppercase_2C82_2CAA (v : UInt32) : Bool :=
  if v < 0x2C96 then uppercase_2C82_2C94 v else uppercase_2C96_2CAA v

def uppercase_2119_2CAA (v : UInt32) : Bool :=
  if v < 0x2C82 then uppercase_2119_2C80 v else uppercase_2C82_2CAA v

def uppercase_2CAC_2CBE (v : UInt32) : Bool :=
  v == 0x2CAC ||
  v == 0x2CAE ||
  v == 0x2CB0 ||
  v == 0x2CB2 ||
  v == 0x2CB4 ||
  v == 0x2CB6 ||
  v == 0x2CB8 ||
  v == 0x2CBA ||
  v == 0x2CBC ||
  v == 0x2CBE

def uppercase_2CC0_2CD4 (v : UInt32) : Bool :=
  v == 0x2CC0 ||
  v == 0x2CC2 ||
  v == 0x2CC4 ||
  v == 0x2CC6 ||
  v == 0x2CC8 ||
  v == 0x2CCA ||
  v == 0x2CCC ||
  v == 0x2CCE ||
  v == 0x2CD0 ||
  v == 0x2CD2 ||
  v == 0x2CD4

def uppercase_2CAC_2CD4 (v : UInt32) : Bool :=
  if v < 0x2CC0 then uppercase_2CAC_2CBE v else uppercase_2CC0_2CD4 v

def uppercase_2CD6_A640 (v : UInt32) : Bool :=
  v == 0x2CD6 ||
  v == 0x2CD8 ||
  v == 0x2CDA ||
  v == 0x2CDC ||
  v == 0x2CDE ||
  v == 0x2CE0 ||
  v == 0x2CE2 ||
  v == 0x2CEB ||
  v == 0x2CED ||
  v == 0x2CF2 ||
  v == 0xA640

def uppercase_A642_A656 (v : UInt32) : Bool :=
  v == 0xA642 ||
  v == 0xA644 ||
  v == 0xA646 ||
  v == 0xA648 ||
  v == 0xA64A ||
  v == 0xA64C ||
  v == 0xA64E ||
  v == 0xA650 ||
  v == 0xA652 ||
  v == 0xA654 ||
  v == 0xA656

def uppercase_2CD6_A656 (v : UInt32) : Bool :=
  if v < 0xA642 then uppercase_2CD6_A640 v else uppercase_A642_A656 v

def uppercase_2CAC_A656 (v : UInt32) : Bool :=
  if v < 0x2CD6 then uppercase_2CAC_2CD4 v else uppercase_2CD6_A656 v

def uppercase_2119_A656 (v : UInt32) : Bool :=
  if v < 0x2CAC then uppercase_2119_2CAA v else uppercase_2CAC_A656 v

def uppercase_1E78_A656 (v : UInt32) : Bool :=
  if v < 0x2119 then uppercase_1E78_2115 v else uppercase_2119_A656 v

def uppercase_A658_A66A (v : UInt32) : Bool :=
  v == 0xA658 ||
  v == 0xA65A ||
  v == 0xA65C ||
  v == 0xA65E ||
  v == 0xA660 ||
  v == 0xA662 ||
  v == 0xA664 ||
  v == 0xA666 ||
  v == 0xA668 ||
  v == 0xA66A

def uppercase_A66C_A692 (v : UInt32) : Bool :=
  v == 0xA66C ||
  v == 0xA680 ||
  v == 0xA682 ||
  v == 0xA684 ||
  v == 0xA686 ||
  v == 0xA688 ||
  v == 0xA68A ||
  v == 0xA68C ||
  v == 0xA68E ||
  v == 0xA690 ||
  v == 0xA692

def uppercase_A658_A692 (v : UInt32) : Bool :=
  if v < 0xA66C then uppercase_A658_A66A v else uppercase_A66C_A692 v

def uppercase_A694_A72C (v : UInt32) : Bool :=
  v == 0xA694 ||
  v == 0xA696 ||
  v == 0xA698 ||
  v == 0xA69A ||
  v == 0xA722 ||
  v == 0xA724 ||
  v == 0xA726 ||
  v == 0xA728 ||
  v == 0xA72A ||
  v == 0xA72C

def uppercase_A72E_A744 (v : UInt32) : Bool :=
  v == 0xA72E ||
  v == 0xA732 ||
  v == 0xA734 ||
  v == 0xA736 ||
  v == 0xA738 ||
  v == 0xA73A ||
  v == 0xA73C ||
  v == 0xA73E ||
  v == 0xA740 ||
  v == 0xA742 ||
  v == 0xA744

def uppercase_A694_A744 (v : UInt32) : Bool :=
  if v < 0xA72E then uppercase_A694_A72C v else uppercase_A72E_A744 v

def uppercase_A658_A744 (v : UInt32) : Bool :=
  if v < 0xA694 then uppercase_A658_A692 v else uppercase_A694_A744 v

def uppercase_A746_A758 (v : UInt32) : Bool :=
  v == 0xA746 ||
  v == 0xA748 ||
  v == 0xA74A ||
  v == 0xA74C ||
  v == 0xA74E ||
  v == 0xA750 ||
  v == 0xA752 ||
  v == 0xA754 ||
  v == 0xA756 ||
  v == 0xA758

def uppercase_A75A_A76E (v : UInt32) : Bool :=
  v == 0xA75A ||
  v == 0xA75C ||
  v == 0xA75E ||
  v == 0xA760 ||
  v == 0xA762 ||
  v == 0xA764 ||
  v == 0xA766 ||
  v == 0xA768 ||
  v == 0xA76A ||
  v == 0xA76C ||
  v == 0xA76E

def uppercase_A746_A76E (v : UInt32) : Bool :=
  if v < 0xA75A then uppercase_A746_A758 v else uppercase_A75A_A76E v

def uppercase_A779_A792 (v : UInt32) : Bool :=
  v == 0xA779 ||
  v == 0xA77B ||
  (0xA77D ≤ v && v ≤ 0xA77E) ||
  v == 0xA780 ||
  v == 0xA782 ||
  v == 0xA784 ||
  v == 0xA786 ||
  v == 0xA78B ||
  v == 0xA78D ||
  v == 0xA790 ||
  v == 0xA792

def uppercase_A796_A7AE (v : UInt32) : Bool :=
  v == 0xA796 ||
  v == 0xA798 ||
  v == 0xA79A ||
  v == 0xA79C ||
  v == 0xA79E ||
  v == 0xA7A0 ||
  v == 0xA7A2 ||
  v == 0xA7A4 ||
  v == 0xA7A6 ||
  v == 0xA7A8 ||
  (0xA7AA ≤ v && v ≤ 0xA7AE)

def uppercase_A779_A7AE (v : UInt32) : Bool :=
  if v < 0xA796 then uppercase_A779_A792 v else uppercase_A796_A7AE v

def uppercase_A746_A7AE (v : UInt32) : Bool :=
  if v < 0xA779 then uppercase_A746_A76E v else uppercase_A779_A7AE v

def uppercase_A658_A7AE (v : UInt32) : Bool :=
  if v < 0xA746 then uppercase_A658_A744 v else uppercase_A746_A7AE v

def uppercase_A7B0_A7C9 (v : UInt32) : Bool :=
  (0xA7B0 ≤ v && v ≤ 0xA7B4) ||
  v == 0xA7B6 ||
  v == 0xA7B8 ||
  v == 0xA7BA ||
  v == 0xA7BC ||
  v == 0xA7BE ||
  v == 0xA7C0 ||
  v == 0xA7C2 ||
  (0xA7C4 ≤ v && v ≤ 0xA7C7) ||
  v == 0xA7C9

def uppercase_A7CB_A7F5 (v : UInt32) : Bool :=
  (0xA7CB ≤ v && v ≤ 0xA7CC) ||
  v == 0xA7CE ||
  v == 0xA7D0 ||
  v == 0xA7D2 ||
  v == 0xA7D4 ||
  v == 0xA7D6 ||
  v == 0xA7D8 ||
  v == 0xA7DA ||
  (0xA7DC ≤ v && v ≤ 0xA7DD) ||
  v == 0xA7E2 ||
  v == 0xA7F5

def uppercase_A7B0_A7F5 (v : UInt32) : Bool :=
  if v < 0xA7CB then uppercase_A7B0_A7C9 v else uppercase_A7CB_A7F5 v

def uppercase_AB6C_10D65 (v : UInt32) : Bool :=
  (0xAB6C ≤ v && v ≤ 0xAB6D) ||
  (0xFF21 ≤ v && v ≤ 0xFF3A) ||
  (0x10400 ≤ v && v ≤ 0x10427) ||
  (0x104B0 ≤ v && v ≤ 0x104D3) ||
  (0x10570 ≤ v && v ≤ 0x1057A) ||
  (0x1057C ≤ v && v ≤ 0x1058A) ||
  (0x1058C ≤ v && v ≤ 0x10592) ||
  (0x10594 ≤ v && v ≤ 0x10595) ||
  (0x10C80 ≤ v && v ≤ 0x10CB2) ||
  (0x10D50 ≤ v && v ≤ 0x10D65)

def uppercase_118A0_1D4AC (v : UInt32) : Bool :=
  (0x118A0 ≤ v && v ≤ 0x118BF) ||
  (0x16E40 ≤ v && v ≤ 0x16E5F) ||
  (0x16EA0 ≤ v && v ≤ 0x16EB8) ||
  (0x1D400 ≤ v && v ≤ 0x1D419) ||
  (0x1D434 ≤ v && v ≤ 0x1D44D) ||
  (0x1D468 ≤ v && v ≤ 0x1D481) ||
  v == 0x1D49C ||
  (0x1D49E ≤ v && v ≤ 0x1D49F) ||
  v == 0x1D4A2 ||
  (0x1D4A5 ≤ v && v ≤ 0x1D4A6) ||
  (0x1D4A9 ≤ v && v ≤ 0x1D4AC)

def uppercase_AB6C_1D4AC (v : UInt32) : Bool :=
  if v < 0x118A0 then uppercase_AB6C_10D65 v else uppercase_118A0_1D4AC v

def uppercase_A7B0_1D4AC (v : UInt32) : Bool :=
  if v < 0xAB6C then uppercase_A7B0_A7F5 v else uppercase_AB6C_1D4AC v

def uppercase_1D4AE_1D546 (v : UInt32) : Bool :=
  (0x1D4AE ≤ v && v ≤ 0x1D4B5) ||
  (0x1D4D0 ≤ v && v ≤ 0x1D4E9) ||
  (0x1D504 ≤ v && v ≤ 0x1D505) ||
  (0x1D507 ≤ v && v ≤ 0x1D50A) ||
  (0x1D50D ≤ v && v ≤ 0x1D514) ||
  (0x1D516 ≤ v && v ≤ 0x1D51C) ||
  (0x1D538 ≤ v && v ≤ 0x1D539) ||
  (0x1D53B ≤ v && v ≤ 0x1D53E) ||
  (0x1D540 ≤ v && v ≤ 0x1D544) ||
  v == 0x1D546

def uppercase_1D54A_1D76E (v : UInt32) : Bool :=
  (0x1D54A ≤ v && v ≤ 0x1D550) ||
  (0x1D56C ≤ v && v ≤ 0x1D585) ||
  (0x1D5A0 ≤ v && v ≤ 0x1D5B9) ||
  (0x1D5D4 ≤ v && v ≤ 0x1D5ED) ||
  (0x1D608 ≤ v && v ≤ 0x1D621) ||
  (0x1D63C ≤ v && v ≤ 0x1D655) ||
  (0x1D670 ≤ v && v ≤ 0x1D689) ||
  (0x1D6A8 ≤ v && v ≤ 0x1D6C0) ||
  (0x1D6E2 ≤ v && v ≤ 0x1D6FA) ||
  (0x1D71C ≤ v && v ≤ 0x1D734) ||
  (0x1D756 ≤ v && v ≤ 0x1D76E)

def uppercase_1D4AE_1D76E (v : UInt32) : Bool :=
  if v < 0x1D54A then uppercase_1D4AE_1D546 v else uppercase_1D54A_1D76E v

def uppercase_1D790_1DF6E (v : UInt32) : Bool :=
  (0x1D790 ≤ v && v ≤ 0x1D7A8) ||
  v == 0x1D7CA ||
  v == 0x1DF40 ||
  v == 0x1DF48 ||
  v == 0x1DF4A ||
  v == 0x1DF4D ||
  v == 0x1DF51 ||
  v == 0x1DF68 ||
  v == 0x1DF6A ||
  v == 0x1DF6C ||
  v == 0x1DF6E

def uppercase_1DF72_1F189 (v : UInt32) : Bool :=
  v == 0x1DF72 ||
  v == 0x1DF74 ||
  v == 0x1DF76 ||
  v == 0x1DF78 ||
  v == 0x1DF7A ||
  v == 0x1DF7C ||
  v == 0x1DF7E ||
  (0x1E900 ≤ v && v ≤ 0x1E921) ||
  (0x1F130 ≤ v && v ≤ 0x1F149) ||
  (0x1F150 ≤ v && v ≤ 0x1F169) ||
  (0x1F170 ≤ v && v ≤ 0x1F189)

def uppercase_1D790_1F189 (v : UInt32) : Bool :=
  if v < 0x1DF72 then uppercase_1D790_1DF6E v else uppercase_1DF72_1F189 v

def uppercase_1D4AE_1F189 (v : UInt32) : Bool :=
  if v < 0x1D790 then uppercase_1D4AE_1D76E v else uppercase_1D790_1F189 v

def uppercase_A7B0_1F189 (v : UInt32) : Bool :=
  if v < 0x1D4AE then uppercase_A7B0_1D4AC v else uppercase_1D4AE_1F189 v

def uppercase_A658_1F189 (v : UInt32) : Bool :=
  if v < 0xA7B0 then uppercase_A658_A7AE v else uppercase_A7B0_1F189 v

def uppercase_1E78_1F189 (v : UInt32) : Bool :=
  if v < 0xA658 then uppercase_1E78_A656 v else uppercase_A658_1F189 v

def uppercase_00C0_1F189 (v : UInt32) : Bool :=
  if v < 0x1E78 then uppercase_00C0_1E76 v else uppercase_1E78_1F189 v

/-- Checks whether a character has the Unicode `Uppercase` property. -/
public def isUnicodeUpper (c : Char) : Bool :=
  if c.val < 0x80 then c.isUpper else uppercase_00C0_1F189 c.val
