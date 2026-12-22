/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

/-!
The canonical compositions of a letter with one combining diacritical mark.

`scripts/unicode-compose.lean` generates this file from `UnicodeData.txt` and
`DerivedNormalizationProps-18.0.0.txt`.
-/

namespace Verso.Stem.Unicode

-- The functions below form binary search trees over the starters that compose with each mark
-- of the Combining Diacritical Marks block, U+0300 to U+036F.

def compose_0300_0041_0065 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C0' else
  if v == 0x0045 then some '\u00C8' else
  if v == 0x0049 then some '\u00CC' else
  if v == 0x004E then some '\u01F8' else
  if v == 0x004F then some '\u00D2' else
  if v == 0x0055 then some '\u00D9' else
  if v == 0x0057 then some '\u1E80' else
  if v == 0x0059 then some '\u1EF2' else
  if v == 0x0061 then some '\u00E0' else
  if v == 0x0065 then some '\u00E8' else
  none

def compose_0300_0069_00DC (v : UInt32) : Option Char :=
  if v == 0x0069 then some '\u00EC' else
  if v == 0x006E then some '\u01F9' else
  if v == 0x006F then some '\u00F2' else
  if v == 0x0075 then some '\u00F9' else
  if v == 0x0077 then some '\u1E81' else
  if v == 0x0079 then some '\u1EF3' else
  if v == 0x00A8 then some '\u1FED' else
  if v == 0x00C2 then some '\u1EA6' else
  if v == 0x00CA then some '\u1EC0' else
  if v == 0x00D4 then some '\u1ED2' else
  if v == 0x00DC then some '\u01DB' else
  none

def compose_0300_0041_00DC (v : UInt32) : Option Char :=
  if v < 0x0069 then compose_0300_0041_0065 v else compose_0300_0069_00DC v

def compose_0300_00E2_014D (v : UInt32) : Option Char :=
  if v == 0x00E2 then some '\u1EA7' else
  if v == 0x00EA then some '\u1EC1' else
  if v == 0x00F4 then some '\u1ED3' else
  if v == 0x00FC then some '\u01DC' else
  if v == 0x0102 then some '\u1EB0' else
  if v == 0x0103 then some '\u1EB1' else
  if v == 0x0112 then some '\u1E14' else
  if v == 0x0113 then some '\u1E15' else
  if v == 0x014C then some '\u1E50' else
  if v == 0x014D then some '\u1E51' else
  none

def compose_0300_01A0_03A9 (v : UInt32) : Option Char :=
  if v == 0x01A0 then some '\u1EDC' else
  if v == 0x01A1 then some '\u1EDD' else
  if v == 0x01AF then some '\u1EEA' else
  if v == 0x01B0 then some '\u1EEB' else
  if v == 0x0391 then some '\u1FBA' else
  if v == 0x0395 then some '\u1FC8' else
  if v == 0x0397 then some '\u1FCA' else
  if v == 0x0399 then some '\u1FDA' else
  if v == 0x039F then some '\u1FF8' else
  if v == 0x03A5 then some '\u1FEA' else
  if v == 0x03A9 then some '\u1FFA' else
  none

def compose_0300_00E2_03A9 (v : UInt32) : Option Char :=
  if v < 0x01A0 then compose_0300_00E2_014D v else compose_0300_01A0_03A9 v

def compose_0300_0041_03A9 (v : UInt32) : Option Char :=
  if v < 0x00E2 then compose_0300_0041_00DC v else compose_0300_00E2_03A9 v

def compose_0300_03B1_0415 (v : UInt32) : Option Char :=
  if v == 0x03B1 then some '\u1F70' else
  if v == 0x03B5 then some '\u1F72' else
  if v == 0x03B7 then some '\u1F74' else
  if v == 0x03B9 then some '\u1F76' else
  if v == 0x03BF then some '\u1F78' else
  if v == 0x03C5 then some '\u1F7A' else
  if v == 0x03C9 then some '\u1F7C' else
  if v == 0x03CA then some '\u1FD2' else
  if v == 0x03CB then some '\u1FE2' else
  if v == 0x0415 then some '\u0400' else
  none

def compose_0300_0418_1F19 (v : UInt32) : Option Char :=
  if v == 0x0418 then some '\u040D' else
  if v == 0x0435 then some '\u0450' else
  if v == 0x0438 then some '\u045D' else
  if v == 0x1F00 then some '\u1F02' else
  if v == 0x1F01 then some '\u1F03' else
  if v == 0x1F08 then some '\u1F0A' else
  if v == 0x1F09 then some '\u1F0B' else
  if v == 0x1F10 then some '\u1F12' else
  if v == 0x1F11 then some '\u1F13' else
  if v == 0x1F18 then some '\u1F1A' else
  if v == 0x1F19 then some '\u1F1B' else
  none

def compose_0300_03B1_1F19 (v : UInt32) : Option Char :=
  if v < 0x0418 then compose_0300_03B1_0415 v else compose_0300_0418_1F19 v

def compose_0300_1F20_1F41 (v : UInt32) : Option Char :=
  if v == 0x1F20 then some '\u1F22' else
  if v == 0x1F21 then some '\u1F23' else
  if v == 0x1F28 then some '\u1F2A' else
  if v == 0x1F29 then some '\u1F2B' else
  if v == 0x1F30 then some '\u1F32' else
  if v == 0x1F31 then some '\u1F33' else
  if v == 0x1F38 then some '\u1F3A' else
  if v == 0x1F39 then some '\u1F3B' else
  if v == 0x1F40 then some '\u1F42' else
  if v == 0x1F41 then some '\u1F43' else
  none

def compose_0300_1F48_1FFE (v : UInt32) : Option Char :=
  if v == 0x1F48 then some '\u1F4A' else
  if v == 0x1F49 then some '\u1F4B' else
  if v == 0x1F50 then some '\u1F52' else
  if v == 0x1F51 then some '\u1F53' else
  if v == 0x1F59 then some '\u1F5B' else
  if v == 0x1F60 then some '\u1F62' else
  if v == 0x1F61 then some '\u1F63' else
  if v == 0x1F68 then some '\u1F6A' else
  if v == 0x1F69 then some '\u1F6B' else
  if v == 0x1FBF then some '\u1FCD' else
  if v == 0x1FFE then some '\u1FDD' else
  none

def compose_0300_1F20_1FFE (v : UInt32) : Option Char :=
  if v < 0x1F48 then compose_0300_1F20_1F41 v else compose_0300_1F48_1FFE v

def compose_0300_03B1_1FFE (v : UInt32) : Option Char :=
  if v < 0x1F20 then compose_0300_03B1_1F19 v else compose_0300_1F20_1FFE v

def compose_0300_0041_1FFE (v : UInt32) : Option Char :=
  if v < 0x03B1 then compose_0300_0041_03A9 v else compose_0300_03B1_1FFE v

def compose_0301_0041_0055 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C1' else
  if v == 0x0043 then some '\u0106' else
  if v == 0x0045 then some '\u00C9' else
  if v == 0x0047 then some '\u01F4' else
  if v == 0x0049 then some '\u00CD' else
  if v == 0x004B then some '\u1E30' else
  if v == 0x004C then some '\u0139' else
  if v == 0x004D then some '\u1E3E' else
  if v == 0x004E then some '\u0143' else
  if v == 0x004F then some '\u00D3' else
  if v == 0x0050 then some '\u1E54' else
  if v == 0x0052 then some '\u0154' else
  if v == 0x0053 then some '\u015A' else
  if v == 0x0055 then some '\u00DA' else
  none

def compose_0301_0057_0072 (v : UInt32) : Option Char :=
  if v == 0x0057 then some '\u1E82' else
  if v == 0x0059 then some '\u00DD' else
  if v == 0x005A then some '\u0179' else
  if v == 0x0061 then some '\u00E1' else
  if v == 0x0063 then some '\u0107' else
  if v == 0x0065 then some '\u00E9' else
  if v == 0x0067 then some '\u01F5' else
  if v == 0x0069 then some '\u00ED' else
  if v == 0x006B then some '\u1E31' else
  if v == 0x006C then some '\u013A' else
  if v == 0x006D then some '\u1E3F' else
  if v == 0x006E then some '\u0144' else
  if v == 0x006F then some '\u00F3' else
  if v == 0x0070 then some '\u1E55' else
  if v == 0x0072 then some '\u0155' else
  none

def compose_0301_0041_0072 (v : UInt32) : Option Char :=
  if v < 0x0057 then compose_0301_0041_0055 v else compose_0301_0057_0072 v

def compose_0301_0073_00D5 (v : UInt32) : Option Char :=
  if v == 0x0073 then some '\u015B' else
  if v == 0x0075 then some '\u00FA' else
  if v == 0x0077 then some '\u1E83' else
  if v == 0x0079 then some '\u00FD' else
  if v == 0x007A then some '\u017A' else
  if v == 0x00A8 then some '\u0385' else
  if v == 0x00C2 then some '\u1EA4' else
  if v == 0x00C5 then some '\u01FA' else
  if v == 0x00C6 then some '\u01FC' else
  if v == 0x00C7 then some '\u1E08' else
  if v == 0x00CA then some '\u1EBE' else
  if v == 0x00CF then some '\u1E2E' else
  if v == 0x00D4 then some '\u1ED0' else
  if v == 0x00D5 then some '\u1E4C' else
  none

def compose_0301_00D8_0112 (v : UInt32) : Option Char :=
  if v == 0x00D8 then some '\u01FE' else
  if v == 0x00DC then some '\u01D7' else
  if v == 0x00E2 then some '\u1EA5' else
  if v == 0x00E5 then some '\u01FB' else
  if v == 0x00E6 then some '\u01FD' else
  if v == 0x00E7 then some '\u1E09' else
  if v == 0x00EA then some '\u1EBF' else
  if v == 0x00EF then some '\u1E2F' else
  if v == 0x00F4 then some '\u1ED1' else
  if v == 0x00F5 then some '\u1E4D' else
  if v == 0x00F8 then some '\u01FF' else
  if v == 0x00FC then some '\u01D8' else
  if v == 0x0102 then some '\u1EAE' else
  if v == 0x0103 then some '\u1EAF' else
  if v == 0x0112 then some '\u1E16' else
  none

def compose_0301_0073_0112 (v : UInt32) : Option Char :=
  if v < 0x00D8 then compose_0301_0073_00D5 v else compose_0301_00D8_0112 v

def compose_0301_0041_0112 (v : UInt32) : Option Char :=
  if v < 0x0073 then compose_0301_0041_0072 v else compose_0301_0073_0112 v

def compose_0301_0113_039F (v : UInt32) : Option Char :=
  if v == 0x0113 then some '\u1E17' else
  if v == 0x014C then some '\u1E52' else
  if v == 0x014D then some '\u1E53' else
  if v == 0x0168 then some '\u1E78' else
  if v == 0x0169 then some '\u1E79' else
  if v == 0x01A0 then some '\u1EDA' else
  if v == 0x01A1 then some '\u1EDB' else
  if v == 0x01AF then some '\u1EE8' else
  if v == 0x01B0 then some '\u1EE9' else
  if v == 0x0391 then some '\u0386' else
  if v == 0x0395 then some '\u0388' else
  if v == 0x0397 then some '\u0389' else
  if v == 0x0399 then some '\u038A' else
  if v == 0x039F then some '\u038C' else
  none

def compose_0301_03A5_0433 (v : UInt32) : Option Char :=
  if v == 0x03A5 then some '\u038E' else
  if v == 0x03A9 then some '\u038F' else
  if v == 0x03B1 then some '\u03AC' else
  if v == 0x03B5 then some '\u03AD' else
  if v == 0x03B7 then some '\u03AE' else
  if v == 0x03B9 then some '\u03AF' else
  if v == 0x03BF then some '\u03CC' else
  if v == 0x03C5 then some '\u03CD' else
  if v == 0x03C9 then some '\u03CE' else
  if v == 0x03CA then some '\u0390' else
  if v == 0x03CB then some '\u03B0' else
  if v == 0x03D2 then some '\u03D3' else
  if v == 0x0413 then some '\u0403' else
  if v == 0x041A then some '\u040C' else
  if v == 0x0433 then some '\u0453' else
  none

def compose_0301_0113_0433 (v : UInt32) : Option Char :=
  if v < 0x03A5 then compose_0301_0113_039F v else compose_0301_03A5_0433 v

def compose_0301_043A_1F31 (v : UInt32) : Option Char :=
  if v == 0x043A then some '\u045C' else
  if v == 0x1F00 then some '\u1F04' else
  if v == 0x1F01 then some '\u1F05' else
  if v == 0x1F08 then some '\u1F0C' else
  if v == 0x1F09 then some '\u1F0D' else
  if v == 0x1F10 then some '\u1F14' else
  if v == 0x1F11 then some '\u1F15' else
  if v == 0x1F18 then some '\u1F1C' else
  if v == 0x1F19 then some '\u1F1D' else
  if v == 0x1F20 then some '\u1F24' else
  if v == 0x1F21 then some '\u1F25' else
  if v == 0x1F28 then some '\u1F2C' else
  if v == 0x1F29 then some '\u1F2D' else
  if v == 0x1F30 then some '\u1F34' else
  if v == 0x1F31 then some '\u1F35' else
  none

def compose_0301_1F38_1FFE (v : UInt32) : Option Char :=
  if v == 0x1F38 then some '\u1F3C' else
  if v == 0x1F39 then some '\u1F3D' else
  if v == 0x1F40 then some '\u1F44' else
  if v == 0x1F41 then some '\u1F45' else
  if v == 0x1F48 then some '\u1F4C' else
  if v == 0x1F49 then some '\u1F4D' else
  if v == 0x1F50 then some '\u1F54' else
  if v == 0x1F51 then some '\u1F55' else
  if v == 0x1F59 then some '\u1F5D' else
  if v == 0x1F60 then some '\u1F64' else
  if v == 0x1F61 then some '\u1F65' else
  if v == 0x1F68 then some '\u1F6C' else
  if v == 0x1F69 then some '\u1F6D' else
  if v == 0x1FBF then some '\u1FCE' else
  if v == 0x1FFE then some '\u1FDE' else
  none

def compose_0301_043A_1FFE (v : UInt32) : Option Char :=
  if v < 0x1F38 then compose_0301_043A_1F31 v else compose_0301_1F38_1FFE v

def compose_0301_0113_1FFE (v : UInt32) : Option Char :=
  if v < 0x043A then compose_0301_0113_0433 v else compose_0301_043A_1FFE v

def compose_0301_0041_1FFE (v : UInt32) : Option Char :=
  if v < 0x0113 then compose_0301_0041_0112 v else compose_0301_0113_1FFE v

def compose_0302_0041_0065 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C2' else
  if v == 0x0043 then some '\u0108' else
  if v == 0x0045 then some '\u00CA' else
  if v == 0x0047 then some '\u011C' else
  if v == 0x0048 then some '\u0124' else
  if v == 0x0049 then some '\u00CE' else
  if v == 0x004A then some '\u0134' else
  if v == 0x004F then some '\u00D4' else
  if v == 0x0053 then some '\u015C' else
  if v == 0x0055 then some '\u00DB' else
  if v == 0x0057 then some '\u0174' else
  if v == 0x0059 then some '\u0176' else
  if v == 0x005A then some '\u1E90' else
  if v == 0x0061 then some '\u00E2' else
  if v == 0x0063 then some '\u0109' else
  if v == 0x0065 then some '\u00EA' else
  none

def compose_0302_0067_1ECD (v : UInt32) : Option Char :=
  if v == 0x0067 then some '\u011D' else
  if v == 0x0068 then some '\u0125' else
  if v == 0x0069 then some '\u00EE' else
  if v == 0x006A then some '\u0135' else
  if v == 0x006F then some '\u00F4' else
  if v == 0x0073 then some '\u015D' else
  if v == 0x0075 then some '\u00FB' else
  if v == 0x0077 then some '\u0175' else
  if v == 0x0079 then some '\u0177' else
  if v == 0x007A then some '\u1E91' else
  if v == 0x1EA0 then some '\u1EAC' else
  if v == 0x1EA1 then some '\u1EAD' else
  if v == 0x1EB8 then some '\u1EC6' else
  if v == 0x1EB9 then some '\u1EC7' else
  if v == 0x1ECC then some '\u1ED8' else
  if v == 0x1ECD then some '\u1ED9' else
  none

def compose_0302_0041_1ECD (v : UInt32) : Option Char :=
  if v < 0x0067 then compose_0302_0041_0065 v else compose_0302_0067_1ECD v

def compose_0303_0041_0075 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C3' else
  if v == 0x0045 then some '\u1EBC' else
  if v == 0x0049 then some '\u0128' else
  if v == 0x004E then some '\u00D1' else
  if v == 0x004F then some '\u00D5' else
  if v == 0x0055 then some '\u0168' else
  if v == 0x0056 then some '\u1E7C' else
  if v == 0x0059 then some '\u1EF8' else
  if v == 0x0061 then some '\u00E3' else
  if v == 0x0065 then some '\u1EBD' else
  if v == 0x0069 then some '\u0129' else
  if v == 0x006E then some '\u00F1' else
  if v == 0x006F then some '\u00F5' else
  if v == 0x0075 then some '\u0169' else
  none

def compose_0303_0076_01B0 (v : UInt32) : Option Char :=
  if v == 0x0076 then some '\u1E7D' else
  if v == 0x0079 then some '\u1EF9' else
  if v == 0x00C2 then some '\u1EAA' else
  if v == 0x00CA then some '\u1EC4' else
  if v == 0x00D4 then some '\u1ED6' else
  if v == 0x00E2 then some '\u1EAB' else
  if v == 0x00EA then some '\u1EC5' else
  if v == 0x00F4 then some '\u1ED7' else
  if v == 0x0102 then some '\u1EB4' else
  if v == 0x0103 then some '\u1EB5' else
  if v == 0x01A0 then some '\u1EE0' else
  if v == 0x01A1 then some '\u1EE1' else
  if v == 0x01AF then some '\u1EEE' else
  if v == 0x01B0 then some '\u1EEF' else
  none

def compose_0303_0041_01B0 (v : UInt32) : Option Char :=
  if v < 0x0076 then compose_0303_0041_0075 v else compose_0303_0076_01B0 v

def compose_0304_0041_0069 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0100' else
  if v == 0x0045 then some '\u0112' else
  if v == 0x0047 then some '\u1E20' else
  if v == 0x0049 then some '\u012A' else
  if v == 0x004F then some '\u014C' else
  if v == 0x0055 then some '\u016A' else
  if v == 0x0059 then some '\u0232' else
  if v == 0x0061 then some '\u0101' else
  if v == 0x0065 then some '\u0113' else
  if v == 0x0067 then some '\u1E21' else
  if v == 0x0069 then some '\u012B' else
  none

def compose_0304_006F_00F5 (v : UInt32) : Option Char :=
  if v == 0x006F then some '\u014D' else
  if v == 0x0075 then some '\u016B' else
  if v == 0x0079 then some '\u0233' else
  if v == 0x00C4 then some '\u01DE' else
  if v == 0x00C6 then some '\u01E2' else
  if v == 0x00D5 then some '\u022C' else
  if v == 0x00D6 then some '\u022A' else
  if v == 0x00DC then some '\u01D5' else
  if v == 0x00E4 then some '\u01DF' else
  if v == 0x00E6 then some '\u01E3' else
  if v == 0x00F5 then some '\u022D' else
  none

def compose_0304_0041_00F5 (v : UInt32) : Option Char :=
  if v < 0x006F then compose_0304_0041_0069 v else compose_0304_006F_00F5 v

def compose_0304_00F6_03A5 (v : UInt32) : Option Char :=
  if v == 0x00F6 then some '\u022B' else
  if v == 0x00FC then some '\u01D6' else
  if v == 0x01EA then some '\u01EC' else
  if v == 0x01EB then some '\u01ED' else
  if v == 0x0226 then some '\u01E0' else
  if v == 0x0227 then some '\u01E1' else
  if v == 0x022E then some '\u0230' else
  if v == 0x022F then some '\u0231' else
  if v == 0x0391 then some '\u1FB9' else
  if v == 0x0399 then some '\u1FD9' else
  if v == 0x03A5 then some '\u1FE9' else
  none

def compose_0304_03B1_1E5B (v : UInt32) : Option Char :=
  if v == 0x03B1 then some '\u1FB1' else
  if v == 0x03B9 then some '\u1FD1' else
  if v == 0x03C5 then some '\u1FE1' else
  if v == 0x0418 then some '\u04E2' else
  if v == 0x0423 then some '\u04EE' else
  if v == 0x0438 then some '\u04E3' else
  if v == 0x0443 then some '\u04EF' else
  if v == 0x1E36 then some '\u1E38' else
  if v == 0x1E37 then some '\u1E39' else
  if v == 0x1E5A then some '\u1E5C' else
  if v == 0x1E5B then some '\u1E5D' else
  none

def compose_0304_00F6_1E5B (v : UInt32) : Option Char :=
  if v < 0x03B1 then compose_0304_00F6_03A5 v else compose_0304_03B1_1E5B v

def compose_0304_0041_1E5B (v : UInt32) : Option Char :=
  if v < 0x00F6 then compose_0304_0041_00F5 v else compose_0304_00F6_1E5B v

def compose_0306_0041_0399 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0102' else
  if v == 0x0045 then some '\u0114' else
  if v == 0x0047 then some '\u011E' else
  if v == 0x0049 then some '\u012C' else
  if v == 0x004F then some '\u014E' else
  if v == 0x0055 then some '\u016C' else
  if v == 0x0061 then some '\u0103' else
  if v == 0x0065 then some '\u0115' else
  if v == 0x0067 then some '\u011F' else
  if v == 0x0069 then some '\u012D' else
  if v == 0x006F then some '\u014F' else
  if v == 0x0075 then some '\u016D' else
  if v == 0x0228 then some '\u1E1C' else
  if v == 0x0229 then some '\u1E1D' else
  if v == 0x0391 then some '\u1FB8' else
  if v == 0x0399 then some '\u1FD8' else
  none

def compose_0306_03A5_1EA1 (v : UInt32) : Option Char :=
  if v == 0x03A5 then some '\u1FE8' else
  if v == 0x03B1 then some '\u1FB0' else
  if v == 0x03B9 then some '\u1FD0' else
  if v == 0x03C5 then some '\u1FE0' else
  if v == 0x0410 then some '\u04D0' else
  if v == 0x0415 then some '\u04D6' else
  if v == 0x0416 then some '\u04C1' else
  if v == 0x0418 then some '\u0419' else
  if v == 0x0423 then some '\u040E' else
  if v == 0x0430 then some '\u04D1' else
  if v == 0x0435 then some '\u04D7' else
  if v == 0x0436 then some '\u04C2' else
  if v == 0x0438 then some '\u0439' else
  if v == 0x0443 then some '\u045E' else
  if v == 0x1EA0 then some '\u1EB6' else
  if v == 0x1EA1 then some '\u1EB7' else
  none

def compose_0306_0041_1EA1 (v : UInt32) : Option Char :=
  if v < 0x03A5 then compose_0306_0041_0399 v else compose_0306_03A5_1EA1 v

def compose_0307_0041_004F (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0226' else
  if v == 0x0042 then some '\u1E02' else
  if v == 0x0043 then some '\u010A' else
  if v == 0x0044 then some '\u1E0A' else
  if v == 0x0045 then some '\u0116' else
  if v == 0x0046 then some '\u1E1E' else
  if v == 0x0047 then some '\u0120' else
  if v == 0x0048 then some '\u1E22' else
  if v == 0x0049 then some '\u0130' else
  if v == 0x004D then some '\u1E40' else
  if v == 0x004E then some '\u1E44' else
  if v == 0x004F then some '\u022E' else
  none

def compose_0307_0050_0064 (v : UInt32) : Option Char :=
  if v == 0x0050 then some '\u1E56' else
  if v == 0x0052 then some '\u1E58' else
  if v == 0x0053 then some '\u1E60' else
  if v == 0x0054 then some '\u1E6A' else
  if v == 0x0057 then some '\u1E86' else
  if v == 0x0058 then some '\u1E8A' else
  if v == 0x0059 then some '\u1E8E' else
  if v == 0x005A then some '\u017B' else
  if v == 0x0061 then some '\u0227' else
  if v == 0x0062 then some '\u1E03' else
  if v == 0x0063 then some '\u010B' else
  if v == 0x0064 then some '\u1E0B' else
  none

def compose_0307_0041_0064 (v : UInt32) : Option Char :=
  if v < 0x0050 then compose_0307_0041_004F v else compose_0307_0050_0064 v

def compose_0307_0065_0077 (v : UInt32) : Option Char :=
  if v == 0x0065 then some '\u0117' else
  if v == 0x0066 then some '\u1E1F' else
  if v == 0x0067 then some '\u0121' else
  if v == 0x0068 then some '\u1E23' else
  if v == 0x006D then some '\u1E41' else
  if v == 0x006E then some '\u1E45' else
  if v == 0x006F then some '\u022F' else
  if v == 0x0070 then some '\u1E57' else
  if v == 0x0072 then some '\u1E59' else
  if v == 0x0073 then some '\u1E61' else
  if v == 0x0074 then some '\u1E6B' else
  if v == 0x0077 then some '\u1E87' else
  none

def compose_0307_0078_105DA (v : UInt32) : Option Char :=
  if v == 0x0078 then some '\u1E8B' else
  if v == 0x0079 then some '\u1E8F' else
  if v == 0x007A then some '\u017C' else
  if v == 0x015A then some '\u1E64' else
  if v == 0x015B then some '\u1E65' else
  if v == 0x0160 then some '\u1E66' else
  if v == 0x0161 then some '\u1E67' else
  if v == 0x017F then some '\u1E9B' else
  if v == 0x1E62 then some '\u1E68' else
  if v == 0x1E63 then some '\u1E69' else
  if v == 0x105D2 then some '𐗉' else
  if v == 0x105DA then some '𐗤' else
  none

def compose_0307_0065_105DA (v : UInt32) : Option Char :=
  if v < 0x0078 then compose_0307_0065_0077 v else compose_0307_0078_105DA v

def compose_0307_0041_105DA (v : UInt32) : Option Char :=
  if v < 0x0065 then compose_0307_0041_0064 v else compose_0307_0065_105DA v

def compose_0308_0041_0069 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C4' else
  if v == 0x0045 then some '\u00CB' else
  if v == 0x0048 then some '\u1E26' else
  if v == 0x0049 then some '\u00CF' else
  if v == 0x004F then some '\u00D6' else
  if v == 0x0055 then some '\u00DC' else
  if v == 0x0057 then some '\u1E84' else
  if v == 0x0058 then some '\u1E8C' else
  if v == 0x0059 then some '\u0178' else
  if v == 0x0061 then some '\u00E4' else
  if v == 0x0065 then some '\u00EB' else
  if v == 0x0068 then some '\u1E27' else
  if v == 0x0069 then some '\u00EF' else
  none

def compose_0308_006F_03C5 (v : UInt32) : Option Char :=
  if v == 0x006F then some '\u00F6' else
  if v == 0x0074 then some '\u1E97' else
  if v == 0x0075 then some '\u00FC' else
  if v == 0x0077 then some '\u1E85' else
  if v == 0x0078 then some '\u1E8D' else
  if v == 0x0079 then some '\u00FF' else
  if v == 0x00D5 then some '\u1E4E' else
  if v == 0x00F5 then some '\u1E4F' else
  if v == 0x016A then some '\u1E7A' else
  if v == 0x016B then some '\u1E7B' else
  if v == 0x0399 then some '\u03AA' else
  if v == 0x03A5 then some '\u03AB' else
  if v == 0x03B9 then some '\u03CA' else
  if v == 0x03C5 then some '\u03CB' else
  none

def compose_0308_0041_03C5 (v : UInt32) : Option Char :=
  if v < 0x006F then compose_0308_0041_0069 v else compose_0308_006F_03C5 v

def compose_0308_03D2_0430 (v : UInt32) : Option Char :=
  if v == 0x03D2 then some '\u03D4' else
  if v == 0x0406 then some '\u0407' else
  if v == 0x0410 then some '\u04D2' else
  if v == 0x0415 then some '\u0401' else
  if v == 0x0416 then some '\u04DC' else
  if v == 0x0417 then some '\u04DE' else
  if v == 0x0418 then some '\u04E4' else
  if v == 0x041E then some '\u04E6' else
  if v == 0x0423 then some '\u04F0' else
  if v == 0x0427 then some '\u04F4' else
  if v == 0x042B then some '\u04F8' else
  if v == 0x042D then some '\u04EC' else
  if v == 0x0430 then some '\u04D3' else
  none

def compose_0308_0435_04E9 (v : UInt32) : Option Char :=
  if v == 0x0435 then some '\u0451' else
  if v == 0x0436 then some '\u04DD' else
  if v == 0x0437 then some '\u04DF' else
  if v == 0x0438 then some '\u04E5' else
  if v == 0x043E then some '\u04E7' else
  if v == 0x0443 then some '\u04F1' else
  if v == 0x0447 then some '\u04F5' else
  if v == 0x044B then some '\u04F9' else
  if v == 0x044D then some '\u04ED' else
  if v == 0x0456 then some '\u0457' else
  if v == 0x04D8 then some '\u04DA' else
  if v == 0x04D9 then some '\u04DB' else
  if v == 0x04E8 then some '\u04EA' else
  if v == 0x04E9 then some '\u04EB' else
  none

def compose_0308_03D2_04E9 (v : UInt32) : Option Char :=
  if v < 0x0435 then compose_0308_03D2_0430 v else compose_0308_0435_04E9 v

def compose_0308_0041_04E9 (v : UInt32) : Option Char :=
  if v < 0x03D2 then compose_0308_0041_03C5 v else compose_0308_03D2_04E9 v

def compose_0309_0041_0079 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u1EA2' else
  if v == 0x0045 then some '\u1EBA' else
  if v == 0x0049 then some '\u1EC8' else
  if v == 0x004F then some '\u1ECE' else
  if v == 0x0055 then some '\u1EE6' else
  if v == 0x0059 then some '\u1EF6' else
  if v == 0x0061 then some '\u1EA3' else
  if v == 0x0065 then some '\u1EBB' else
  if v == 0x0069 then some '\u1EC9' else
  if v == 0x006F then some '\u1ECF' else
  if v == 0x0075 then some '\u1EE7' else
  if v == 0x0079 then some '\u1EF7' else
  none

def compose_0309_00C2_01B0 (v : UInt32) : Option Char :=
  if v == 0x00C2 then some '\u1EA8' else
  if v == 0x00CA then some '\u1EC2' else
  if v == 0x00D4 then some '\u1ED4' else
  if v == 0x00E2 then some '\u1EA9' else
  if v == 0x00EA then some '\u1EC3' else
  if v == 0x00F4 then some '\u1ED5' else
  if v == 0x0102 then some '\u1EB2' else
  if v == 0x0103 then some '\u1EB3' else
  if v == 0x01A0 then some '\u1EDE' else
  if v == 0x01A1 then some '\u1EDF' else
  if v == 0x01AF then some '\u1EEC' else
  if v == 0x01B0 then some '\u1EED' else
  none

def compose_0309_0041_01B0 (v : UInt32) : Option Char :=
  if v < 0x00C2 then compose_0309_0041_0079 v else compose_0309_00C2_01B0 v

def compose_030A_0041_0079 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u00C5' else
  if v == 0x0055 then some '\u016E' else
  if v == 0x0061 then some '\u00E5' else
  if v == 0x0075 then some '\u016F' else
  if v == 0x0077 then some '\u1E98' else
  if v == 0x0079 then some '\u1E99' else
  none

def compose_030B_004F_0443 (v : UInt32) : Option Char :=
  if v == 0x004F then some '\u0150' else
  if v == 0x0055 then some '\u0170' else
  if v == 0x006F then some '\u0151' else
  if v == 0x0075 then some '\u0171' else
  if v == 0x0423 then some '\u04F2' else
  if v == 0x0443 then some '\u04F3' else
  none

def compose_030C_0041_004C (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u01CD' else
  if v == 0x0043 then some '\u010C' else
  if v == 0x0044 then some '\u010E' else
  if v == 0x0045 then some '\u011A' else
  if v == 0x0047 then some '\u01E6' else
  if v == 0x0048 then some '\u021E' else
  if v == 0x0049 then some '\u01CF' else
  if v == 0x004B then some '\u01E8' else
  if v == 0x004C then some '\u013D' else
  none

def compose_030C_004E_0063 (v : UInt32) : Option Char :=
  if v == 0x004E then some '\u0147' else
  if v == 0x004F then some '\u01D1' else
  if v == 0x0052 then some '\u0158' else
  if v == 0x0053 then some '\u0160' else
  if v == 0x0054 then some '\u0164' else
  if v == 0x0055 then some '\u01D3' else
  if v == 0x005A then some '\u017D' else
  if v == 0x0061 then some '\u01CE' else
  if v == 0x0063 then some '\u010D' else
  none

def compose_030C_0041_0063 (v : UInt32) : Option Char :=
  if v < 0x004E then compose_030C_0041_004C v else compose_030C_004E_0063 v

def compose_030C_0064_006E (v : UInt32) : Option Char :=
  if v == 0x0064 then some '\u010F' else
  if v == 0x0065 then some '\u011B' else
  if v == 0x0067 then some '\u01E7' else
  if v == 0x0068 then some '\u021F' else
  if v == 0x0069 then some '\u01D0' else
  if v == 0x006A then some '\u01F0' else
  if v == 0x006B then some '\u01E9' else
  if v == 0x006C then some '\u013E' else
  if v == 0x006E then some '\u0148' else
  none

def compose_030C_006F_0292 (v : UInt32) : Option Char :=
  if v == 0x006F then some '\u01D2' else
  if v == 0x0072 then some '\u0159' else
  if v == 0x0073 then some '\u0161' else
  if v == 0x0074 then some '\u0165' else
  if v == 0x0075 then some '\u01D4' else
  if v == 0x007A then some '\u017E' else
  if v == 0x00DC then some '\u01D9' else
  if v == 0x00FC then some '\u01DA' else
  if v == 0x01B7 then some '\u01EE' else
  if v == 0x0292 then some '\u01EF' else
  none

def compose_030C_0064_0292 (v : UInt32) : Option Char :=
  if v < 0x006F then compose_030C_0064_006E v else compose_030C_006F_0292 v

def compose_030C_0041_0292 (v : UInt32) : Option Char :=
  if v < 0x0064 then compose_030C_0041_0063 v else compose_030C_0064_0292 v

def compose_030F_0041_0475 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0200' else
  if v == 0x0045 then some '\u0204' else
  if v == 0x0049 then some '\u0208' else
  if v == 0x004F then some '\u020C' else
  if v == 0x0052 then some '\u0210' else
  if v == 0x0055 then some '\u0214' else
  if v == 0x0061 then some '\u0201' else
  if v == 0x0065 then some '\u0205' else
  if v == 0x0069 then some '\u0209' else
  if v == 0x006F then some '\u020D' else
  if v == 0x0072 then some '\u0211' else
  if v == 0x0075 then some '\u0215' else
  if v == 0x0474 then some '\u0476' else
  if v == 0x0475 then some '\u0477' else
  none

def compose_0311_0041_0075 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0202' else
  if v == 0x0045 then some '\u0206' else
  if v == 0x0049 then some '\u020A' else
  if v == 0x004F then some '\u020E' else
  if v == 0x0052 then some '\u0212' else
  if v == 0x0055 then some '\u0216' else
  if v == 0x0061 then some '\u0203' else
  if v == 0x0065 then some '\u0207' else
  if v == 0x0069 then some '\u020B' else
  if v == 0x006F then some '\u020F' else
  if v == 0x0072 then some '\u0213' else
  if v == 0x0075 then some '\u0217' else
  none

def compose_0313_0391_03C9 (v : UInt32) : Option Char :=
  if v == 0x0391 then some '\u1F08' else
  if v == 0x0395 then some '\u1F18' else
  if v == 0x0397 then some '\u1F28' else
  if v == 0x0399 then some '\u1F38' else
  if v == 0x039F then some '\u1F48' else
  if v == 0x03A9 then some '\u1F68' else
  if v == 0x03B1 then some '\u1F00' else
  if v == 0x03B5 then some '\u1F10' else
  if v == 0x03B7 then some '\u1F20' else
  if v == 0x03B9 then some '\u1F30' else
  if v == 0x03BF then some '\u1F40' else
  if v == 0x03C1 then some '\u1FE4' else
  if v == 0x03C5 then some '\u1F50' else
  if v == 0x03C9 then some '\u1F60' else
  none

def compose_0314_0391_03C9 (v : UInt32) : Option Char :=
  if v == 0x0391 then some '\u1F09' else
  if v == 0x0395 then some '\u1F19' else
  if v == 0x0397 then some '\u1F29' else
  if v == 0x0399 then some '\u1F39' else
  if v == 0x039F then some '\u1F49' else
  if v == 0x03A1 then some '\u1FEC' else
  if v == 0x03A5 then some '\u1F59' else
  if v == 0x03A9 then some '\u1F69' else
  if v == 0x03B1 then some '\u1F01' else
  if v == 0x03B5 then some '\u1F11' else
  if v == 0x03B7 then some '\u1F21' else
  if v == 0x03B9 then some '\u1F31' else
  if v == 0x03BF then some '\u1F41' else
  if v == 0x03C1 then some '\u1FE5' else
  if v == 0x03C5 then some '\u1F51' else
  if v == 0x03C9 then some '\u1F61' else
  none

def compose_031B_004F_0075 (v : UInt32) : Option Char :=
  if v == 0x004F then some '\u01A0' else
  if v == 0x0055 then some '\u01AF' else
  if v == 0x006F then some '\u01A1' else
  if v == 0x0075 then some '\u01B0' else
  none

def compose_0323_0041_004E (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u1EA0' else
  if v == 0x0042 then some '\u1E04' else
  if v == 0x0044 then some '\u1E0C' else
  if v == 0x0045 then some '\u1EB8' else
  if v == 0x0048 then some '\u1E24' else
  if v == 0x0049 then some '\u1ECA' else
  if v == 0x004B then some '\u1E32' else
  if v == 0x004C then some '\u1E36' else
  if v == 0x004D then some '\u1E42' else
  if v == 0x004E then some '\u1E46' else
  none

def compose_0323_004F_0062 (v : UInt32) : Option Char :=
  if v == 0x004F then some '\u1ECC' else
  if v == 0x0052 then some '\u1E5A' else
  if v == 0x0053 then some '\u1E62' else
  if v == 0x0054 then some '\u1E6C' else
  if v == 0x0055 then some '\u1EE4' else
  if v == 0x0056 then some '\u1E7E' else
  if v == 0x0057 then some '\u1E88' else
  if v == 0x0059 then some '\u1EF4' else
  if v == 0x005A then some '\u1E92' else
  if v == 0x0061 then some '\u1EA1' else
  if v == 0x0062 then some '\u1E05' else
  none

def compose_0323_0041_0062 (v : UInt32) : Option Char :=
  if v < 0x004F then compose_0323_0041_004E v else compose_0323_004F_0062 v

def compose_0323_0064_0072 (v : UInt32) : Option Char :=
  if v == 0x0064 then some '\u1E0D' else
  if v == 0x0065 then some '\u1EB9' else
  if v == 0x0068 then some '\u1E25' else
  if v == 0x0069 then some '\u1ECB' else
  if v == 0x006B then some '\u1E33' else
  if v == 0x006C then some '\u1E37' else
  if v == 0x006D then some '\u1E43' else
  if v == 0x006E then some '\u1E47' else
  if v == 0x006F then some '\u1ECD' else
  if v == 0x0072 then some '\u1E5B' else
  none

def compose_0323_0073_01B0 (v : UInt32) : Option Char :=
  if v == 0x0073 then some '\u1E63' else
  if v == 0x0074 then some '\u1E6D' else
  if v == 0x0075 then some '\u1EE5' else
  if v == 0x0076 then some '\u1E7F' else
  if v == 0x0077 then some '\u1E89' else
  if v == 0x0079 then some '\u1EF5' else
  if v == 0x007A then some '\u1E93' else
  if v == 0x01A0 then some '\u1EE2' else
  if v == 0x01A1 then some '\u1EE3' else
  if v == 0x01AF then some '\u1EF0' else
  if v == 0x01B0 then some '\u1EF1' else
  none

def compose_0323_0064_01B0 (v : UInt32) : Option Char :=
  if v < 0x0073 then compose_0323_0064_0072 v else compose_0323_0073_01B0 v

def compose_0323_0041_01B0 (v : UInt32) : Option Char :=
  if v < 0x0064 then compose_0323_0041_0062 v else compose_0323_0064_01B0 v

def compose_0324_0055_0075 (v : UInt32) : Option Char :=
  if v == 0x0055 then some '\u1E72' else
  if v == 0x0075 then some '\u1E73' else
  none

def compose_0325_0041_0061 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u1E00' else
  if v == 0x0061 then some '\u1E01' else
  none

def compose_0326_0053_0074 (v : UInt32) : Option Char :=
  if v == 0x0053 then some '\u0218' else
  if v == 0x0054 then some '\u021A' else
  if v == 0x0073 then some '\u0219' else
  if v == 0x0074 then some '\u021B' else
  none

def compose_0327_0043_0054 (v : UInt32) : Option Char :=
  if v == 0x0043 then some '\u00C7' else
  if v == 0x0044 then some '\u1E10' else
  if v == 0x0045 then some '\u0228' else
  if v == 0x0047 then some '\u0122' else
  if v == 0x0048 then some '\u1E28' else
  if v == 0x004B then some '\u0136' else
  if v == 0x004C then some '\u013B' else
  if v == 0x004E then some '\u0145' else
  if v == 0x0052 then some '\u0156' else
  if v == 0x0053 then some '\u015E' else
  if v == 0x0054 then some '\u0162' else
  none

def compose_0327_0063_0074 (v : UInt32) : Option Char :=
  if v == 0x0063 then some '\u00E7' else
  if v == 0x0064 then some '\u1E11' else
  if v == 0x0065 then some '\u0229' else
  if v == 0x0067 then some '\u0123' else
  if v == 0x0068 then some '\u1E29' else
  if v == 0x006B then some '\u0137' else
  if v == 0x006C then some '\u013C' else
  if v == 0x006E then some '\u0146' else
  if v == 0x0072 then some '\u0157' else
  if v == 0x0073 then some '\u015F' else
  if v == 0x0074 then some '\u0163' else
  none

def compose_0327_0043_0074 (v : UInt32) : Option Char :=
  if v < 0x0063 then compose_0327_0043_0054 v else compose_0327_0063_0074 v

def compose_0328_0041_0075 (v : UInt32) : Option Char :=
  if v == 0x0041 then some '\u0104' else
  if v == 0x0045 then some '\u0118' else
  if v == 0x0049 then some '\u012E' else
  if v == 0x004F then some '\u01EA' else
  if v == 0x0055 then some '\u0172' else
  if v == 0x0061 then some '\u0105' else
  if v == 0x0065 then some '\u0119' else
  if v == 0x0069 then some '\u012F' else
  if v == 0x006F then some '\u01EB' else
  if v == 0x0075 then some '\u0173' else
  none

def compose_032D_0044_0075 (v : UInt32) : Option Char :=
  if v == 0x0044 then some '\u1E12' else
  if v == 0x0045 then some '\u1E18' else
  if v == 0x004C then some '\u1E3C' else
  if v == 0x004E then some '\u1E4A' else
  if v == 0x0054 then some '\u1E70' else
  if v == 0x0055 then some '\u1E76' else
  if v == 0x0064 then some '\u1E13' else
  if v == 0x0065 then some '\u1E19' else
  if v == 0x006C then some '\u1E3D' else
  if v == 0x006E then some '\u1E4B' else
  if v == 0x0074 then some '\u1E71' else
  if v == 0x0075 then some '\u1E77' else
  none

def compose_032E_0048_0068 (v : UInt32) : Option Char :=
  if v == 0x0048 then some '\u1E2A' else
  if v == 0x0068 then some '\u1E2B' else
  none

def compose_0330_0045_0075 (v : UInt32) : Option Char :=
  if v == 0x0045 then some '\u1E1A' else
  if v == 0x0049 then some '\u1E2C' else
  if v == 0x0055 then some '\u1E74' else
  if v == 0x0065 then some '\u1E1B' else
  if v == 0x0069 then some '\u1E2D' else
  if v == 0x0075 then some '\u1E75' else
  none

def compose_0331_0042_005A (v : UInt32) : Option Char :=
  if v == 0x0042 then some '\u1E06' else
  if v == 0x0044 then some '\u1E0E' else
  if v == 0x004B then some '\u1E34' else
  if v == 0x004C then some '\u1E3A' else
  if v == 0x004E then some '\u1E48' else
  if v == 0x0052 then some '\u1E5E' else
  if v == 0x0054 then some '\u1E6E' else
  if v == 0x005A then some '\u1E94' else
  none

def compose_0331_0062_007A (v : UInt32) : Option Char :=
  if v == 0x0062 then some '\u1E07' else
  if v == 0x0064 then some '\u1E0F' else
  if v == 0x0068 then some '\u1E96' else
  if v == 0x006B then some '\u1E35' else
  if v == 0x006C then some '\u1E3B' else
  if v == 0x006E then some '\u1E49' else
  if v == 0x0072 then some '\u1E5F' else
  if v == 0x0074 then some '\u1E6F' else
  if v == 0x007A then some '\u1E95' else
  none

def compose_0331_0042_007A (v : UInt32) : Option Char :=
  if v < 0x0062 then compose_0331_0042_005A v else compose_0331_0062_007A v

def compose_0338_003C_2208 (v : UInt32) : Option Char :=
  if v == 0x003C then some '\u226E' else
  if v == 0x003D then some '\u2260' else
  if v == 0x003E then some '\u226F' else
  if v == 0x2190 then some '\u219A' else
  if v == 0x2192 then some '\u219B' else
  if v == 0x2194 then some '\u21AE' else
  if v == 0x21D0 then some '\u21CD' else
  if v == 0x21D2 then some '\u21CF' else
  if v == 0x21D4 then some '\u21CE' else
  if v == 0x2203 then some '\u2204' else
  if v == 0x2208 then some '\u2209' else
  none

def compose_0338_220B_2265 (v : UInt32) : Option Char :=
  if v == 0x220B then some '\u220C' else
  if v == 0x2223 then some '\u2224' else
  if v == 0x2225 then some '\u2226' else
  if v == 0x223C then some '\u2241' else
  if v == 0x2243 then some '\u2244' else
  if v == 0x2245 then some '\u2247' else
  if v == 0x2248 then some '\u2249' else
  if v == 0x224D then some '\u226D' else
  if v == 0x2261 then some '\u2262' else
  if v == 0x2264 then some '\u2270' else
  if v == 0x2265 then some '\u2271' else
  none

def compose_0338_003C_2265 (v : UInt32) : Option Char :=
  if v < 0x220B then compose_0338_003C_2208 v else compose_0338_220B_2265 v

def compose_0338_2272_2286 (v : UInt32) : Option Char :=
  if v == 0x2272 then some '\u2274' else
  if v == 0x2273 then some '\u2275' else
  if v == 0x2276 then some '\u2278' else
  if v == 0x2277 then some '\u2279' else
  if v == 0x227A then some '\u2280' else
  if v == 0x227B then some '\u2281' else
  if v == 0x227C then some '\u22E0' else
  if v == 0x227D then some '\u22E1' else
  if v == 0x2282 then some '\u2284' else
  if v == 0x2283 then some '\u2285' else
  if v == 0x2286 then some '\u2288' else
  none

def compose_0338_2287_22B5 (v : UInt32) : Option Char :=
  if v == 0x2287 then some '\u2289' else
  if v == 0x2291 then some '\u22E2' else
  if v == 0x2292 then some '\u22E3' else
  if v == 0x22A2 then some '\u22AC' else
  if v == 0x22A8 then some '\u22AD' else
  if v == 0x22A9 then some '\u22AE' else
  if v == 0x22AB then some '\u22AF' else
  if v == 0x22B2 then some '\u22EA' else
  if v == 0x22B3 then some '\u22EB' else
  if v == 0x22B4 then some '\u22EC' else
  if v == 0x22B5 then some '\u22ED' else
  none

def compose_0338_2272_22B5 (v : UInt32) : Option Char :=
  if v < 0x2287 then compose_0338_2272_2286 v else compose_0338_2287_22B5 v

def compose_0338_003C_22B5 (v : UInt32) : Option Char :=
  if v < 0x2272 then compose_0338_003C_2265 v else compose_0338_2272_22B5 v

def compose_0342_00A8_1F21 (v : UInt32) : Option Char :=
  if v == 0x00A8 then some '\u1FC1' else
  if v == 0x03B1 then some '\u1FB6' else
  if v == 0x03B7 then some '\u1FC6' else
  if v == 0x03B9 then some '\u1FD6' else
  if v == 0x03C5 then some '\u1FE6' else
  if v == 0x03C9 then some '\u1FF6' else
  if v == 0x03CA then some '\u1FD7' else
  if v == 0x03CB then some '\u1FE7' else
  if v == 0x1F00 then some '\u1F06' else
  if v == 0x1F01 then some '\u1F07' else
  if v == 0x1F08 then some '\u1F0E' else
  if v == 0x1F09 then some '\u1F0F' else
  if v == 0x1F20 then some '\u1F26' else
  if v == 0x1F21 then some '\u1F27' else
  none

def compose_0342_1F28_1FFE (v : UInt32) : Option Char :=
  if v == 0x1F28 then some '\u1F2E' else
  if v == 0x1F29 then some '\u1F2F' else
  if v == 0x1F30 then some '\u1F36' else
  if v == 0x1F31 then some '\u1F37' else
  if v == 0x1F38 then some '\u1F3E' else
  if v == 0x1F39 then some '\u1F3F' else
  if v == 0x1F50 then some '\u1F56' else
  if v == 0x1F51 then some '\u1F57' else
  if v == 0x1F59 then some '\u1F5F' else
  if v == 0x1F60 then some '\u1F66' else
  if v == 0x1F61 then some '\u1F67' else
  if v == 0x1F68 then some '\u1F6E' else
  if v == 0x1F69 then some '\u1F6F' else
  if v == 0x1FBF then some '\u1FCF' else
  if v == 0x1FFE then some '\u1FDF' else
  none

def compose_0342_00A8_1FFE (v : UInt32) : Option Char :=
  if v < 0x1F28 then compose_0342_00A8_1F21 v else compose_0342_1F28_1FFE v

def compose_0345_0391_1F05 (v : UInt32) : Option Char :=
  if v == 0x0391 then some '\u1FBC' else
  if v == 0x0397 then some '\u1FCC' else
  if v == 0x03A9 then some '\u1FFC' else
  if v == 0x03AC then some '\u1FB4' else
  if v == 0x03AE then some '\u1FC4' else
  if v == 0x03B1 then some '\u1FB3' else
  if v == 0x03B7 then some '\u1FC3' else
  if v == 0x03C9 then some '\u1FF3' else
  if v == 0x03CE then some '\u1FF4' else
  if v == 0x1F00 then some '\u1F80' else
  if v == 0x1F01 then some '\u1F81' else
  if v == 0x1F02 then some '\u1F82' else
  if v == 0x1F03 then some '\u1F83' else
  if v == 0x1F04 then some '\u1F84' else
  if v == 0x1F05 then some '\u1F85' else
  none

def compose_0345_1F06_1F25 (v : UInt32) : Option Char :=
  if v == 0x1F06 then some '\u1F86' else
  if v == 0x1F07 then some '\u1F87' else
  if v == 0x1F08 then some '\u1F88' else
  if v == 0x1F09 then some '\u1F89' else
  if v == 0x1F0A then some '\u1F8A' else
  if v == 0x1F0B then some '\u1F8B' else
  if v == 0x1F0C then some '\u1F8C' else
  if v == 0x1F0D then some '\u1F8D' else
  if v == 0x1F0E then some '\u1F8E' else
  if v == 0x1F0F then some '\u1F8F' else
  if v == 0x1F20 then some '\u1F90' else
  if v == 0x1F21 then some '\u1F91' else
  if v == 0x1F22 then some '\u1F92' else
  if v == 0x1F23 then some '\u1F93' else
  if v == 0x1F24 then some '\u1F94' else
  if v == 0x1F25 then some '\u1F95' else
  none

def compose_0345_0391_1F25 (v : UInt32) : Option Char :=
  if v < 0x1F06 then compose_0345_0391_1F05 v else compose_0345_1F06_1F25 v

def compose_0345_1F26_1F65 (v : UInt32) : Option Char :=
  if v == 0x1F26 then some '\u1F96' else
  if v == 0x1F27 then some '\u1F97' else
  if v == 0x1F28 then some '\u1F98' else
  if v == 0x1F29 then some '\u1F99' else
  if v == 0x1F2A then some '\u1F9A' else
  if v == 0x1F2B then some '\u1F9B' else
  if v == 0x1F2C then some '\u1F9C' else
  if v == 0x1F2D then some '\u1F9D' else
  if v == 0x1F2E then some '\u1F9E' else
  if v == 0x1F2F then some '\u1F9F' else
  if v == 0x1F60 then some '\u1FA0' else
  if v == 0x1F61 then some '\u1FA1' else
  if v == 0x1F62 then some '\u1FA2' else
  if v == 0x1F63 then some '\u1FA3' else
  if v == 0x1F64 then some '\u1FA4' else
  if v == 0x1F65 then some '\u1FA5' else
  none

def compose_0345_1F66_1FF6 (v : UInt32) : Option Char :=
  if v == 0x1F66 then some '\u1FA6' else
  if v == 0x1F67 then some '\u1FA7' else
  if v == 0x1F68 then some '\u1FA8' else
  if v == 0x1F69 then some '\u1FA9' else
  if v == 0x1F6A then some '\u1FAA' else
  if v == 0x1F6B then some '\u1FAB' else
  if v == 0x1F6C then some '\u1FAC' else
  if v == 0x1F6D then some '\u1FAD' else
  if v == 0x1F6E then some '\u1FAE' else
  if v == 0x1F6F then some '\u1FAF' else
  if v == 0x1F70 then some '\u1FB2' else
  if v == 0x1F74 then some '\u1FC2' else
  if v == 0x1F7C then some '\u1FF2' else
  if v == 0x1FB6 then some '\u1FB7' else
  if v == 0x1FC6 then some '\u1FC7' else
  if v == 0x1FF6 then some '\u1FF7' else
  none

def compose_0345_1F26_1FF6 (v : UInt32) : Option Char :=
  if v < 0x1F66 then compose_0345_1F26_1F65 v else compose_0345_1F66_1FF6 v

def compose_0345_0391_1FF6 (v : UInt32) : Option Char :=
  if v < 0x1F26 then compose_0345_0391_1F25 v else compose_0345_1F26_1FF6 v

/--
The character that a letter and a combining diacritical mark compose to.

The result is the character that Unicode normalization form C gives for the letter followed by
the mark, when that is one character.
-/
public def compose? (base mark : Char) : Option Char :=
  match mark with
  | '\u0300' => compose_0300_0041_1FFE base.val
  | '\u0301' => compose_0301_0041_1FFE base.val
  | '\u0302' => compose_0302_0041_1ECD base.val
  | '\u0303' => compose_0303_0041_01B0 base.val
  | '\u0304' => compose_0304_0041_1E5B base.val
  | '\u0306' => compose_0306_0041_1EA1 base.val
  | '\u0307' => compose_0307_0041_105DA base.val
  | '\u0308' => compose_0308_0041_04E9 base.val
  | '\u0309' => compose_0309_0041_01B0 base.val
  | '\u030A' => compose_030A_0041_0079 base.val
  | '\u030B' => compose_030B_004F_0443 base.val
  | '\u030C' => compose_030C_0041_0292 base.val
  | '\u030F' => compose_030F_0041_0475 base.val
  | '\u0311' => compose_0311_0041_0075 base.val
  | '\u0313' => compose_0313_0391_03C9 base.val
  | '\u0314' => compose_0314_0391_03C9 base.val
  | '\u031B' => compose_031B_004F_0075 base.val
  | '\u0323' => compose_0323_0041_01B0 base.val
  | '\u0324' => compose_0324_0055_0075 base.val
  | '\u0325' => compose_0325_0041_0061 base.val
  | '\u0326' => compose_0326_0053_0074 base.val
  | '\u0327' => compose_0327_0043_0074 base.val
  | '\u0328' => compose_0328_0041_0075 base.val
  | '\u032D' => compose_032D_0044_0075 base.val
  | '\u032E' => compose_032E_0048_0068 base.val
  | '\u0330' => compose_0330_0045_0075 base.val
  | '\u0331' => compose_0331_0042_007A base.val
  | '\u0338' => compose_0338_003C_22B5 base.val
  | '\u0342' => compose_0342_00A8_1FFE base.val
  | '\u0345' => compose_0345_0391_1FF6 base.val
  | _ => none

-- The functions below form a binary search tree over the 828 characters that decompose
-- canonically into a starter and a combining diacritical mark.

def decompose_00C0_00CC (v : UInt32) : Option (Char × Char) :=
  if v == 0x00C0 then some ('\u0041', '\u0300') else
  if v == 0x00C1 then some ('\u0041', '\u0301') else
  if v == 0x00C2 then some ('\u0041', '\u0302') else
  if v == 0x00C3 then some ('\u0041', '\u0303') else
  if v == 0x00C4 then some ('\u0041', '\u0308') else
  if v == 0x00C5 then some ('\u0041', '\u030A') else
  if v == 0x00C7 then some ('\u0043', '\u0327') else
  if v == 0x00C8 then some ('\u0045', '\u0300') else
  if v == 0x00C9 then some ('\u0045', '\u0301') else
  if v == 0x00CA then some ('\u0045', '\u0302') else
  if v == 0x00CB then some ('\u0045', '\u0308') else
  if v == 0x00CC then some ('\u0049', '\u0300') else
  none

def decompose_00CD_00DC (v : UInt32) : Option (Char × Char) :=
  if v == 0x00CD then some ('\u0049', '\u0301') else
  if v == 0x00CE then some ('\u0049', '\u0302') else
  if v == 0x00CF then some ('\u0049', '\u0308') else
  if v == 0x00D1 then some ('\u004E', '\u0303') else
  if v == 0x00D2 then some ('\u004F', '\u0300') else
  if v == 0x00D3 then some ('\u004F', '\u0301') else
  if v == 0x00D4 then some ('\u004F', '\u0302') else
  if v == 0x00D5 then some ('\u004F', '\u0303') else
  if v == 0x00D6 then some ('\u004F', '\u0308') else
  if v == 0x00D9 then some ('\u0055', '\u0300') else
  if v == 0x00DA then some ('\u0055', '\u0301') else
  if v == 0x00DB then some ('\u0055', '\u0302') else
  if v == 0x00DC then some ('\u0055', '\u0308') else
  none

def decompose_00C0_00DC (v : UInt32) : Option (Char × Char) :=
  if v < 0x00CD then decompose_00C0_00CC v else decompose_00CD_00DC v

def decompose_00DD_00EC (v : UInt32) : Option (Char × Char) :=
  if v == 0x00DD then some ('\u0059', '\u0301') else
  if v == 0x00E0 then some ('\u0061', '\u0300') else
  if v == 0x00E1 then some ('\u0061', '\u0301') else
  if v == 0x00E2 then some ('\u0061', '\u0302') else
  if v == 0x00E3 then some ('\u0061', '\u0303') else
  if v == 0x00E4 then some ('\u0061', '\u0308') else
  if v == 0x00E5 then some ('\u0061', '\u030A') else
  if v == 0x00E7 then some ('\u0063', '\u0327') else
  if v == 0x00E8 then some ('\u0065', '\u0300') else
  if v == 0x00E9 then some ('\u0065', '\u0301') else
  if v == 0x00EA then some ('\u0065', '\u0302') else
  if v == 0x00EB then some ('\u0065', '\u0308') else
  if v == 0x00EC then some ('\u0069', '\u0300') else
  none

def decompose_00ED_00FC (v : UInt32) : Option (Char × Char) :=
  if v == 0x00ED then some ('\u0069', '\u0301') else
  if v == 0x00EE then some ('\u0069', '\u0302') else
  if v == 0x00EF then some ('\u0069', '\u0308') else
  if v == 0x00F1 then some ('\u006E', '\u0303') else
  if v == 0x00F2 then some ('\u006F', '\u0300') else
  if v == 0x00F3 then some ('\u006F', '\u0301') else
  if v == 0x00F4 then some ('\u006F', '\u0302') else
  if v == 0x00F5 then some ('\u006F', '\u0303') else
  if v == 0x00F6 then some ('\u006F', '\u0308') else
  if v == 0x00F9 then some ('\u0075', '\u0300') else
  if v == 0x00FA then some ('\u0075', '\u0301') else
  if v == 0x00FB then some ('\u0075', '\u0302') else
  if v == 0x00FC then some ('\u0075', '\u0308') else
  none

def decompose_00DD_00FC (v : UInt32) : Option (Char × Char) :=
  if v < 0x00ED then decompose_00DD_00EC v else decompose_00ED_00FC v

def decompose_00C0_00FC (v : UInt32) : Option (Char × Char) :=
  if v < 0x00DD then decompose_00C0_00DC v else decompose_00DD_00FC v

def decompose_00FD_010A (v : UInt32) : Option (Char × Char) :=
  if v == 0x00FD then some ('\u0079', '\u0301') else
  if v == 0x00FF then some ('\u0079', '\u0308') else
  if v == 0x0100 then some ('\u0041', '\u0304') else
  if v == 0x0101 then some ('\u0061', '\u0304') else
  if v == 0x0102 then some ('\u0041', '\u0306') else
  if v == 0x0103 then some ('\u0061', '\u0306') else
  if v == 0x0104 then some ('\u0041', '\u0328') else
  if v == 0x0105 then some ('\u0061', '\u0328') else
  if v == 0x0106 then some ('\u0043', '\u0301') else
  if v == 0x0107 then some ('\u0063', '\u0301') else
  if v == 0x0108 then some ('\u0043', '\u0302') else
  if v == 0x0109 then some ('\u0063', '\u0302') else
  if v == 0x010A then some ('\u0043', '\u0307') else
  none

def decompose_010B_0119 (v : UInt32) : Option (Char × Char) :=
  if v == 0x010B then some ('\u0063', '\u0307') else
  if v == 0x010C then some ('\u0043', '\u030C') else
  if v == 0x010D then some ('\u0063', '\u030C') else
  if v == 0x010E then some ('\u0044', '\u030C') else
  if v == 0x010F then some ('\u0064', '\u030C') else
  if v == 0x0112 then some ('\u0045', '\u0304') else
  if v == 0x0113 then some ('\u0065', '\u0304') else
  if v == 0x0114 then some ('\u0045', '\u0306') else
  if v == 0x0115 then some ('\u0065', '\u0306') else
  if v == 0x0116 then some ('\u0045', '\u0307') else
  if v == 0x0117 then some ('\u0065', '\u0307') else
  if v == 0x0118 then some ('\u0045', '\u0328') else
  if v == 0x0119 then some ('\u0065', '\u0328') else
  none

def decompose_00FD_0119 (v : UInt32) : Option (Char × Char) :=
  if v < 0x010B then decompose_00FD_010A v else decompose_010B_0119 v

def decompose_011A_0128 (v : UInt32) : Option (Char × Char) :=
  if v == 0x011A then some ('\u0045', '\u030C') else
  if v == 0x011B then some ('\u0065', '\u030C') else
  if v == 0x011C then some ('\u0047', '\u0302') else
  if v == 0x011D then some ('\u0067', '\u0302') else
  if v == 0x011E then some ('\u0047', '\u0306') else
  if v == 0x011F then some ('\u0067', '\u0306') else
  if v == 0x0120 then some ('\u0047', '\u0307') else
  if v == 0x0121 then some ('\u0067', '\u0307') else
  if v == 0x0122 then some ('\u0047', '\u0327') else
  if v == 0x0123 then some ('\u0067', '\u0327') else
  if v == 0x0124 then some ('\u0048', '\u0302') else
  if v == 0x0125 then some ('\u0068', '\u0302') else
  if v == 0x0128 then some ('\u0049', '\u0303') else
  none

def decompose_0129_0139 (v : UInt32) : Option (Char × Char) :=
  if v == 0x0129 then some ('\u0069', '\u0303') else
  if v == 0x012A then some ('\u0049', '\u0304') else
  if v == 0x012B then some ('\u0069', '\u0304') else
  if v == 0x012C then some ('\u0049', '\u0306') else
  if v == 0x012D then some ('\u0069', '\u0306') else
  if v == 0x012E then some ('\u0049', '\u0328') else
  if v == 0x012F then some ('\u0069', '\u0328') else
  if v == 0x0130 then some ('\u0049', '\u0307') else
  if v == 0x0134 then some ('\u004A', '\u0302') else
  if v == 0x0135 then some ('\u006A', '\u0302') else
  if v == 0x0136 then some ('\u004B', '\u0327') else
  if v == 0x0137 then some ('\u006B', '\u0327') else
  if v == 0x0139 then some ('\u004C', '\u0301') else
  none

def decompose_011A_0139 (v : UInt32) : Option (Char × Char) :=
  if v < 0x0129 then decompose_011A_0128 v else decompose_0129_0139 v

def decompose_00FD_0139 (v : UInt32) : Option (Char × Char) :=
  if v < 0x011A then decompose_00FD_0119 v else decompose_011A_0139 v

def decompose_00C0_0139 (v : UInt32) : Option (Char × Char) :=
  if v < 0x00FD then decompose_00C0_00FC v else decompose_00FD_0139 v

def decompose_013A_014D (v : UInt32) : Option (Char × Char) :=
  if v == 0x013A then some ('\u006C', '\u0301') else
  if v == 0x013B then some ('\u004C', '\u0327') else
  if v == 0x013C then some ('\u006C', '\u0327') else
  if v == 0x013D then some ('\u004C', '\u030C') else
  if v == 0x013E then some ('\u006C', '\u030C') else
  if v == 0x0143 then some ('\u004E', '\u0301') else
  if v == 0x0144 then some ('\u006E', '\u0301') else
  if v == 0x0145 then some ('\u004E', '\u0327') else
  if v == 0x0146 then some ('\u006E', '\u0327') else
  if v == 0x0147 then some ('\u004E', '\u030C') else
  if v == 0x0148 then some ('\u006E', '\u030C') else
  if v == 0x014C then some ('\u004F', '\u0304') else
  if v == 0x014D then some ('\u006F', '\u0304') else
  none

def decompose_014E_015C (v : UInt32) : Option (Char × Char) :=
  if v == 0x014E then some ('\u004F', '\u0306') else
  if v == 0x014F then some ('\u006F', '\u0306') else
  if v == 0x0150 then some ('\u004F', '\u030B') else
  if v == 0x0151 then some ('\u006F', '\u030B') else
  if v == 0x0154 then some ('\u0052', '\u0301') else
  if v == 0x0155 then some ('\u0072', '\u0301') else
  if v == 0x0156 then some ('\u0052', '\u0327') else
  if v == 0x0157 then some ('\u0072', '\u0327') else
  if v == 0x0158 then some ('\u0052', '\u030C') else
  if v == 0x0159 then some ('\u0072', '\u030C') else
  if v == 0x015A then some ('\u0053', '\u0301') else
  if v == 0x015B then some ('\u0073', '\u0301') else
  if v == 0x015C then some ('\u0053', '\u0302') else
  none

def decompose_013A_015C (v : UInt32) : Option (Char × Char) :=
  if v < 0x014E then decompose_013A_014D v else decompose_014E_015C v

def decompose_015D_016B (v : UInt32) : Option (Char × Char) :=
  if v == 0x015D then some ('\u0073', '\u0302') else
  if v == 0x015E then some ('\u0053', '\u0327') else
  if v == 0x015F then some ('\u0073', '\u0327') else
  if v == 0x0160 then some ('\u0053', '\u030C') else
  if v == 0x0161 then some ('\u0073', '\u030C') else
  if v == 0x0162 then some ('\u0054', '\u0327') else
  if v == 0x0163 then some ('\u0074', '\u0327') else
  if v == 0x0164 then some ('\u0054', '\u030C') else
  if v == 0x0165 then some ('\u0074', '\u030C') else
  if v == 0x0168 then some ('\u0055', '\u0303') else
  if v == 0x0169 then some ('\u0075', '\u0303') else
  if v == 0x016A then some ('\u0055', '\u0304') else
  if v == 0x016B then some ('\u0075', '\u0304') else
  none

def decompose_016C_0178 (v : UInt32) : Option (Char × Char) :=
  if v == 0x016C then some ('\u0055', '\u0306') else
  if v == 0x016D then some ('\u0075', '\u0306') else
  if v == 0x016E then some ('\u0055', '\u030A') else
  if v == 0x016F then some ('\u0075', '\u030A') else
  if v == 0x0170 then some ('\u0055', '\u030B') else
  if v == 0x0171 then some ('\u0075', '\u030B') else
  if v == 0x0172 then some ('\u0055', '\u0328') else
  if v == 0x0173 then some ('\u0075', '\u0328') else
  if v == 0x0174 then some ('\u0057', '\u0302') else
  if v == 0x0175 then some ('\u0077', '\u0302') else
  if v == 0x0176 then some ('\u0059', '\u0302') else
  if v == 0x0177 then some ('\u0079', '\u0302') else
  if v == 0x0178 then some ('\u0059', '\u0308') else
  none

def decompose_015D_0178 (v : UInt32) : Option (Char × Char) :=
  if v < 0x016C then decompose_015D_016B v else decompose_016C_0178 v

def decompose_013A_0178 (v : UInt32) : Option (Char × Char) :=
  if v < 0x015D then decompose_013A_015C v else decompose_015D_0178 v

def decompose_0179_01CF (v : UInt32) : Option (Char × Char) :=
  if v == 0x0179 then some ('\u005A', '\u0301') else
  if v == 0x017A then some ('\u007A', '\u0301') else
  if v == 0x017B then some ('\u005A', '\u0307') else
  if v == 0x017C then some ('\u007A', '\u0307') else
  if v == 0x017D then some ('\u005A', '\u030C') else
  if v == 0x017E then some ('\u007A', '\u030C') else
  if v == 0x01A0 then some ('\u004F', '\u031B') else
  if v == 0x01A1 then some ('\u006F', '\u031B') else
  if v == 0x01AF then some ('\u0055', '\u031B') else
  if v == 0x01B0 then some ('\u0075', '\u031B') else
  if v == 0x01CD then some ('\u0041', '\u030C') else
  if v == 0x01CE then some ('\u0061', '\u030C') else
  if v == 0x01CF then some ('\u0049', '\u030C') else
  none

def decompose_01D0_01DC (v : UInt32) : Option (Char × Char) :=
  if v == 0x01D0 then some ('\u0069', '\u030C') else
  if v == 0x01D1 then some ('\u004F', '\u030C') else
  if v == 0x01D2 then some ('\u006F', '\u030C') else
  if v == 0x01D3 then some ('\u0055', '\u030C') else
  if v == 0x01D4 then some ('\u0075', '\u030C') else
  if v == 0x01D5 then some ('\u00DC', '\u0304') else
  if v == 0x01D6 then some ('\u00FC', '\u0304') else
  if v == 0x01D7 then some ('\u00DC', '\u0301') else
  if v == 0x01D8 then some ('\u00FC', '\u0301') else
  if v == 0x01D9 then some ('\u00DC', '\u030C') else
  if v == 0x01DA then some ('\u00FC', '\u030C') else
  if v == 0x01DB then some ('\u00DC', '\u0300') else
  if v == 0x01DC then some ('\u00FC', '\u0300') else
  none

def decompose_0179_01DC (v : UInt32) : Option (Char × Char) :=
  if v < 0x01D0 then decompose_0179_01CF v else decompose_01D0_01DC v

def decompose_01DE_01EC (v : UInt32) : Option (Char × Char) :=
  if v == 0x01DE then some ('\u00C4', '\u0304') else
  if v == 0x01DF then some ('\u00E4', '\u0304') else
  if v == 0x01E0 then some ('\u0226', '\u0304') else
  if v == 0x01E1 then some ('\u0227', '\u0304') else
  if v == 0x01E2 then some ('\u00C6', '\u0304') else
  if v == 0x01E3 then some ('\u00E6', '\u0304') else
  if v == 0x01E6 then some ('\u0047', '\u030C') else
  if v == 0x01E7 then some ('\u0067', '\u030C') else
  if v == 0x01E8 then some ('\u004B', '\u030C') else
  if v == 0x01E9 then some ('\u006B', '\u030C') else
  if v == 0x01EA then some ('\u004F', '\u0328') else
  if v == 0x01EB then some ('\u006F', '\u0328') else
  if v == 0x01EC then some ('\u01EA', '\u0304') else
  none

def decompose_01ED_01FE (v : UInt32) : Option (Char × Char) :=
  if v == 0x01ED then some ('\u01EB', '\u0304') else
  if v == 0x01EE then some ('\u01B7', '\u030C') else
  if v == 0x01EF then some ('\u0292', '\u030C') else
  if v == 0x01F0 then some ('\u006A', '\u030C') else
  if v == 0x01F4 then some ('\u0047', '\u0301') else
  if v == 0x01F5 then some ('\u0067', '\u0301') else
  if v == 0x01F8 then some ('\u004E', '\u0300') else
  if v == 0x01F9 then some ('\u006E', '\u0300') else
  if v == 0x01FA then some ('\u00C5', '\u0301') else
  if v == 0x01FB then some ('\u00E5', '\u0301') else
  if v == 0x01FC then some ('\u00C6', '\u0301') else
  if v == 0x01FD then some ('\u00E6', '\u0301') else
  if v == 0x01FE then some ('\u00D8', '\u0301') else
  none

def decompose_01DE_01FE (v : UInt32) : Option (Char × Char) :=
  if v < 0x01ED then decompose_01DE_01EC v else decompose_01ED_01FE v

def decompose_0179_01FE (v : UInt32) : Option (Char × Char) :=
  if v < 0x01DE then decompose_0179_01DC v else decompose_01DE_01FE v

def decompose_013A_01FE (v : UInt32) : Option (Char × Char) :=
  if v < 0x0179 then decompose_013A_0178 v else decompose_0179_01FE v

def decompose_00C0_01FE (v : UInt32) : Option (Char × Char) :=
  if v < 0x013A then decompose_00C0_0139 v else decompose_013A_01FE v

def decompose_01FF_020A (v : UInt32) : Option (Char × Char) :=
  if v == 0x01FF then some ('\u00F8', '\u0301') else
  if v == 0x0200 then some ('\u0041', '\u030F') else
  if v == 0x0201 then some ('\u0061', '\u030F') else
  if v == 0x0202 then some ('\u0041', '\u0311') else
  if v == 0x0203 then some ('\u0061', '\u0311') else
  if v == 0x0204 then some ('\u0045', '\u030F') else
  if v == 0x0205 then some ('\u0065', '\u030F') else
  if v == 0x0206 then some ('\u0045', '\u0311') else
  if v == 0x0207 then some ('\u0065', '\u0311') else
  if v == 0x0208 then some ('\u0049', '\u030F') else
  if v == 0x0209 then some ('\u0069', '\u030F') else
  if v == 0x020A then some ('\u0049', '\u0311') else
  none

def decompose_020B_0217 (v : UInt32) : Option (Char × Char) :=
  if v == 0x020B then some ('\u0069', '\u0311') else
  if v == 0x020C then some ('\u004F', '\u030F') else
  if v == 0x020D then some ('\u006F', '\u030F') else
  if v == 0x020E then some ('\u004F', '\u0311') else
  if v == 0x020F then some ('\u006F', '\u0311') else
  if v == 0x0210 then some ('\u0052', '\u030F') else
  if v == 0x0211 then some ('\u0072', '\u030F') else
  if v == 0x0212 then some ('\u0052', '\u0311') else
  if v == 0x0213 then some ('\u0072', '\u0311') else
  if v == 0x0214 then some ('\u0055', '\u030F') else
  if v == 0x0215 then some ('\u0075', '\u030F') else
  if v == 0x0216 then some ('\u0055', '\u0311') else
  if v == 0x0217 then some ('\u0075', '\u0311') else
  none

def decompose_01FF_0217 (v : UInt32) : Option (Char × Char) :=
  if v < 0x020B then decompose_01FF_020A v else decompose_020B_0217 v

def decompose_0218_022C (v : UInt32) : Option (Char × Char) :=
  if v == 0x0218 then some ('\u0053', '\u0326') else
  if v == 0x0219 then some ('\u0073', '\u0326') else
  if v == 0x021A then some ('\u0054', '\u0326') else
  if v == 0x021B then some ('\u0074', '\u0326') else
  if v == 0x021E then some ('\u0048', '\u030C') else
  if v == 0x021F then some ('\u0068', '\u030C') else
  if v == 0x0226 then some ('\u0041', '\u0307') else
  if v == 0x0227 then some ('\u0061', '\u0307') else
  if v == 0x0228 then some ('\u0045', '\u0327') else
  if v == 0x0229 then some ('\u0065', '\u0327') else
  if v == 0x022A then some ('\u00D6', '\u0304') else
  if v == 0x022B then some ('\u00F6', '\u0304') else
  if v == 0x022C then some ('\u00D5', '\u0304') else
  none

def decompose_022D_038C (v : UInt32) : Option (Char × Char) :=
  if v == 0x022D then some ('\u00F5', '\u0304') else
  if v == 0x022E then some ('\u004F', '\u0307') else
  if v == 0x022F then some ('\u006F', '\u0307') else
  if v == 0x0230 then some ('\u022E', '\u0304') else
  if v == 0x0231 then some ('\u022F', '\u0304') else
  if v == 0x0232 then some ('\u0059', '\u0304') else
  if v == 0x0233 then some ('\u0079', '\u0304') else
  if v == 0x0385 then some ('\u00A8', '\u0301') else
  if v == 0x0386 then some ('\u0391', '\u0301') else
  if v == 0x0388 then some ('\u0395', '\u0301') else
  if v == 0x0389 then some ('\u0397', '\u0301') else
  if v == 0x038A then some ('\u0399', '\u0301') else
  if v == 0x038C then some ('\u039F', '\u0301') else
  none

def decompose_0218_038C (v : UInt32) : Option (Char × Char) :=
  if v < 0x022D then decompose_0218_022C v else decompose_022D_038C v

def decompose_01FF_038C (v : UInt32) : Option (Char × Char) :=
  if v < 0x0218 then decompose_01FF_0217 v else decompose_0218_038C v

def decompose_038E_03CC (v : UInt32) : Option (Char × Char) :=
  if v == 0x038E then some ('\u03A5', '\u0301') else
  if v == 0x038F then some ('\u03A9', '\u0301') else
  if v == 0x0390 then some ('\u03CA', '\u0301') else
  if v == 0x03AA then some ('\u0399', '\u0308') else
  if v == 0x03AB then some ('\u03A5', '\u0308') else
  if v == 0x03AC then some ('\u03B1', '\u0301') else
  if v == 0x03AD then some ('\u03B5', '\u0301') else
  if v == 0x03AE then some ('\u03B7', '\u0301') else
  if v == 0x03AF then some ('\u03B9', '\u0301') else
  if v == 0x03B0 then some ('\u03CB', '\u0301') else
  if v == 0x03CA then some ('\u03B9', '\u0308') else
  if v == 0x03CB then some ('\u03C5', '\u0308') else
  if v == 0x03CC then some ('\u03BF', '\u0301') else
  none

def decompose_03CD_0439 (v : UInt32) : Option (Char × Char) :=
  if v == 0x03CD then some ('\u03C5', '\u0301') else
  if v == 0x03CE then some ('\u03C9', '\u0301') else
  if v == 0x03D3 then some ('\u03D2', '\u0301') else
  if v == 0x03D4 then some ('\u03D2', '\u0308') else
  if v == 0x0400 then some ('\u0415', '\u0300') else
  if v == 0x0401 then some ('\u0415', '\u0308') else
  if v == 0x0403 then some ('\u0413', '\u0301') else
  if v == 0x0407 then some ('\u0406', '\u0308') else
  if v == 0x040C then some ('\u041A', '\u0301') else
  if v == 0x040D then some ('\u0418', '\u0300') else
  if v == 0x040E then some ('\u0423', '\u0306') else
  if v == 0x0419 then some ('\u0418', '\u0306') else
  if v == 0x0439 then some ('\u0438', '\u0306') else
  none

def decompose_038E_0439 (v : UInt32) : Option (Char × Char) :=
  if v < 0x03CD then decompose_038E_03CC v else decompose_03CD_0439 v

def decompose_0450_04D1 (v : UInt32) : Option (Char × Char) :=
  if v == 0x0450 then some ('\u0435', '\u0300') else
  if v == 0x0451 then some ('\u0435', '\u0308') else
  if v == 0x0453 then some ('\u0433', '\u0301') else
  if v == 0x0457 then some ('\u0456', '\u0308') else
  if v == 0x045C then some ('\u043A', '\u0301') else
  if v == 0x045D then some ('\u0438', '\u0300') else
  if v == 0x045E then some ('\u0443', '\u0306') else
  if v == 0x0476 then some ('\u0474', '\u030F') else
  if v == 0x0477 then some ('\u0475', '\u030F') else
  if v == 0x04C1 then some ('\u0416', '\u0306') else
  if v == 0x04C2 then some ('\u0436', '\u0306') else
  if v == 0x04D0 then some ('\u0410', '\u0306') else
  if v == 0x04D1 then some ('\u0430', '\u0306') else
  none

def decompose_04D2_04E4 (v : UInt32) : Option (Char × Char) :=
  if v == 0x04D2 then some ('\u0410', '\u0308') else
  if v == 0x04D3 then some ('\u0430', '\u0308') else
  if v == 0x04D6 then some ('\u0415', '\u0306') else
  if v == 0x04D7 then some ('\u0435', '\u0306') else
  if v == 0x04DA then some ('\u04D8', '\u0308') else
  if v == 0x04DB then some ('\u04D9', '\u0308') else
  if v == 0x04DC then some ('\u0416', '\u0308') else
  if v == 0x04DD then some ('\u0436', '\u0308') else
  if v == 0x04DE then some ('\u0417', '\u0308') else
  if v == 0x04DF then some ('\u0437', '\u0308') else
  if v == 0x04E2 then some ('\u0418', '\u0304') else
  if v == 0x04E3 then some ('\u0438', '\u0304') else
  if v == 0x04E4 then some ('\u0418', '\u0308') else
  none

def decompose_0450_04E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x04D2 then decompose_0450_04D1 v else decompose_04D2_04E4 v

def decompose_038E_04E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x0450 then decompose_038E_0439 v else decompose_0450_04E4 v

def decompose_01FF_04E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x038E then decompose_01FF_038C v else decompose_038E_04E4 v

def decompose_04E5_04F3 (v : UInt32) : Option (Char × Char) :=
  if v == 0x04E5 then some ('\u0438', '\u0308') else
  if v == 0x04E6 then some ('\u041E', '\u0308') else
  if v == 0x04E7 then some ('\u043E', '\u0308') else
  if v == 0x04EA then some ('\u04E8', '\u0308') else
  if v == 0x04EB then some ('\u04E9', '\u0308') else
  if v == 0x04EC then some ('\u042D', '\u0308') else
  if v == 0x04ED then some ('\u044D', '\u0308') else
  if v == 0x04EE then some ('\u0423', '\u0304') else
  if v == 0x04EF then some ('\u0443', '\u0304') else
  if v == 0x04F0 then some ('\u0423', '\u0308') else
  if v == 0x04F1 then some ('\u0443', '\u0308') else
  if v == 0x04F2 then some ('\u0423', '\u030B') else
  if v == 0x04F3 then some ('\u0443', '\u030B') else
  none

def decompose_04F4_1E08 (v : UInt32) : Option (Char × Char) :=
  if v == 0x04F4 then some ('\u0427', '\u0308') else
  if v == 0x04F5 then some ('\u0447', '\u0308') else
  if v == 0x04F8 then some ('\u042B', '\u0308') else
  if v == 0x04F9 then some ('\u044B', '\u0308') else
  if v == 0x1E00 then some ('\u0041', '\u0325') else
  if v == 0x1E01 then some ('\u0061', '\u0325') else
  if v == 0x1E02 then some ('\u0042', '\u0307') else
  if v == 0x1E03 then some ('\u0062', '\u0307') else
  if v == 0x1E04 then some ('\u0042', '\u0323') else
  if v == 0x1E05 then some ('\u0062', '\u0323') else
  if v == 0x1E06 then some ('\u0042', '\u0331') else
  if v == 0x1E07 then some ('\u0062', '\u0331') else
  if v == 0x1E08 then some ('\u00C7', '\u0301') else
  none

def decompose_04E5_1E08 (v : UInt32) : Option (Char × Char) :=
  if v < 0x04F4 then decompose_04E5_04F3 v else decompose_04F4_1E08 v

def decompose_1E09_1E15 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E09 then some ('\u00E7', '\u0301') else
  if v == 0x1E0A then some ('\u0044', '\u0307') else
  if v == 0x1E0B then some ('\u0064', '\u0307') else
  if v == 0x1E0C then some ('\u0044', '\u0323') else
  if v == 0x1E0D then some ('\u0064', '\u0323') else
  if v == 0x1E0E then some ('\u0044', '\u0331') else
  if v == 0x1E0F then some ('\u0064', '\u0331') else
  if v == 0x1E10 then some ('\u0044', '\u0327') else
  if v == 0x1E11 then some ('\u0064', '\u0327') else
  if v == 0x1E12 then some ('\u0044', '\u032D') else
  if v == 0x1E13 then some ('\u0064', '\u032D') else
  if v == 0x1E14 then some ('\u0112', '\u0300') else
  if v == 0x1E15 then some ('\u0113', '\u0300') else
  none

def decompose_1E16_1E22 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E16 then some ('\u0112', '\u0301') else
  if v == 0x1E17 then some ('\u0113', '\u0301') else
  if v == 0x1E18 then some ('\u0045', '\u032D') else
  if v == 0x1E19 then some ('\u0065', '\u032D') else
  if v == 0x1E1A then some ('\u0045', '\u0330') else
  if v == 0x1E1B then some ('\u0065', '\u0330') else
  if v == 0x1E1C then some ('\u0228', '\u0306') else
  if v == 0x1E1D then some ('\u0229', '\u0306') else
  if v == 0x1E1E then some ('\u0046', '\u0307') else
  if v == 0x1E1F then some ('\u0066', '\u0307') else
  if v == 0x1E20 then some ('\u0047', '\u0304') else
  if v == 0x1E21 then some ('\u0067', '\u0304') else
  if v == 0x1E22 then some ('\u0048', '\u0307') else
  none

def decompose_1E09_1E22 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E16 then decompose_1E09_1E15 v else decompose_1E16_1E22 v

def decompose_04E5_1E22 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E09 then decompose_04E5_1E08 v else decompose_1E09_1E22 v

def decompose_1E23_1E2F (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E23 then some ('\u0068', '\u0307') else
  if v == 0x1E24 then some ('\u0048', '\u0323') else
  if v == 0x1E25 then some ('\u0068', '\u0323') else
  if v == 0x1E26 then some ('\u0048', '\u0308') else
  if v == 0x1E27 then some ('\u0068', '\u0308') else
  if v == 0x1E28 then some ('\u0048', '\u0327') else
  if v == 0x1E29 then some ('\u0068', '\u0327') else
  if v == 0x1E2A then some ('\u0048', '\u032E') else
  if v == 0x1E2B then some ('\u0068', '\u032E') else
  if v == 0x1E2C then some ('\u0049', '\u0330') else
  if v == 0x1E2D then some ('\u0069', '\u0330') else
  if v == 0x1E2E then some ('\u00CF', '\u0301') else
  if v == 0x1E2F then some ('\u00EF', '\u0301') else
  none

def decompose_1E30_1E3C (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E30 then some ('\u004B', '\u0301') else
  if v == 0x1E31 then some ('\u006B', '\u0301') else
  if v == 0x1E32 then some ('\u004B', '\u0323') else
  if v == 0x1E33 then some ('\u006B', '\u0323') else
  if v == 0x1E34 then some ('\u004B', '\u0331') else
  if v == 0x1E35 then some ('\u006B', '\u0331') else
  if v == 0x1E36 then some ('\u004C', '\u0323') else
  if v == 0x1E37 then some ('\u006C', '\u0323') else
  if v == 0x1E38 then some ('\u1E36', '\u0304') else
  if v == 0x1E39 then some ('\u1E37', '\u0304') else
  if v == 0x1E3A then some ('\u004C', '\u0331') else
  if v == 0x1E3B then some ('\u006C', '\u0331') else
  if v == 0x1E3C then some ('\u004C', '\u032D') else
  none

def decompose_1E23_1E3C (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E30 then decompose_1E23_1E2F v else decompose_1E30_1E3C v

def decompose_1E3D_1E49 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E3D then some ('\u006C', '\u032D') else
  if v == 0x1E3E then some ('\u004D', '\u0301') else
  if v == 0x1E3F then some ('\u006D', '\u0301') else
  if v == 0x1E40 then some ('\u004D', '\u0307') else
  if v == 0x1E41 then some ('\u006D', '\u0307') else
  if v == 0x1E42 then some ('\u004D', '\u0323') else
  if v == 0x1E43 then some ('\u006D', '\u0323') else
  if v == 0x1E44 then some ('\u004E', '\u0307') else
  if v == 0x1E45 then some ('\u006E', '\u0307') else
  if v == 0x1E46 then some ('\u004E', '\u0323') else
  if v == 0x1E47 then some ('\u006E', '\u0323') else
  if v == 0x1E48 then some ('\u004E', '\u0331') else
  if v == 0x1E49 then some ('\u006E', '\u0331') else
  none

def decompose_1E4A_1E56 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E4A then some ('\u004E', '\u032D') else
  if v == 0x1E4B then some ('\u006E', '\u032D') else
  if v == 0x1E4C then some ('\u00D5', '\u0301') else
  if v == 0x1E4D then some ('\u00F5', '\u0301') else
  if v == 0x1E4E then some ('\u00D5', '\u0308') else
  if v == 0x1E4F then some ('\u00F5', '\u0308') else
  if v == 0x1E50 then some ('\u014C', '\u0300') else
  if v == 0x1E51 then some ('\u014D', '\u0300') else
  if v == 0x1E52 then some ('\u014C', '\u0301') else
  if v == 0x1E53 then some ('\u014D', '\u0301') else
  if v == 0x1E54 then some ('\u0050', '\u0301') else
  if v == 0x1E55 then some ('\u0070', '\u0301') else
  if v == 0x1E56 then some ('\u0050', '\u0307') else
  none

def decompose_1E3D_1E56 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E4A then decompose_1E3D_1E49 v else decompose_1E4A_1E56 v

def decompose_1E23_1E56 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E3D then decompose_1E23_1E3C v else decompose_1E3D_1E56 v

def decompose_04E5_1E56 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E23 then decompose_04E5_1E22 v else decompose_1E23_1E56 v

def decompose_01FF_1E56 (v : UInt32) : Option (Char × Char) :=
  if v < 0x04E5 then decompose_01FF_04E4 v else decompose_04E5_1E56 v

def decompose_00C0_1E56 (v : UInt32) : Option (Char × Char) :=
  if v < 0x01FF then decompose_00C0_01FE v else decompose_01FF_1E56 v

def decompose_1E57_1E62 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E57 then some ('\u0070', '\u0307') else
  if v == 0x1E58 then some ('\u0052', '\u0307') else
  if v == 0x1E59 then some ('\u0072', '\u0307') else
  if v == 0x1E5A then some ('\u0052', '\u0323') else
  if v == 0x1E5B then some ('\u0072', '\u0323') else
  if v == 0x1E5C then some ('\u1E5A', '\u0304') else
  if v == 0x1E5D then some ('\u1E5B', '\u0304') else
  if v == 0x1E5E then some ('\u0052', '\u0331') else
  if v == 0x1E5F then some ('\u0072', '\u0331') else
  if v == 0x1E60 then some ('\u0053', '\u0307') else
  if v == 0x1E61 then some ('\u0073', '\u0307') else
  if v == 0x1E62 then some ('\u0053', '\u0323') else
  none

def decompose_1E63_1E6F (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E63 then some ('\u0073', '\u0323') else
  if v == 0x1E64 then some ('\u015A', '\u0307') else
  if v == 0x1E65 then some ('\u015B', '\u0307') else
  if v == 0x1E66 then some ('\u0160', '\u0307') else
  if v == 0x1E67 then some ('\u0161', '\u0307') else
  if v == 0x1E68 then some ('\u1E62', '\u0307') else
  if v == 0x1E69 then some ('\u1E63', '\u0307') else
  if v == 0x1E6A then some ('\u0054', '\u0307') else
  if v == 0x1E6B then some ('\u0074', '\u0307') else
  if v == 0x1E6C then some ('\u0054', '\u0323') else
  if v == 0x1E6D then some ('\u0074', '\u0323') else
  if v == 0x1E6E then some ('\u0054', '\u0331') else
  if v == 0x1E6F then some ('\u0074', '\u0331') else
  none

def decompose_1E57_1E6F (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E63 then decompose_1E57_1E62 v else decompose_1E63_1E6F v

def decompose_1E70_1E7C (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E70 then some ('\u0054', '\u032D') else
  if v == 0x1E71 then some ('\u0074', '\u032D') else
  if v == 0x1E72 then some ('\u0055', '\u0324') else
  if v == 0x1E73 then some ('\u0075', '\u0324') else
  if v == 0x1E74 then some ('\u0055', '\u0330') else
  if v == 0x1E75 then some ('\u0075', '\u0330') else
  if v == 0x1E76 then some ('\u0055', '\u032D') else
  if v == 0x1E77 then some ('\u0075', '\u032D') else
  if v == 0x1E78 then some ('\u0168', '\u0301') else
  if v == 0x1E79 then some ('\u0169', '\u0301') else
  if v == 0x1E7A then some ('\u016A', '\u0308') else
  if v == 0x1E7B then some ('\u016B', '\u0308') else
  if v == 0x1E7C then some ('\u0056', '\u0303') else
  none

def decompose_1E7D_1E89 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E7D then some ('\u0076', '\u0303') else
  if v == 0x1E7E then some ('\u0056', '\u0323') else
  if v == 0x1E7F then some ('\u0076', '\u0323') else
  if v == 0x1E80 then some ('\u0057', '\u0300') else
  if v == 0x1E81 then some ('\u0077', '\u0300') else
  if v == 0x1E82 then some ('\u0057', '\u0301') else
  if v == 0x1E83 then some ('\u0077', '\u0301') else
  if v == 0x1E84 then some ('\u0057', '\u0308') else
  if v == 0x1E85 then some ('\u0077', '\u0308') else
  if v == 0x1E86 then some ('\u0057', '\u0307') else
  if v == 0x1E87 then some ('\u0077', '\u0307') else
  if v == 0x1E88 then some ('\u0057', '\u0323') else
  if v == 0x1E89 then some ('\u0077', '\u0323') else
  none

def decompose_1E70_1E89 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E7D then decompose_1E70_1E7C v else decompose_1E7D_1E89 v

def decompose_1E57_1E89 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E70 then decompose_1E57_1E6F v else decompose_1E70_1E89 v

def decompose_1E8A_1E96 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E8A then some ('\u0058', '\u0307') else
  if v == 0x1E8B then some ('\u0078', '\u0307') else
  if v == 0x1E8C then some ('\u0058', '\u0308') else
  if v == 0x1E8D then some ('\u0078', '\u0308') else
  if v == 0x1E8E then some ('\u0059', '\u0307') else
  if v == 0x1E8F then some ('\u0079', '\u0307') else
  if v == 0x1E90 then some ('\u005A', '\u0302') else
  if v == 0x1E91 then some ('\u007A', '\u0302') else
  if v == 0x1E92 then some ('\u005A', '\u0323') else
  if v == 0x1E93 then some ('\u007A', '\u0323') else
  if v == 0x1E94 then some ('\u005A', '\u0331') else
  if v == 0x1E95 then some ('\u007A', '\u0331') else
  if v == 0x1E96 then some ('\u0068', '\u0331') else
  none

def decompose_1E97_1EA8 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1E97 then some ('\u0074', '\u0308') else
  if v == 0x1E98 then some ('\u0077', '\u030A') else
  if v == 0x1E99 then some ('\u0079', '\u030A') else
  if v == 0x1E9B then some ('\u017F', '\u0307') else
  if v == 0x1EA0 then some ('\u0041', '\u0323') else
  if v == 0x1EA1 then some ('\u0061', '\u0323') else
  if v == 0x1EA2 then some ('\u0041', '\u0309') else
  if v == 0x1EA3 then some ('\u0061', '\u0309') else
  if v == 0x1EA4 then some ('\u00C2', '\u0301') else
  if v == 0x1EA5 then some ('\u00E2', '\u0301') else
  if v == 0x1EA6 then some ('\u00C2', '\u0300') else
  if v == 0x1EA7 then some ('\u00E2', '\u0300') else
  if v == 0x1EA8 then some ('\u00C2', '\u0309') else
  none

def decompose_1E8A_1EA8 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E97 then decompose_1E8A_1E96 v else decompose_1E97_1EA8 v

def decompose_1EA9_1EB5 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EA9 then some ('\u00E2', '\u0309') else
  if v == 0x1EAA then some ('\u00C2', '\u0303') else
  if v == 0x1EAB then some ('\u00E2', '\u0303') else
  if v == 0x1EAC then some ('\u1EA0', '\u0302') else
  if v == 0x1EAD then some ('\u1EA1', '\u0302') else
  if v == 0x1EAE then some ('\u0102', '\u0301') else
  if v == 0x1EAF then some ('\u0103', '\u0301') else
  if v == 0x1EB0 then some ('\u0102', '\u0300') else
  if v == 0x1EB1 then some ('\u0103', '\u0300') else
  if v == 0x1EB2 then some ('\u0102', '\u0309') else
  if v == 0x1EB3 then some ('\u0103', '\u0309') else
  if v == 0x1EB4 then some ('\u0102', '\u0303') else
  if v == 0x1EB5 then some ('\u0103', '\u0303') else
  none

def decompose_1EB6_1EC2 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EB6 then some ('\u1EA0', '\u0306') else
  if v == 0x1EB7 then some ('\u1EA1', '\u0306') else
  if v == 0x1EB8 then some ('\u0045', '\u0323') else
  if v == 0x1EB9 then some ('\u0065', '\u0323') else
  if v == 0x1EBA then some ('\u0045', '\u0309') else
  if v == 0x1EBB then some ('\u0065', '\u0309') else
  if v == 0x1EBC then some ('\u0045', '\u0303') else
  if v == 0x1EBD then some ('\u0065', '\u0303') else
  if v == 0x1EBE then some ('\u00CA', '\u0301') else
  if v == 0x1EBF then some ('\u00EA', '\u0301') else
  if v == 0x1EC0 then some ('\u00CA', '\u0300') else
  if v == 0x1EC1 then some ('\u00EA', '\u0300') else
  if v == 0x1EC2 then some ('\u00CA', '\u0309') else
  none

def decompose_1EA9_1EC2 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EB6 then decompose_1EA9_1EB5 v else decompose_1EB6_1EC2 v

def decompose_1E8A_1EC2 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EA9 then decompose_1E8A_1EA8 v else decompose_1EA9_1EC2 v

def decompose_1E57_1EC2 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E8A then decompose_1E57_1E89 v else decompose_1E8A_1EC2 v

def decompose_1EC3_1ECF (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EC3 then some ('\u00EA', '\u0309') else
  if v == 0x1EC4 then some ('\u00CA', '\u0303') else
  if v == 0x1EC5 then some ('\u00EA', '\u0303') else
  if v == 0x1EC6 then some ('\u1EB8', '\u0302') else
  if v == 0x1EC7 then some ('\u1EB9', '\u0302') else
  if v == 0x1EC8 then some ('\u0049', '\u0309') else
  if v == 0x1EC9 then some ('\u0069', '\u0309') else
  if v == 0x1ECA then some ('\u0049', '\u0323') else
  if v == 0x1ECB then some ('\u0069', '\u0323') else
  if v == 0x1ECC then some ('\u004F', '\u0323') else
  if v == 0x1ECD then some ('\u006F', '\u0323') else
  if v == 0x1ECE then some ('\u004F', '\u0309') else
  if v == 0x1ECF then some ('\u006F', '\u0309') else
  none

def decompose_1ED0_1EDC (v : UInt32) : Option (Char × Char) :=
  if v == 0x1ED0 then some ('\u00D4', '\u0301') else
  if v == 0x1ED1 then some ('\u00F4', '\u0301') else
  if v == 0x1ED2 then some ('\u00D4', '\u0300') else
  if v == 0x1ED3 then some ('\u00F4', '\u0300') else
  if v == 0x1ED4 then some ('\u00D4', '\u0309') else
  if v == 0x1ED5 then some ('\u00F4', '\u0309') else
  if v == 0x1ED6 then some ('\u00D4', '\u0303') else
  if v == 0x1ED7 then some ('\u00F4', '\u0303') else
  if v == 0x1ED8 then some ('\u1ECC', '\u0302') else
  if v == 0x1ED9 then some ('\u1ECD', '\u0302') else
  if v == 0x1EDA then some ('\u01A0', '\u0301') else
  if v == 0x1EDB then some ('\u01A1', '\u0301') else
  if v == 0x1EDC then some ('\u01A0', '\u0300') else
  none

def decompose_1EC3_1EDC (v : UInt32) : Option (Char × Char) :=
  if v < 0x1ED0 then decompose_1EC3_1ECF v else decompose_1ED0_1EDC v

def decompose_1EDD_1EE9 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EDD then some ('\u01A1', '\u0300') else
  if v == 0x1EDE then some ('\u01A0', '\u0309') else
  if v == 0x1EDF then some ('\u01A1', '\u0309') else
  if v == 0x1EE0 then some ('\u01A0', '\u0303') else
  if v == 0x1EE1 then some ('\u01A1', '\u0303') else
  if v == 0x1EE2 then some ('\u01A0', '\u0323') else
  if v == 0x1EE3 then some ('\u01A1', '\u0323') else
  if v == 0x1EE4 then some ('\u0055', '\u0323') else
  if v == 0x1EE5 then some ('\u0075', '\u0323') else
  if v == 0x1EE6 then some ('\u0055', '\u0309') else
  if v == 0x1EE7 then some ('\u0075', '\u0309') else
  if v == 0x1EE8 then some ('\u01AF', '\u0301') else
  if v == 0x1EE9 then some ('\u01B0', '\u0301') else
  none

def decompose_1EEA_1EF6 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EEA then some ('\u01AF', '\u0300') else
  if v == 0x1EEB then some ('\u01B0', '\u0300') else
  if v == 0x1EEC then some ('\u01AF', '\u0309') else
  if v == 0x1EED then some ('\u01B0', '\u0309') else
  if v == 0x1EEE then some ('\u01AF', '\u0303') else
  if v == 0x1EEF then some ('\u01B0', '\u0303') else
  if v == 0x1EF0 then some ('\u01AF', '\u0323') else
  if v == 0x1EF1 then some ('\u01B0', '\u0323') else
  if v == 0x1EF2 then some ('\u0059', '\u0300') else
  if v == 0x1EF3 then some ('\u0079', '\u0300') else
  if v == 0x1EF4 then some ('\u0059', '\u0323') else
  if v == 0x1EF5 then some ('\u0079', '\u0323') else
  if v == 0x1EF6 then some ('\u0059', '\u0309') else
  none

def decompose_1EDD_1EF6 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EEA then decompose_1EDD_1EE9 v else decompose_1EEA_1EF6 v

def decompose_1EC3_1EF6 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EDD then decompose_1EC3_1EDC v else decompose_1EDD_1EF6 v

def decompose_1EF7_1F09 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1EF7 then some ('\u0079', '\u0309') else
  if v == 0x1EF8 then some ('\u0059', '\u0303') else
  if v == 0x1EF9 then some ('\u0079', '\u0303') else
  if v == 0x1F00 then some ('\u03B1', '\u0313') else
  if v == 0x1F01 then some ('\u03B1', '\u0314') else
  if v == 0x1F02 then some ('\u1F00', '\u0300') else
  if v == 0x1F03 then some ('\u1F01', '\u0300') else
  if v == 0x1F04 then some ('\u1F00', '\u0301') else
  if v == 0x1F05 then some ('\u1F01', '\u0301') else
  if v == 0x1F06 then some ('\u1F00', '\u0342') else
  if v == 0x1F07 then some ('\u1F01', '\u0342') else
  if v == 0x1F08 then some ('\u0391', '\u0313') else
  if v == 0x1F09 then some ('\u0391', '\u0314') else
  none

def decompose_1F0A_1F18 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F0A then some ('\u1F08', '\u0300') else
  if v == 0x1F0B then some ('\u1F09', '\u0300') else
  if v == 0x1F0C then some ('\u1F08', '\u0301') else
  if v == 0x1F0D then some ('\u1F09', '\u0301') else
  if v == 0x1F0E then some ('\u1F08', '\u0342') else
  if v == 0x1F0F then some ('\u1F09', '\u0342') else
  if v == 0x1F10 then some ('\u03B5', '\u0313') else
  if v == 0x1F11 then some ('\u03B5', '\u0314') else
  if v == 0x1F12 then some ('\u1F10', '\u0300') else
  if v == 0x1F13 then some ('\u1F11', '\u0300') else
  if v == 0x1F14 then some ('\u1F10', '\u0301') else
  if v == 0x1F15 then some ('\u1F11', '\u0301') else
  if v == 0x1F18 then some ('\u0395', '\u0313') else
  none

def decompose_1EF7_1F18 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F0A then decompose_1EF7_1F09 v else decompose_1F0A_1F18 v

def decompose_1F19_1F27 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F19 then some ('\u0395', '\u0314') else
  if v == 0x1F1A then some ('\u1F18', '\u0300') else
  if v == 0x1F1B then some ('\u1F19', '\u0300') else
  if v == 0x1F1C then some ('\u1F18', '\u0301') else
  if v == 0x1F1D then some ('\u1F19', '\u0301') else
  if v == 0x1F20 then some ('\u03B7', '\u0313') else
  if v == 0x1F21 then some ('\u03B7', '\u0314') else
  if v == 0x1F22 then some ('\u1F20', '\u0300') else
  if v == 0x1F23 then some ('\u1F21', '\u0300') else
  if v == 0x1F24 then some ('\u1F20', '\u0301') else
  if v == 0x1F25 then some ('\u1F21', '\u0301') else
  if v == 0x1F26 then some ('\u1F20', '\u0342') else
  if v == 0x1F27 then some ('\u1F21', '\u0342') else
  none

def decompose_1F28_1F34 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F28 then some ('\u0397', '\u0313') else
  if v == 0x1F29 then some ('\u0397', '\u0314') else
  if v == 0x1F2A then some ('\u1F28', '\u0300') else
  if v == 0x1F2B then some ('\u1F29', '\u0300') else
  if v == 0x1F2C then some ('\u1F28', '\u0301') else
  if v == 0x1F2D then some ('\u1F29', '\u0301') else
  if v == 0x1F2E then some ('\u1F28', '\u0342') else
  if v == 0x1F2F then some ('\u1F29', '\u0342') else
  if v == 0x1F30 then some ('\u03B9', '\u0313') else
  if v == 0x1F31 then some ('\u03B9', '\u0314') else
  if v == 0x1F32 then some ('\u1F30', '\u0300') else
  if v == 0x1F33 then some ('\u1F31', '\u0300') else
  if v == 0x1F34 then some ('\u1F30', '\u0301') else
  none

def decompose_1F19_1F34 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F28 then decompose_1F19_1F27 v else decompose_1F28_1F34 v

def decompose_1EF7_1F34 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F19 then decompose_1EF7_1F18 v else decompose_1F19_1F34 v

def decompose_1EC3_1F34 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EF7 then decompose_1EC3_1EF6 v else decompose_1EF7_1F34 v

def decompose_1E57_1F34 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1EC3 then decompose_1E57_1EC2 v else decompose_1EC3_1F34 v

def decompose_1F35_1F40 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F35 then some ('\u1F31', '\u0301') else
  if v == 0x1F36 then some ('\u1F30', '\u0342') else
  if v == 0x1F37 then some ('\u1F31', '\u0342') else
  if v == 0x1F38 then some ('\u0399', '\u0313') else
  if v == 0x1F39 then some ('\u0399', '\u0314') else
  if v == 0x1F3A then some ('\u1F38', '\u0300') else
  if v == 0x1F3B then some ('\u1F39', '\u0300') else
  if v == 0x1F3C then some ('\u1F38', '\u0301') else
  if v == 0x1F3D then some ('\u1F39', '\u0301') else
  if v == 0x1F3E then some ('\u1F38', '\u0342') else
  if v == 0x1F3F then some ('\u1F39', '\u0342') else
  if v == 0x1F40 then some ('\u03BF', '\u0313') else
  none

def decompose_1F41_1F51 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F41 then some ('\u03BF', '\u0314') else
  if v == 0x1F42 then some ('\u1F40', '\u0300') else
  if v == 0x1F43 then some ('\u1F41', '\u0300') else
  if v == 0x1F44 then some ('\u1F40', '\u0301') else
  if v == 0x1F45 then some ('\u1F41', '\u0301') else
  if v == 0x1F48 then some ('\u039F', '\u0313') else
  if v == 0x1F49 then some ('\u039F', '\u0314') else
  if v == 0x1F4A then some ('\u1F48', '\u0300') else
  if v == 0x1F4B then some ('\u1F49', '\u0300') else
  if v == 0x1F4C then some ('\u1F48', '\u0301') else
  if v == 0x1F4D then some ('\u1F49', '\u0301') else
  if v == 0x1F50 then some ('\u03C5', '\u0313') else
  if v == 0x1F51 then some ('\u03C5', '\u0314') else
  none

def decompose_1F35_1F51 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F41 then decompose_1F35_1F40 v else decompose_1F41_1F51 v

def decompose_1F52_1F62 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F52 then some ('\u1F50', '\u0300') else
  if v == 0x1F53 then some ('\u1F51', '\u0300') else
  if v == 0x1F54 then some ('\u1F50', '\u0301') else
  if v == 0x1F55 then some ('\u1F51', '\u0301') else
  if v == 0x1F56 then some ('\u1F50', '\u0342') else
  if v == 0x1F57 then some ('\u1F51', '\u0342') else
  if v == 0x1F59 then some ('\u03A5', '\u0314') else
  if v == 0x1F5B then some ('\u1F59', '\u0300') else
  if v == 0x1F5D then some ('\u1F59', '\u0301') else
  if v == 0x1F5F then some ('\u1F59', '\u0342') else
  if v == 0x1F60 then some ('\u03C9', '\u0313') else
  if v == 0x1F61 then some ('\u03C9', '\u0314') else
  if v == 0x1F62 then some ('\u1F60', '\u0300') else
  none

def decompose_1F63_1F6F (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F63 then some ('\u1F61', '\u0300') else
  if v == 0x1F64 then some ('\u1F60', '\u0301') else
  if v == 0x1F65 then some ('\u1F61', '\u0301') else
  if v == 0x1F66 then some ('\u1F60', '\u0342') else
  if v == 0x1F67 then some ('\u1F61', '\u0342') else
  if v == 0x1F68 then some ('\u03A9', '\u0313') else
  if v == 0x1F69 then some ('\u03A9', '\u0314') else
  if v == 0x1F6A then some ('\u1F68', '\u0300') else
  if v == 0x1F6B then some ('\u1F69', '\u0300') else
  if v == 0x1F6C then some ('\u1F68', '\u0301') else
  if v == 0x1F6D then some ('\u1F69', '\u0301') else
  if v == 0x1F6E then some ('\u1F68', '\u0342') else
  if v == 0x1F6F then some ('\u1F69', '\u0342') else
  none

def decompose_1F52_1F6F (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F63 then decompose_1F52_1F62 v else decompose_1F63_1F6F v

def decompose_1F35_1F6F (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F52 then decompose_1F35_1F51 v else decompose_1F52_1F6F v

def decompose_1F70_1F85 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F70 then some ('\u03B1', '\u0300') else
  if v == 0x1F72 then some ('\u03B5', '\u0300') else
  if v == 0x1F74 then some ('\u03B7', '\u0300') else
  if v == 0x1F76 then some ('\u03B9', '\u0300') else
  if v == 0x1F78 then some ('\u03BF', '\u0300') else
  if v == 0x1F7A then some ('\u03C5', '\u0300') else
  if v == 0x1F7C then some ('\u03C9', '\u0300') else
  if v == 0x1F80 then some ('\u1F00', '\u0345') else
  if v == 0x1F81 then some ('\u1F01', '\u0345') else
  if v == 0x1F82 then some ('\u1F02', '\u0345') else
  if v == 0x1F83 then some ('\u1F03', '\u0345') else
  if v == 0x1F84 then some ('\u1F04', '\u0345') else
  if v == 0x1F85 then some ('\u1F05', '\u0345') else
  none

def decompose_1F86_1F92 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F86 then some ('\u1F06', '\u0345') else
  if v == 0x1F87 then some ('\u1F07', '\u0345') else
  if v == 0x1F88 then some ('\u1F08', '\u0345') else
  if v == 0x1F89 then some ('\u1F09', '\u0345') else
  if v == 0x1F8A then some ('\u1F0A', '\u0345') else
  if v == 0x1F8B then some ('\u1F0B', '\u0345') else
  if v == 0x1F8C then some ('\u1F0C', '\u0345') else
  if v == 0x1F8D then some ('\u1F0D', '\u0345') else
  if v == 0x1F8E then some ('\u1F0E', '\u0345') else
  if v == 0x1F8F then some ('\u1F0F', '\u0345') else
  if v == 0x1F90 then some ('\u1F20', '\u0345') else
  if v == 0x1F91 then some ('\u1F21', '\u0345') else
  if v == 0x1F92 then some ('\u1F22', '\u0345') else
  none

def decompose_1F70_1F92 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F86 then decompose_1F70_1F85 v else decompose_1F86_1F92 v

def decompose_1F93_1F9F (v : UInt32) : Option (Char × Char) :=
  if v == 0x1F93 then some ('\u1F23', '\u0345') else
  if v == 0x1F94 then some ('\u1F24', '\u0345') else
  if v == 0x1F95 then some ('\u1F25', '\u0345') else
  if v == 0x1F96 then some ('\u1F26', '\u0345') else
  if v == 0x1F97 then some ('\u1F27', '\u0345') else
  if v == 0x1F98 then some ('\u1F28', '\u0345') else
  if v == 0x1F99 then some ('\u1F29', '\u0345') else
  if v == 0x1F9A then some ('\u1F2A', '\u0345') else
  if v == 0x1F9B then some ('\u1F2B', '\u0345') else
  if v == 0x1F9C then some ('\u1F2C', '\u0345') else
  if v == 0x1F9D then some ('\u1F2D', '\u0345') else
  if v == 0x1F9E then some ('\u1F2E', '\u0345') else
  if v == 0x1F9F then some ('\u1F2F', '\u0345') else
  none

def decompose_1FA0_1FAC (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FA0 then some ('\u1F60', '\u0345') else
  if v == 0x1FA1 then some ('\u1F61', '\u0345') else
  if v == 0x1FA2 then some ('\u1F62', '\u0345') else
  if v == 0x1FA3 then some ('\u1F63', '\u0345') else
  if v == 0x1FA4 then some ('\u1F64', '\u0345') else
  if v == 0x1FA5 then some ('\u1F65', '\u0345') else
  if v == 0x1FA6 then some ('\u1F66', '\u0345') else
  if v == 0x1FA7 then some ('\u1F67', '\u0345') else
  if v == 0x1FA8 then some ('\u1F68', '\u0345') else
  if v == 0x1FA9 then some ('\u1F69', '\u0345') else
  if v == 0x1FAA then some ('\u1F6A', '\u0345') else
  if v == 0x1FAB then some ('\u1F6B', '\u0345') else
  if v == 0x1FAC then some ('\u1F6C', '\u0345') else
  none

def decompose_1F93_1FAC (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FA0 then decompose_1F93_1F9F v else decompose_1FA0_1FAC v

def decompose_1F70_1FAC (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F93 then decompose_1F70_1F92 v else decompose_1F93_1FAC v

def decompose_1F35_1FAC (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F70 then decompose_1F35_1F6F v else decompose_1F70_1FAC v

def decompose_1FAD_1FBA (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FAD then some ('\u1F6D', '\u0345') else
  if v == 0x1FAE then some ('\u1F6E', '\u0345') else
  if v == 0x1FAF then some ('\u1F6F', '\u0345') else
  if v == 0x1FB0 then some ('\u03B1', '\u0306') else
  if v == 0x1FB1 then some ('\u03B1', '\u0304') else
  if v == 0x1FB2 then some ('\u1F70', '\u0345') else
  if v == 0x1FB3 then some ('\u03B1', '\u0345') else
  if v == 0x1FB4 then some ('\u03AC', '\u0345') else
  if v == 0x1FB6 then some ('\u03B1', '\u0342') else
  if v == 0x1FB7 then some ('\u1FB6', '\u0345') else
  if v == 0x1FB8 then some ('\u0391', '\u0306') else
  if v == 0x1FB9 then some ('\u0391', '\u0304') else
  if v == 0x1FBA then some ('\u0391', '\u0300') else
  none

def decompose_1FBC_1FCF (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FBC then some ('\u0391', '\u0345') else
  if v == 0x1FC1 then some ('\u00A8', '\u0342') else
  if v == 0x1FC2 then some ('\u1F74', '\u0345') else
  if v == 0x1FC3 then some ('\u03B7', '\u0345') else
  if v == 0x1FC4 then some ('\u03AE', '\u0345') else
  if v == 0x1FC6 then some ('\u03B7', '\u0342') else
  if v == 0x1FC7 then some ('\u1FC6', '\u0345') else
  if v == 0x1FC8 then some ('\u0395', '\u0300') else
  if v == 0x1FCA then some ('\u0397', '\u0300') else
  if v == 0x1FCC then some ('\u0397', '\u0345') else
  if v == 0x1FCD then some ('\u1FBF', '\u0300') else
  if v == 0x1FCE then some ('\u1FBF', '\u0301') else
  if v == 0x1FCF then some ('\u1FBF', '\u0342') else
  none

def decompose_1FAD_1FCF (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FBC then decompose_1FAD_1FBA v else decompose_1FBC_1FCF v

def decompose_1FD0_1FE1 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FD0 then some ('\u03B9', '\u0306') else
  if v == 0x1FD1 then some ('\u03B9', '\u0304') else
  if v == 0x1FD2 then some ('\u03CA', '\u0300') else
  if v == 0x1FD6 then some ('\u03B9', '\u0342') else
  if v == 0x1FD7 then some ('\u03CA', '\u0342') else
  if v == 0x1FD8 then some ('\u0399', '\u0306') else
  if v == 0x1FD9 then some ('\u0399', '\u0304') else
  if v == 0x1FDA then some ('\u0399', '\u0300') else
  if v == 0x1FDD then some ('\u1FFE', '\u0300') else
  if v == 0x1FDE then some ('\u1FFE', '\u0301') else
  if v == 0x1FDF then some ('\u1FFE', '\u0342') else
  if v == 0x1FE0 then some ('\u03C5', '\u0306') else
  if v == 0x1FE1 then some ('\u03C5', '\u0304') else
  none

def decompose_1FE2_1FF4 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FE2 then some ('\u03CB', '\u0300') else
  if v == 0x1FE4 then some ('\u03C1', '\u0313') else
  if v == 0x1FE5 then some ('\u03C1', '\u0314') else
  if v == 0x1FE6 then some ('\u03C5', '\u0342') else
  if v == 0x1FE7 then some ('\u03CB', '\u0342') else
  if v == 0x1FE8 then some ('\u03A5', '\u0306') else
  if v == 0x1FE9 then some ('\u03A5', '\u0304') else
  if v == 0x1FEA then some ('\u03A5', '\u0300') else
  if v == 0x1FEC then some ('\u03A1', '\u0314') else
  if v == 0x1FED then some ('\u00A8', '\u0300') else
  if v == 0x1FF2 then some ('\u1F7C', '\u0345') else
  if v == 0x1FF3 then some ('\u03C9', '\u0345') else
  if v == 0x1FF4 then some ('\u03CE', '\u0345') else
  none

def decompose_1FD0_1FF4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FE2 then decompose_1FD0_1FE1 v else decompose_1FE2_1FF4 v

def decompose_1FAD_1FF4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FD0 then decompose_1FAD_1FCF v else decompose_1FD0_1FF4 v

def decompose_1FF6_2209 (v : UInt32) : Option (Char × Char) :=
  if v == 0x1FF6 then some ('\u03C9', '\u0342') else
  if v == 0x1FF7 then some ('\u1FF6', '\u0345') else
  if v == 0x1FF8 then some ('\u039F', '\u0300') else
  if v == 0x1FFA then some ('\u03A9', '\u0300') else
  if v == 0x1FFC then some ('\u03A9', '\u0345') else
  if v == 0x219A then some ('\u2190', '\u0338') else
  if v == 0x219B then some ('\u2192', '\u0338') else
  if v == 0x21AE then some ('\u2194', '\u0338') else
  if v == 0x21CD then some ('\u21D0', '\u0338') else
  if v == 0x21CE then some ('\u21D4', '\u0338') else
  if v == 0x21CF then some ('\u21D2', '\u0338') else
  if v == 0x2204 then some ('\u2203', '\u0338') else
  if v == 0x2209 then some ('\u2208', '\u0338') else
  none

def decompose_220C_2270 (v : UInt32) : Option (Char × Char) :=
  if v == 0x220C then some ('\u220B', '\u0338') else
  if v == 0x2224 then some ('\u2223', '\u0338') else
  if v == 0x2226 then some ('\u2225', '\u0338') else
  if v == 0x2241 then some ('\u223C', '\u0338') else
  if v == 0x2244 then some ('\u2243', '\u0338') else
  if v == 0x2247 then some ('\u2245', '\u0338') else
  if v == 0x2249 then some ('\u2248', '\u0338') else
  if v == 0x2260 then some ('\u003D', '\u0338') else
  if v == 0x2262 then some ('\u2261', '\u0338') else
  if v == 0x226D then some ('\u224D', '\u0338') else
  if v == 0x226E then some ('\u003C', '\u0338') else
  if v == 0x226F then some ('\u003E', '\u0338') else
  if v == 0x2270 then some ('\u2264', '\u0338') else
  none

def decompose_1FF6_2270 (v : UInt32) : Option (Char × Char) :=
  if v < 0x220C then decompose_1FF6_2209 v else decompose_220C_2270 v

def decompose_2271_22AD (v : UInt32) : Option (Char × Char) :=
  if v == 0x2271 then some ('\u2265', '\u0338') else
  if v == 0x2274 then some ('\u2272', '\u0338') else
  if v == 0x2275 then some ('\u2273', '\u0338') else
  if v == 0x2278 then some ('\u2276', '\u0338') else
  if v == 0x2279 then some ('\u2277', '\u0338') else
  if v == 0x2280 then some ('\u227A', '\u0338') else
  if v == 0x2281 then some ('\u227B', '\u0338') else
  if v == 0x2284 then some ('\u2282', '\u0338') else
  if v == 0x2285 then some ('\u2283', '\u0338') else
  if v == 0x2288 then some ('\u2286', '\u0338') else
  if v == 0x2289 then some ('\u2287', '\u0338') else
  if v == 0x22AC then some ('\u22A2', '\u0338') else
  if v == 0x22AD then some ('\u22A8', '\u0338') else
  none

def decompose_22AE_105E4 (v : UInt32) : Option (Char × Char) :=
  if v == 0x22AE then some ('\u22A9', '\u0338') else
  if v == 0x22AF then some ('\u22AB', '\u0338') else
  if v == 0x22E0 then some ('\u227C', '\u0338') else
  if v == 0x22E1 then some ('\u227D', '\u0338') else
  if v == 0x22E2 then some ('\u2291', '\u0338') else
  if v == 0x22E3 then some ('\u2292', '\u0338') else
  if v == 0x22EA then some ('\u22B2', '\u0338') else
  if v == 0x22EB then some ('\u22B3', '\u0338') else
  if v == 0x22EC then some ('\u22B4', '\u0338') else
  if v == 0x22ED then some ('\u22B5', '\u0338') else
  if v == 0x2ADC then some ('\u2ADD', '\u0338') else
  if v == 0x105C9 then some ('𐗒', '\u0307') else
  if v == 0x105E4 then some ('𐗚', '\u0307') else
  none

def decompose_2271_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x22AE then decompose_2271_22AD v else decompose_22AE_105E4 v

def decompose_1FF6_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x2271 then decompose_1FF6_2270 v else decompose_2271_105E4 v

def decompose_1FAD_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FF6 then decompose_1FAD_1FF4 v else decompose_1FF6_105E4 v

def decompose_1F35_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1FAD then decompose_1F35_1FAC v else decompose_1FAD_105E4 v

def decompose_1E57_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1F35 then decompose_1E57_1F34 v else decompose_1F35_105E4 v

def decompose_00C0_105E4 (v : UInt32) : Option (Char × Char) :=
  if v < 0x1E57 then decompose_00C0_1E56 v else decompose_1E57_105E4 v

/--
The letter and the combining diacritical mark that a character decomposes to canonically.

The letter can itself be a composed character.
-/
public def decompose? (c : Char) : Option (Char × Char) := decompose_00C0_105E4 c.val
