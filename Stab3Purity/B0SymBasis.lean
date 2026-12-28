module

public import Stab3Purity.B0Signatures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B0

/-! ### Part 5: Symmetric Basis `E_sym`, Covering Pairs, and `AvC3` Collapse -/

def symInfoTree : NatTree8 := (.node (.node (.node (.leaf 0) (.leaf 311504) (.leaf 795086) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 36882) (.leaf 344490) (.leaf 979422) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 69810) (.leaf 454878) (.leaf 1020402) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 102704) (.leaf 499956) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 151626) (.leaf 532824) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 184512) (.leaf 565686) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 217400) (.leaf 598470) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 250276) (.leaf 754032) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 4110) (.leaf 315602) (.leaf 799185) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 40980) (.leaf 348588) (.leaf 983520) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 73908) (.leaf 458980) (.leaf 1024500) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 106802) (.leaf 504138) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 155724) (.leaf 536928) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 188610) (.leaf 569784) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 221499) (.leaf 602568) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 254374) (.leaf 762236) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8254) (.leaf 319700) (.leaf 803282) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 45120) (.leaf 352686) (.leaf 987618) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 78006) (.leaf 463074) (.leaf 1028598) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 110996) (.leaf 508236) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 159822) (.leaf 541022) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 192710) (.leaf 573885) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 225596) (.leaf 729444) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 258473) (.leaf 766326) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 12416) (.leaf 323904) (.leaf 807380) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 49218) (.leaf 356784) (.leaf 991716) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 82104) (.leaf 471272) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 115094) (.leaf 512334) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 163976) (.leaf 545116) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 196805) (.leaf 577978) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 229694) (.leaf 733542) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 290958) (.leaf 770424) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 16560) (.leaf 328002) (.leaf 811479) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 53316) (.leaf 438486) (.leaf 995814) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 86202) (.leaf 479466) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 119192) (.leaf 516432) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 168074) (.leaf 549210) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 200904) (.leaf 582078) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 233884) (.leaf 737640) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 295056) (.leaf 774522) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 20776) (.leaf 332100) (.leaf 815579) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 57474) (.leaf 442584) (.leaf 999917) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 90410) (.leaf 483564) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 123290) (.leaf 520530) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 172172) (.leaf 553314) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 205003) (.leaf 586181) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 237982) (.leaf 741738) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 299154) (.leaf 782718) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 24978) (.leaf 336198) (.leaf 819672) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 61572) (.leaf 446682) (.leaf 1004015) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 94508) (.leaf 487666) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 143430) (.leaf 524628) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 176316) (.leaf 557490) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 209204) (.leaf 590272) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 242080) (.leaf 745842) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 303308) (.leaf 786890) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 32784) (.leaf 340296) (.leaf 975324) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 65670) (.leaf 450780) (.leaf 1016304) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 98606) (.leaf 491760) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 147528) (.leaf 528726) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 180414) (.leaf 561588) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 213302) (.leaf 594370) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 246179) (.leaf 749934) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 307406) (.leaf 790988) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def symK1Nat (s : ℕ) : ℕ := symInfoTree.get s / 4096
def symK2Nat (s : ℕ) : ℕ := (symInfoTree.get s / 2) % 2048
def symTSgnNat (s : ℕ) : Bool := symInfoTree.get s % 2 == 1
def nnzSymNat (s : ℕ) : ℕ := if symK1Nat s == symK2Nat s then rawCardNat (symK1Nat s) else 2 * rawCardNat (symK1Nat s)

def rawToSymTree : NatTree8 := (.node (.node (.node (.leaf 0) (.leaf 6) (.leaf 188) (.leaf 252) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 14) (.leaf 120) (.leaf 204) (.leaf 268) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 30) (.leaf 136) (.leaf 220) (.leaf 108) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 46) (.leaf 8) (.leaf 48) (.leaf 150) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 20) (.leaf 80) (.leaf 134) (.leaf 220) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 70) (.leaf 128) (.leaf 184) (.leaf 259) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 86) (.leaf 162) (.leaf 194) (.leaf 274) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 102) (.leaf 174) (.leaf 240) (.leaf 286) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 26) (.leaf 190) (.leaf 254) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 16) (.leaf 122) (.leaf 206) (.leaf 12) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 32) (.leaf 138) (.leaf 222) (.leaf 111) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 48) (.leaf 32) (.leaf 50) (.leaf 204) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 22) (.leaf 82) (.leaf 136) (.leaf 222) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 72) (.leaf 130) (.leaf 186) (.leaf 260) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 88) (.leaf 164) (.leaf 202) (.leaf 276) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 104) (.leaf 172) (.leaf 236) (.leaf 288) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 4) (.leaf 28) (.leaf 192) (.leaf 256) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 18) (.leaf 124) (.leaf 208) (.leaf 52) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 34) (.leaf 140) (.leaf 224) (.leaf 112) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 50) (.leaf 34) (.leaf 92) (.leaf 206) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 24) (.leaf 87) (.leaf 138) (.leaf 219) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 74) (.leaf 132) (.leaf 188) (.leaf 262) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 90) (.leaf 162) (.leaf 228) (.leaf 278) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 106) (.leaf 176) (.leaf 242) (.leaf 290) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6) (.leaf 30) (.leaf 194) (.leaf 258) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 20) (.leaf 126) (.leaf 210) (.leaf 54) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 36) (.leaf 142) (.leaf 226) (.leaf 114) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 52) (.leaf 36) (.leaf 94) (.leaf 208) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 60) (.leaf 84) (.leaf 140) (.leaf 224) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 76) (.leaf 152) (.leaf 190) (.leaf 265) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 92) (.leaf 166) (.leaf 230) (.leaf 280) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 108) (.leaf 178) (.leaf 244) (.leaf 292) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8) (.leaf 70) (.leaf 196) (.leaf 260) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 22) (.leaf 128) (.leaf 212) (.leaf 56) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 38) (.leaf 144) (.leaf 10) (.leaf 117) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 54) (.leaf 38) (.leaf 96) (.leaf 210) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 62) (.leaf 88) (.leaf 142) (.leaf 226) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 78) (.leaf 154) (.leaf 192) (.leaf 268) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 94) (.leaf 166) (.leaf 232) (.leaf 282) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 110) (.leaf 180) (.leaf 246) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 10) (.leaf 72) (.leaf 198) (.leaf 262) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 24) (.leaf 130) (.leaf 214) (.leaf 58) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 40) (.leaf 146) (.leaf 42) (.leaf 144) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 56) (.leaf 40) (.leaf 99) (.leaf 214) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 91) (.leaf 178) (.leaf 252) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 80) (.leaf 156) (.leaf 200) (.leaf 267) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 168) (.leaf 234) (.leaf 284) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 112) (.leaf 182) (.leaf 248) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 12) (.leaf 74) (.leaf 200) (.leaf 264) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 26) (.leaf 132) (.leaf 216) (.leaf 104) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 42) (.leaf 148) (.leaf 44) (.leaf 146) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 58) (.leaf 76) (.leaf 100) (.leaf 213) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 66) (.leaf 124) (.leaf 180) (.leaf 254) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 82) (.leaf 158) (.leaf 198) (.leaf 270) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 98) (.leaf 170) (.leaf 236) (.leaf 283) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 114) (.leaf 184) (.leaf 242) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 2) (.leaf 118) (.leaf 202) (.leaf 266) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 28) (.leaf 134) (.leaf 218) (.leaf 106) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 44) (.leaf 150) (.leaf 46) (.leaf 148) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 4) (.leaf 78) (.leaf 102) (.leaf 216) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 68) (.leaf 126) (.leaf 182) (.leaf 256) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 84) (.leaf 160) (.leaf 196) (.leaf 272) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 100) (.leaf 172) (.leaf 238) (.leaf 285) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 116) (.leaf 186) (.leaf 250) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def rawToSymNat (k : ℕ) : ℕ := rawToSymTree.get k / 2
def rawToSymSgn (k : ℕ) : Bool := rawToSymTree.get k % 2 == 1

def twitTree : Tree8 (List ℕ) := (.node (.node (.node (.leaf []) (.leaf [8]) (.leaf [1, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [6]) (.leaf [0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [2, 0]) (.leaf [0, 7, 6, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [6, 8, 6]) (.leaf [10, 6, 0, 6, 4, 5, 7, 4, 5, 7, 6, 8, 6, 4, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [9, 11, 4, 7, 8, 4, 7, 8]) (.leaf [7, 10, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [9, 11, 4, 9, 4, 9]) (.leaf [8, 3, 6, 11, 8, 10, 3, 6, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1]) (.leaf [6, 2, 9, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [10, 6]) (.leaf [10, 2, 6, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf []) (.leaf [7, 10, 4, 9, 4, 5, 7]) (.leaf [6, 0, 3, 6, 11, 3, 6, 11, 3, 6, 11, 8, 10, 3, 6, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [6, 8, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 2, 11, 7]) (.leaf [0]) (.leaf [8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [6, 0]) (.leaf [0, 7, 6, 1, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [8, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [2, 0]) (.leaf [6, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [2, 0]) (.leaf [2, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 6, 0, 3]) (.leaf [6, 0, 7, 6, 8, 10, 3, 6, 11, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [2, 9, 0, 7, 5, 9, 7, 5, 9, 7, 5, 9, 8, 10]) (.leaf [8, 6, 1, 0, 3, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf []) (.leaf [0, 6]) (.leaf [7, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [8]) (.leaf [2, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [8]) (.leaf [9, 11, 0, 4, 9, 4, 9]) (.leaf [7, 6, 0, 7, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [6]) (.leaf [6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [11, 0]) (.leaf [8, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [11, 0, 4, 9, 4, 9]) (.leaf [6, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [10, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 7, 6]) (.leaf [1, 10, 2, 6, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf []) (.leaf []) (.leaf [8, 1, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [0, 7, 6]) (.leaf [6, 0, 3, 6, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [7, 10, 4, 9, 4, 5, 7]) (.leaf [9, 11, 8, 4, 9, 4, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [11, 0]) (.leaf [8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [10, 0, 1, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 6]) (.leaf [11, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [10, 0, 1, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9]) (.leaf [1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [1, 8, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf []) (.leaf [8, 0, 3]) (.leaf [7, 6, 0, 7, 5, 9, 8, 10, 7, 5, 9, 7, 5, 9, 7, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [7, 10, 4, 5, 6, 4, 5, 6, 4, 7, 8]) (.leaf []) (.leaf [4, 2, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 6]) (.leaf [11, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [8]) (.leaf [10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [0, 6, 1, 0, 3, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [9, 11, 8]) (.leaf [10, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [8]) (.leaf [8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [6, 8, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf []) (.leaf [0, 1]) (.leaf [7, 6, 1, 0, 3, 6, 11, 7, 5, 9, 3, 6, 11, 7, 5, 9, 3, 6, 11, 7, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [0]) (.leaf [7, 2, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [8, 2, 0, 6, 8, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 7, 6]) (.leaf [0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [7, 10, 3, 4, 2, 11, 7, 2, 11, 7, 2, 11, 7, 2, 11, 7, 3, 4]) (.leaf [10, 6, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [11, 0, 6, 4, 5, 7, 4, 5, 7, 6, 8, 6, 4, 9]) (.leaf [10, 6, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 3, 6, 11, 8, 10]) (.leaf [2, 6, 1, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [6, 8, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 2, 11, 7]) (.leaf [8, 3, 1, 0, 6, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))) (.node (.node (.leaf [8]) (.leaf [6, 8, 6]) (.leaf [1, 0, 7, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [6]) (.leaf [7, 6, 0]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [8]) (.leaf [9, 11, 7, 0, 4, 9, 4, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [0, 6, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf []) (.leaf [2, 9, 0, 7, 5, 9, 7, 5, 9, 7, 5, 9, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [2, 0]) (.leaf [8, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf []) (.leaf [8, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [6, 8, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 3, 4, 2, 11, 7, 2, 11, 7, 2, 11, 7]) (.leaf [9, 11, 4, 9, 4, 9]) (.leaf [6, 4, 2, 0, 3, 6, 11, 3, 6, 11, 3, 6, 11, 8, 10, 3, 6, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1]) (.leaf [6, 0, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [10, 6, 0, 3]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [0, 3, 6, 11, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [10, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 0, 3, 2, 5, 9]) (.leaf [0, 7, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [11, 0, 3, 6, 11]) (.leaf [8, 6, 0, 3, 2, 5, 9, 0, 3, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 2, 5, 9, 0, 3]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0]) (.leaf [8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []))))

def checkSymBasisPred (s : ℕ) : Bool :=
  let k1 := symK1Nat s; let k2 := symK2Nat s; let ts := symTSgnNat s; let tw := twitTree.get s
  decide (k1 < M_raw) && decide (k2 < M_raw) &&
  (rawToSymNat k1 == s) && (rawToSymSgn k1 == false) &&
  (if k1 == k2 then ts == false else (rawToSymNat k2 == s) && (rawToSymSgn k2 == ts)) &&
  (rawCardNat k1 == rawCardNat k2) &&
  (tw.all fun r => decide (r < nGens)) &&
  match applyWordNode tw (orbRepNat (rawOrbNat k1)) false, applyWordNode tw (rawRootUNat k1) false with
  | (p1, s1), (p2, s2) => (p1 == rawRootUNat k2) && (p2 == orbRepNat (rawOrbNat k2)) && (xor s1 s2 == ts)

def checkSymBasisChunk (q : ℕ) : Bool :=
  allRangePow2 6 (64 * q) (min M_sym (64 * (q + 1))) checkSymBasisPred

lemma checkSymBasis_0 : checkSymBasisChunk 0 = true := by rfl
lemma checkSymBasis_1 : checkSymBasisChunk 1 = true := by rfl
lemma checkSymBasis_2 : checkSymBasisChunk 2 = true := by rfl

lemma checkSymBasis_at (s : Fin M_sym) : checkSymBasisPred s.1 = true := by
  have hs := s.2; dsimp [M_sym] at hs
  have hall : ∀ q : Fin 3, checkSymBasisChunk q.1 = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; exact checkSymBasis_0
    · dsimp only [Fin.val_mk]; exact checkSymBasis_1
    · dsimp only [Fin.val_mk]; exact checkSymBasis_2
  have hchk : checkSymBasisChunk (s.1 / 64) = true := hall ⟨s.1 / 64, by omega⟩
  exact allRangePow2_spec 6 (64 * (s.1 / 64)) (min M_sym (64 * (s.1 / 64 + 1))) _ hchk s.1 (by omega) (by dsimp [M_sym]; omega) (by omega)

def checkRawToSym : Bool :=
  allRangePow2 8 0 M_raw (fun k =>
    let s := rawToSymNat k; let sm := rawToSymSgn k
    decide (s < M_sym) && ((k == symK1Nat s && sm == false) || (k == symK2Nat s && k != symK1Nat s && sm == symTSgnNat s)))

lemma checkRawToSym_true : checkRawToSym = true := by rfl

lemma symK1_lt (s : Fin M_sym) : symK1Nat s.1 < M_raw := by
  have h := checkSymBasis_at s; unfold checkSymBasisPred at h
  dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1

lemma symK2_lt (s : Fin M_sym) : symK2Nat s.1 < M_raw := by
  have h := checkSymBasis_at s; unfold checkSymBasisPred at h
  dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.2

def symK1 (s : Fin M_sym) : Fin M_raw := ⟨symK1Nat s.1, symK1_lt s⟩
def symK2 (s : Fin M_sym) : Fin M_raw := ⟨symK2Nat s.1, symK2_lt s⟩

lemma rawToSym_lt (k : Fin M_raw) : rawToSymNat k.1 < M_sym := by
  have h := allRangePow2_spec 8 0 M_raw _ checkRawToSym_true k.1 (Nat.zero_le _) k.2 (lt_of_lt_of_le k.2 (by decide))
  dsimp only at h; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1

def rawToSym (k : Fin M_raw) : Fin M_sym := ⟨rawToSymNat k.1, rawToSym_lt k⟩

lemma sym_twit_exists (s : Fin M_sym) :
    rawCardNat (symK1 s).1 = rawCardNat (symK2 s).1 ∧
    (symK1 s = symK2 s → symTSgnNat s.1 = false) ∧
    rawToSym (symK1 s) = s ∧ rawToSymSgn (symK1 s).1 = false ∧
    (symK1 s ≠ symK2 s → rawToSym (symK2 s) = s ∧ rawToSymSgn (symK2 s).1 = symTSgnNat s.1) ∧
    ∃ gt : G, act.perm gt (rawR (symK1 s)) = rawU (symK2 s) ∧
      act.perm gt (rawU (symK1 s)) = rawR (symK2 s) ∧
      xor (act.sgn gt (rawR (symK1 s))) (act.sgn gt (rawU (symK1 s))) = symTSgnNat s.1 := by
  have h := checkSymBasis_at s; unfold checkSymBasisPred at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hr1⟩, hs1⟩, hcond⟩, hcard⟩, hw⟩, ⟨hp1, hp2⟩, hsxor⟩ := h
  refine ⟨hcard, ?_, Fin.ext hr1, hs1, ?_, wordToGNat (twitTree.get s.1) hw, ?_, ?_, ?_⟩
  · intro heq; have hv : symK1Nat s.1 = symK2Nat s.1 := congr_arg Fin.val heq
    simp only [hv, ↓reduceIte, beq_iff_eq] at hcond; exact hcond
  · intro hne; have hv : symK1Nat s.1 ≠ symK2Nat s.1 := fun e => hne (Fin.ext e)
    simp only [hv, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨Fin.ext hcond.1, hcond.2⟩
  · have h1 := applyWordNode_spec (twitTree.get s.1) hw (rawR (symK1 s)) false
    exact Fin.ext (h1.1.symm.trans hp1)
  · have h2 := applyWordNode_spec (twitTree.get s.1) hw (rawU (symK1 s)) false
    exact Fin.ext (h2.1.symm.trans hp2)
  · have h1 := applyWordNode_spec (twitTree.get s.1) hw (rawR (symK1 s)) false
    have h2 := applyWordNode_spec (twitTree.get s.1) hw (rawU (symK1 s)) false
    simp only [Bool.false_xor] at h1 h2; rw [← h1.2, ← h2.2]; exact hsxor

lemma rawToSym_cases (k : Fin M_raw) :
    (k = symK1 (rawToSym k) ∧ rawToSymSgn k.1 = false) ∨
    (k = symK2 (rawToSym k) ∧ k ≠ symK1 (rawToSym k) ∧ rawToSymSgn k.1 = symTSgnNat (rawToSym k).1) := by
  have h := allRangePow2_spec 8 0 M_raw _ checkRawToSym_true k.1 (Nat.zero_le _) k.2 (lt_of_lt_of_le k.2 (by decide))
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  rcases h.2 with ⟨hk1, hs⟩ | ⟨⟨hk2, hne⟩, hs⟩
  · left; exact ⟨Fin.ext hk1, hs⟩
  · right; exact ⟨Fin.ext hk2, fun e => hne (congr_arg Fin.val e), hs⟩

noncomputable def E_sym (s : Fin M_sym) : Matrix (Fin N) (Fin N) ℝ :=
  if symK1 s = symK2 s then
    E_raw act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1)
  else
    E_raw act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1) +
    sgnReal (symTSgnNat s.1) • E_raw act (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK2 s).1)

lemma E_sym_isSymm (s : Fin M_sym) : (E_sym s).IsSymm := by
  obtain ⟨hcard, hts_eq, _, _, _, gt, hgt1, hgt2, hgts⟩ := sym_twit_exists s
  have htr1 := E_raw_transpose_eq act (rawR (symK1 s)) (rawU (symK1 s)) (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK1 s).1) gt hgt1 hgt2
  rw [hgts] at htr1
  unfold E_sym
  by_cases heq : symK1 s = symK2 s
  · simp only [heq, ↓reduceIte, Matrix.IsSymm]
    rw [heq] at htr1; rw [hts_eq heq] at htr1; simpa [sgnReal] using htr1
  · simp only [heq, ↓reduceIte, Matrix.IsSymm, orbitPair_transpose]
    have htr2 : (E_raw act (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK2 s).1))ᵀ =
        sgnReal (symTSgnNat s.1) • E_raw act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1) := by
      rw [← hcard]
      have h0 := congr_arg Matrix.transpose htr1
      rw [Matrix.transpose_transpose, Matrix.transpose_smul] at h0
      have h1 := congr_arg (sgnReal (symTSgnNat s.1) • ·) h0.symm
      rw [smul_smul, show sgnReal (symTSgnNat s.1) * sgnReal (symTSgnNat s.1) = 1 from by simpa [sq] using sgnReal_sq _, one_smul] at h1
      exact h1
    rw [htr1, htr2, hcard, smul_smul, show sgnReal (symTSgnNat s.1) * sgnReal (symTSgnNat s.1) = 1 from by simpa [sq] using sgnReal_sq _, one_smul, add_comm]

lemma E_sym_isEquiv (s : Fin M_sym) : IsEquivMat act (E_sym s) := by
  unfold E_sym; split_ifs
  · exact E_raw_isEquiv _ _ _ _
  · exact (E_raw_isEquiv _ _ _ _).add ((E_raw_isEquiv _ _ _ _).smul _)

lemma E_raw_mul_zero_of_ne {k₁ k₂ : Fin M_raw} (hne : k₁ ≠ k₂) (i j : Fin N) :
    E_raw act (rawR k₁) (rawU k₁) (rawCardNat k₁.1) i j *
    E_raw act (rawR k₂) (rawU k₂) (rawCardNat k₂.1) i j = 0 := by
  by_cases h1 : ∃ g : G, act.perm g (rawR k₁) = i ∧ act.perm g (rawU k₁) = j
  · obtain ⟨g1, h1r, h1u⟩ := h1
    have hnot2 : ¬∃ g : G, act.perm g (rawR k₂) = i ∧ act.perm g (rawU k₂) = j := by
      rintro ⟨g2, h2r, h2u⟩
      refine raw_disjoint hne (g2⁻¹ * g1) ⟨?_, ?_⟩
      · rw [act.perm_mul, h1r, ← h2r, act.perm_inv]
      · rw [act.perm_mul, h1u, ← h2u, act.perm_inv]
    rw [E_raw_eval_of_not_mem _ _ _ _ i j hnot2, mul_zero]
  · rw [E_raw_eval_of_not_mem _ _ _ _ i j h1, zero_mul]

lemma E_sym_disjoint {s₁ s₂ : Fin M_sym} (hne : s₁ ≠ s₂) (i j : Fin N) :
    E_sym s₁ i j * E_sym s₂ i j = 0 := by
  have h1 := sym_twit_exists s₁; have h2 := sym_twit_exists s₂
  have hne11 : symK1 s₁ ≠ symK1 s₂ := fun e => hne (by rw [← h1.2.2.1, ← h2.2.2.1, e])
  unfold E_sym
  split_ifs with c1 c2 c2
  · exact E_raw_mul_zero_of_ne hne11 i j
  · have hne12 : symK1 s₁ ≠ symK2 s₂ := fun e => hne (by rw [← h1.2.2.1, ← (h2.2.2.2.2.1 c2).1, e])
    simp only [orbitPair_apply, mul_add]
    rw [E_raw_mul_zero_of_ne hne11 i j, zero_add, ← mul_assoc, mul_comm _ (sgnReal _), mul_assoc, E_raw_mul_zero_of_ne hne12 i j, mul_zero]
  · have hne21 : symK2 s₁ ≠ symK1 s₂ := fun e => hne (by rw [← (h1.2.2.2.2.1 c1).1, ← h2.2.2.1, e])
    simp only [orbitPair_apply, add_mul]
    rw [E_raw_mul_zero_of_ne hne11 i j, zero_add, mul_assoc, E_raw_mul_zero_of_ne hne21 i j, mul_zero]
  · have hne12 : symK1 s₁ ≠ symK2 s₂ := fun e => hne (by rw [← h1.2.2.1, ← (h2.2.2.2.2.1 c2).1, e])
    have hne21 : symK2 s₁ ≠ symK1 s₂ := fun e => hne (by rw [← (h1.2.2.2.2.1 c1).1, ← h2.2.2.1, e])
    have hne22 : symK2 s₁ ≠ symK2 s₂ := fun e => hne (by rw [← (h1.2.2.2.2.1 c1).1, ← (h2.2.2.2.2.1 c2).1, e])
    simp only [orbitPair_apply]
    have e11 := E_raw_mul_zero_of_ne hne11 i j
    have e12 := E_raw_mul_zero_of_ne hne12 i j
    have e21 := E_raw_mul_zero_of_ne hne21 i j
    have e22 := E_raw_mul_zero_of_ne hne22 i j
    linear_combination e11 + sgnReal (symTSgnNat s₂.1) * e12 + sgnReal (symTSgnNat s₁.1) * e21 + (sgnReal (symTSgnNat s₁.1) * sgnReal (symTSgnNat s₂.1)) * e22

lemma E_sym_sq_sum (s : Fin M_sym) :
    ∑ i : Fin N, ∑ j : Fin N, (E_sym s i j) ^ 2 = (nnzSymNat s.1 : ℝ) := by
  have hcard := (sym_twit_exists s).1
  unfold E_sym nnzSymNat
  by_cases heq : symK1 s = symK2 s
  · have hv : (symK1Nat s.1 == symK2Nat s.1) = true := beq_iff_eq.mpr (congr_arg Fin.val heq)
    rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ite_eq_left_of_eq_true _ _ (eq_true hv)]
    exact E_raw_sq_sum act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1) (raw_hcons _) (raw_orb_card _)
  · have hv : (symK1Nat s.1 == symK2Nat s.1) = false := beq_false_of_ne (fun e => heq (Fin.ext e))
    rw [ite_eq_right_of_eq_false _ _ (eq_false heq), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hv]))]
    simp only [orbitPair_apply]
    have hterm : ∀ i j : Fin N,
        (E_raw act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1) i j +
         sgnReal (symTSgnNat s.1) * E_raw act (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK2 s).1) i j) ^ 2 =
        (E_raw act (rawR (symK1 s)) (rawU (symK1 s)) (rawCardNat (symK1 s).1) i j) ^ 2 +
        (E_raw act (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK2 s).1) i j) ^ 2 := by
      intro i j
      have h0 := E_raw_mul_zero_of_ne heq i j
      have hs2 : sgnReal (symTSgnNat s.1) ^ 2 = 1 := sgnReal_sq _
      linear_combination 2 * sgnReal (symTSgnNat s.1) * h0 + (E_raw act (rawR (symK2 s)) (rawU (symK2 s)) (rawCardNat (symK2 s).1) i j) ^ 2 * hs2
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [E_raw_sq_sum act _ _ _ (raw_hcons _) (raw_orb_card _),
        E_raw_sq_sum act _ _ _ (raw_hcons _) (raw_orb_card _), ← hcard]
    change (rawCardNat (symK1Nat s.1) : ℝ) + (rawCardNat (symK1Nat s.1) : ℝ) = ((2 * rawCardNat (symK1Nat s.1) : ℕ) : ℝ)
    push_cast; ring

noncomputable def matOf (c : Fin M_sym → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ s : Fin M_sym, c s • E_sym s

lemma matOf_isSymm (c : Fin M_sym → ℝ) : (matOf c).IsSymm := by
  unfold matOf Matrix.IsSymm
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.transpose_smul, E_sym_isSymm s]

lemma matOf_isEquiv (c : Fin M_sym → ℝ) : IsEquivMat act (matOf c) := by
  intro g i j; unfold matOf
  simp only [orbitCombination_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [E_sym_isEquiv s g i j]; ring

end Stab3Purity.B0
