module

public import RechtReAMGM.DegreeSix.Lower.GridWords00
public import RechtReAMGM.DegreeSix.Lower.GridWords01
public import RechtReAMGM.DegreeSix.Lower.GridWords02
public import RechtReAMGM.DegreeSix.Lower.GridWords03
public import RechtReAMGM.DegreeSix.Lower.GridWords04
public import RechtReAMGM.DegreeSix.Lower.GridWords05
public import RechtReAMGM.DegreeSix.Lower.GridWords06
public import RechtReAMGM.DegreeSix.Lower.GridWords07
public import RechtReAMGM.DegreeSix.Lower.GridWords08
public import RechtReAMGM.DegreeSix.Lower.GridWords09
public import RechtReAMGM.DegreeSix.Lower.GridWordsPilot
public import RechtReAMGM.DegreeSix.Lower.GridPlain00
public import RechtReAMGM.DegreeSix.Lower.GridPlain01
public import RechtReAMGM.DegreeSix.Lower.GridPlain02
public import RechtReAMGM.DegreeSix.Lower.GridPlain03
public import RechtReAMGM.DegreeSix.Lower.GridPlain04
public import RechtReAMGM.DegreeSix.Lower.GridMarked00
public import RechtReAMGM.DegreeSix.Lower.GridMarked01
public import RechtReAMGM.DegreeSix.Lower.GridMarked02
public import RechtReAMGM.DegreeSix.Lower.GridMarked03
public import RechtReAMGM.DegreeSix.Lower.GridMarked04
public import RechtReAMGM.DegreeSix.Lower.GridMarked05
public import RechtReAMGM.DegreeSix.Lower.GridMarked06
public import RechtReAMGM.DegreeSix.Lower.GridMarked07
public import RechtReAMGM.DegreeSix.Lower.GridMarked08
public import RechtReAMGM.DegreeSix.Lower.GridMarked09
public import RechtReAMGM.DegreeSix.Lower.GridMarked10
public import RechtReAMGM.DegreeSix.Lower.GridMarked11
public import RechtReAMGM.DegreeSix.Lower.GridMarked12
public import RechtReAMGM.DegreeSix.Lower.GridMarked13
public import RechtReAMGM.DegreeSix.Lower.GridMarked14
public import RechtReAMGM.DegreeSix.Lower.GridMarked15
public import RechtReAMGM.DegreeSix.Lower.GridMarked16
public import RechtReAMGM.DegreeSix.Lower.GridMarked17
public import RechtReAMGM.DegreeSix.Lower.GridMarked18
public import RechtReAMGM.DegreeSix.Lower.GridMarked19
public import RechtReAMGM.DegreeSix.Lower.GridMarked20
public import RechtReAMGM.DegreeSix.Lower.GridMarked21
public import RechtReAMGM.DegreeSix.Lower.GridMarked22
public import RechtReAMGM.DegreeSix.Lower.GridMarked23
public import RechtReAMGM.DegreeSix.Lower.GridMarked24
public import RechtReAMGM.DegreeSix.Lower.GridMarkedPilot
public import RechtReAMGM.DegreeSix.SlicesSound
public import RechtReAMGM.DegreeSix.PartsSound

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw0 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 0) = true :=
  words_of_parts (W := witness) gw0_end
    (every0 (wordPart witness 0 1)
      |>.next gw0_0)

theorem gw1 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 1) = true :=
  words_of_parts (W := witness) gw1_end
    (every0 (wordPart witness 1 1)
      |>.next gw1_0)

theorem gw2 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 2) = true :=
  words_of_parts (W := witness) gw2_end
    (every0 (wordPart witness 2 2)
      |>.next gw2_0)

theorem gw3 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 3) = true :=
  words_of_parts (W := witness) gw3_end
    (every0 (wordPart witness 3 5)
      |>.next gw3_0)

theorem gw4 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 4) = true :=
  words_of_parts (W := witness) gw4_end
    (every0 (wordPart witness 4 15)
      |>.next gw4_0)

theorem gw5 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 5) = true :=
  words_of_parts (W := witness) gw5_end
    (every0 (wordPart witness 5 40)
      |>.next gw5_0 |>.next gw5_1)

theorem gw6 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 6) = true :=
  words_of_parts (W := witness) gw6_end
    (every0 (wordPart witness 6 40)
      |>.next gw6_0 |>.next gw6_1 |>.next gw6_2 |>.next gw6_3 |>.next gw6_4
      |>.next gw6_5)

theorem gw7 : wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS 7) = true :=
  words_of_parts (W := witness) gw7_end
    (every0 (wordPart witness 7 40)
      |>.next gw7_0 |>.next gw7_1 |>.next gw7_2 |>.next gw7_3 |>.next gw7_4
      |>.next gw7_5 |>.next gw7_6 |>.next gw7_7 |>.next gw7_8 |>.next gw7_9
      |>.next gw7_10 |>.next gw7_11 |>.next gw7_12 |>.next gw7_13 |>.next gw7_14
      |>.next gw7_15 |>.next gw7_16 |>.next gw7_17 |>.next gw7_18 |>.next gw7_19
      |>.next gw7_20 |>.next gw7_21)

theorem words_ok : wordGrid witness.t₀ witness.t₁ witness.Q witness.R = true :=
  words_of_every (W := witness)
    (every0 (fun l => wordsAll witness.t₀ witness.t₁ 3 6 witness.Q witness.R (allRGS l))
      |>.next gw0 |>.next gw1 |>.next gw2 |>.next gw3 |>.next gw4
      |>.next gw5 |>.next gw6 |>.next gw7)

theorem gu00 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + 0) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 0) gu00_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 0 0 1)
      |>.next gu00_0)

theorem gu01 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + 1) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 1) gu01_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 0 1 1)
      |>.next gu01_0)

theorem gu02 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + 2) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 2) gu02_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 0 2 2)
      |>.next gu02_0)

theorem gu03 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + 3) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 3) gu03_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 0 3 5)
      |>.next gu03_0)

theorem gRow0_0 : (List.range 4).all (fun j =>
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + j) 0)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 0 (rgsFrom (0 + j) 0))
      |>.next gu00 |>.next gu01 |>.next gu02 |>.next gu03)

theorem gu10 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + 0) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 0) gu10_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 1 0 1)
      |>.next gu10_0)

theorem gu11 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + 1) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 1) gu11_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 1 1 2)
      |>.next gu11_0)

theorem gu12 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + 2) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 2) gu12_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 1 2 5)
      |>.next gu12_0)

theorem gu13 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + 3) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 3) gu13_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 1 3 15)
      |>.next gu13_0)

theorem gRow0_1 : (List.range 4).all (fun j =>
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + j) 0)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 1 (rgsFrom (1 + j) 0))
      |>.next gu10 |>.next gu11 |>.next gu12 |>.next gu13)

theorem gu20 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + 0) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 0) gu20_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 2 0 2)
      |>.next gu20_0)

theorem gu21 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + 1) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 1) gu21_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 2 1 5)
      |>.next gu21_0)

theorem gu22 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + 2) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 2) gu22_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 2 2 15)
      |>.next gu22_0)

theorem gu23 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + 3) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 3) gu23_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 2 3 22)
      |>.next gu23_0 |>.next gu23_1 |>.next gu23_2)

theorem gRow0_2 : (List.range 4).all (fun j =>
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + j) 0)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 2 (rgsFrom (2 + j) 0))
      |>.next gu20 |>.next gu21 |>.next gu22 |>.next gu23)

theorem gu30 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + 0) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 0) gu30_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 3 0 5)
      |>.next gu30_0)

theorem gu31 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + 1) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 1) gu31_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 3 1 15)
      |>.next gu31_0)

theorem gu32 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + 2) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 2) gu32_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 3 2 22)
      |>.next gu32_0 |>.next gu32_1 |>.next gu32_2)

theorem gu33 :
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + 3) 0) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 3) gu33_end
    (every0 (framePart (Nat.pow 2 128) witness.t₀ witness.D₀
            (witness.a.map NamedFam.fam) 8 0 3 3 22)
      |>.next gu33_0 |>.next gu33_1 |>.next gu33_2 |>.next gu33_3 |>.next gu33_4
      |>.next gu33_5 |>.next gu33_6 |>.next gu33_7 |>.next gu33_8 |>.next gu33_9)

theorem gRow0_3 : (List.range 4).all (fun j =>
    starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + j) 0)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 3 (rgsFrom (3 + j) 0))
      |>.next gu30 |>.next gu31 |>.next gu32 |>.next gu33)

theorem frame0_ok : frameGrid witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 = true :=
  frames_of_every
    (every0 (fun i => (List.range 4).all fun j =>
        starAll witness.t₀ witness.D₀ (witness.a.map NamedFam.fam) 8 0 i (rgsFrom (i + j) 0))
      |>.next gRow0_0 |>.next gRow0_1 |>.next gRow0_2 |>.next gRow0_3)

theorem gm00 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + 0) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 0) gm00_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 0 0 1)
      |>.next gm00_0)

theorem gm01 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + 1) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 1) gm01_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 0 1 2)
      |>.next gm01_0)

theorem gm02 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + 2) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 2) gm02_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 0 2 5)
      |>.next gm02_0)

theorem gm03 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + 3) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 0) (j := 3) gm03_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 0 3 15)
      |>.next gm03_0)

theorem gRow1_0 : (List.range 4).all (fun j =>
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + j) 1)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 0 (rgsFrom (0 + j) 1))
      |>.next gm00 |>.next gm01 |>.next gm02 |>.next gm03)

theorem gm10 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + 0) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 0) gm10_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 1 0 2)
      |>.next gm10_0)

theorem gm11 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + 1) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 1) gm11_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 1 1 5)
      |>.next gm11_0)

theorem gm12 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + 2) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 2) gm12_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 1 2 15)
      |>.next gm12_0)

theorem gm13 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + 3) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 1) (j := 3) gm13_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 1 3 21)
      |>.next gm13_0 |>.next gm13_1 |>.next gm13_2)

theorem gRow1_1 : (List.range 4).all (fun j =>
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + j) 1)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 1 (rgsFrom (1 + j) 1))
      |>.next gm10 |>.next gm11 |>.next gm12 |>.next gm13)

theorem gm20 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + 0) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 0) gm20_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 2 0 5)
      |>.next gm20_0)

theorem gm21 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + 1) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 1) gm21_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 2 1 15)
      |>.next gm21_0)

theorem gm22 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + 2) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 2) gm22_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 2 2 21)
      |>.next gm22_0 |>.next gm22_1 |>.next gm22_2)

theorem gm23 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + 3) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 2) (j := 3) gm23_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 2 3 21)
      |>.next gm23_0 |>.next gm23_1 |>.next gm23_2 |>.next gm23_3 |>.next gm23_4
      |>.next gm23_5 |>.next gm23_6 |>.next gm23_7 |>.next gm23_8 |>.next gm23_9)

theorem gRow1_2 : (List.range 4).all (fun j =>
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + j) 1)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 2 (rgsFrom (2 + j) 1))
      |>.next gm20 |>.next gm21 |>.next gm22 |>.next gm23)

theorem gm30 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + 0) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 0) gm30_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 3 0 15)
      |>.next gm30_0)

theorem gm31 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + 1) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 1) gm31_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 3 1 21)
      |>.next gm31_0 |>.next gm31_1 |>.next gm31_2)

theorem gm32 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + 2) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 2) gm32_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 3 2 21)
      |>.next gm32_0 |>.next gm32_1 |>.next gm32_2 |>.next gm32_3 |>.next gm32_4
      |>.next gm32_5 |>.next gm32_6 |>.next gm32_7 |>.next gm32_8 |>.next gm32_9)

theorem gm33 :
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + 3) 1) = true :=
  frames_of_parts (b := (Nat.pow 2 128)) (i := 3) (j := 3) gm33_end
    (every0 (framePart (Nat.pow 2 128) witness.t₁ witness.D₁
            (witness.b.map NamedFam.fam) 8 1 3 3 21)
      |>.next gm33_0 |>.next gm33_1 |>.next gm33_2 |>.next gm33_3 |>.next gm33_4
      |>.next gm33_5 |>.next gm33_6 |>.next gm33_7 |>.next gm33_8 |>.next gm33_9
      |>.next gm33_10 |>.next gm33_11 |>.next gm33_12 |>.next gm33_13 |>.next gm33_14
      |>.next gm33_15 |>.next gm33_16 |>.next gm33_17 |>.next gm33_18 |>.next gm33_19
      |>.next gm33_20 |>.next gm33_21 |>.next gm33_22 |>.next gm33_23 |>.next gm33_24
      |>.next gm33_25 |>.next gm33_26 |>.next gm33_27 |>.next gm33_28 |>.next gm33_29
      |>.next gm33_30 |>.next gm33_31 |>.next gm33_32 |>.next gm33_33 |>.next gm33_34
      |>.next gm33_35 |>.next gm33_36 |>.next gm33_37 |>.next gm33_38 |>.next gm33_39
      |>.next gm33_40 |>.next gm33_41)

theorem gRow1_3 : (List.range 4).all (fun j =>
    starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + j) 1)) = true :=
  row_of_every
    (every0 (fun j =>
        starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 3 (rgsFrom (3 + j) 1))
      |>.next gm30 |>.next gm31 |>.next gm32 |>.next gm33)

theorem frame1_ok : frameGrid witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 = true :=
  frames_of_every
    (every0 (fun i => (List.range 4).all fun j =>
        starAll witness.t₁ witness.D₁ (witness.b.map NamedFam.fam) 8 1 i (rgsFrom (i + j) 1))
      |>.next gRow1_0 |>.next gRow1_1 |>.next gRow1_2 |>.next gRow1_3)

end RechtReAMGM.DegreeSix.Lower.CertData
