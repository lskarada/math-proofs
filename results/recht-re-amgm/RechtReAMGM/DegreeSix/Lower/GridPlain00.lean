module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gu00_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 0 0 1 0 = true := by decide +kernel
theorem gu00_end : doneSlices (rgsFrom (0 + 0) 0) 1 1 = true := by decide +kernel
theorem gu01_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 0 1 1 0 = true := by decide +kernel
theorem gu01_end : doneSlices (rgsFrom (0 + 1) 0) 1 1 = true := by decide +kernel
theorem gu02_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 0 2 2 0 = true := by decide +kernel
theorem gu02_end : doneSlices (rgsFrom (0 + 2) 0) 2 1 = true := by decide +kernel
theorem gu03_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 0 3 5 0 = true := by decide +kernel
theorem gu03_end : doneSlices (rgsFrom (0 + 3) 0) 5 1 = true := by decide +kernel
theorem gu10_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 1 0 1 0 = true := by decide +kernel
theorem gu10_end : doneSlices (rgsFrom (1 + 0) 0) 1 1 = true := by decide +kernel
theorem gu11_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 1 1 2 0 = true := by decide +kernel
theorem gu11_end : doneSlices (rgsFrom (1 + 1) 0) 2 1 = true := by decide +kernel
theorem gu12_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 1 2 5 0 = true := by decide +kernel
theorem gu12_end : doneSlices (rgsFrom (1 + 2) 0) 5 1 = true := by decide +kernel
theorem gu13_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 1 3 15 0 = true := by decide +kernel
theorem gu13_end : doneSlices (rgsFrom (1 + 3) 0) 15 1 = true := by decide +kernel
theorem gu20_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 0 2 0 = true := by decide +kernel
theorem gu20_end : doneSlices (rgsFrom (2 + 0) 0) 2 1 = true := by decide +kernel
theorem gu21_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 1 5 0 = true := by decide +kernel
theorem gu21_end : doneSlices (rgsFrom (2 + 1) 0) 5 1 = true := by decide +kernel
theorem gu22_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 2 15 0 = true := by decide +kernel
theorem gu22_end : doneSlices (rgsFrom (2 + 2) 0) 15 1 = true := by decide +kernel
theorem gu23_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 3 22 0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
