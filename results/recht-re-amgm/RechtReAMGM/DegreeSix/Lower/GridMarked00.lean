module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm00_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 0 0 1 0 = true := by decide +kernel
theorem gm00_end : doneSlices (rgsFrom (0 + 0) 1) 1 1 = true := by decide +kernel
theorem gm01_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 0 1 2 0 = true := by decide +kernel
theorem gm01_end : doneSlices (rgsFrom (0 + 1) 1) 2 1 = true := by decide +kernel
theorem gm02_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 0 2 5 0 = true := by decide +kernel
theorem gm02_end : doneSlices (rgsFrom (0 + 2) 1) 5 1 = true := by decide +kernel
theorem gm03_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 0 3 15 0 = true := by decide +kernel
theorem gm03_end : doneSlices (rgsFrom (0 + 3) 1) 15 1 = true := by decide +kernel
theorem gm10_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 0 2 0 = true := by decide +kernel
theorem gm10_end : doneSlices (rgsFrom (1 + 0) 1) 2 1 = true := by decide +kernel
theorem gm11_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 1 5 0 = true := by decide +kernel
theorem gm11_end : doneSlices (rgsFrom (1 + 1) 1) 5 1 = true := by decide +kernel
theorem gm12_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 2 15 0 = true := by decide +kernel
theorem gm12_end : doneSlices (rgsFrom (1 + 2) 1) 15 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
