module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gu23_1 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 3 22 1 = true := by decide +kernel
theorem gu23_2 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 2 3 22 2 = true := by decide +kernel
theorem gu23_end : doneSlices (rgsFrom (2 + 3) 0) 22 3 = true := by decide +kernel
theorem gu30_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 0 5 0 = true := by decide +kernel
theorem gu30_end : doneSlices (rgsFrom (3 + 0) 0) 5 1 = true := by decide +kernel
theorem gu31_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 1 15 0 = true := by decide +kernel
theorem gu31_end : doneSlices (rgsFrom (3 + 1) 0) 15 1 = true := by decide +kernel
theorem gu32_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 2 22 0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
