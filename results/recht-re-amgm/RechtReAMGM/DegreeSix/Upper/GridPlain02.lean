module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gu32_1 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 2 22 1 = true := by decide +kernel
theorem gu32_2 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 2 22 2 = true := by decide +kernel
theorem gu32_end : doneSlices (rgsFrom (3 + 2) 0) 22 3 = true := by decide +kernel
theorem gu33_0 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 0 = true := by decide +kernel
theorem gu33_1 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
