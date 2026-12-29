module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm32_9 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 3 2 21 9 = true := by decide +kernel
theorem gm32_end : doneSlices (rgsFrom (3 + 2) 1) 21 10 = true := by decide +kernel
theorem gm33_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 3 3 21 0 = true := by decide +kernel
theorem gm33_1 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 3 3 21 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
