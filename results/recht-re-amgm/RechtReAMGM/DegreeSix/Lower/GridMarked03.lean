module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm22_2 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 2 21 2 = true := by decide +kernel
theorem gm22_end : doneSlices (rgsFrom (2 + 2) 1) 21 3 = true := by decide +kernel
theorem gm23_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 3 21 0 = true := by decide +kernel
theorem gm23_1 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 3 21 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
