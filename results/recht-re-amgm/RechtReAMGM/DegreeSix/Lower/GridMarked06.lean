module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm23_8 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 3 21 8 = true := by decide +kernel
theorem gm23_9 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 3 21 9 = true := by decide +kernel
theorem gm23_end : doneSlices (rgsFrom (2 + 3) 1) 21 10 = true := by decide +kernel
theorem gm30_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 3 0 15 0 = true := by decide +kernel
theorem gm30_end : doneSlices (rgsFrom (3 + 0) 1) 15 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
