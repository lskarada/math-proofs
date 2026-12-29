module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm13_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 3 21 0 = true := by decide +kernel
theorem gm13_1 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 3 21 1 = true := by decide +kernel
theorem gm13_2 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 1 3 21 2 = true := by decide +kernel
theorem gm13_end : doneSlices (rgsFrom (1 + 3) 1) 21 3 = true := by decide +kernel
theorem gm20_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 8 1 2 0 5 0 = true := by decide +kernel
theorem gm20_end : doneSlices (rgsFrom (2 + 0) 1) 5 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
