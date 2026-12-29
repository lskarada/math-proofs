module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm21_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 1 15 0 = true := by decide +kernel
theorem gm21_end : doneSlices (rgsFrom (2 + 1) 1) 15 1 = true := by decide +kernel
theorem gm22_0 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 2 21 0 = true := by decide +kernel
theorem gm22_1 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 2 21 1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
