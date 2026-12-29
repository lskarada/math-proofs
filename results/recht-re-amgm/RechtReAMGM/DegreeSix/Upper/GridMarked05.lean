module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm23_5 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 3 21 5 = true := by decide +kernel
theorem gm23_6 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 3 21 6 = true := by decide +kernel
theorem gm23_7 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 2 3 21 7 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
