module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gm33_35 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 3 3 21 35 = true := by decide +kernel
theorem gm33_36 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 3 3 21 36 = true := by decide +kernel
theorem gm33_37 : framePart (Nat.pow 2 128) witness.t₁ witness.D₁
    (witness.b.map NamedFam.fam) 7 1 3 3 21 37 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
