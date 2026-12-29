module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gu33_6 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 6 = true := by decide +kernel
theorem gu33_7 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 7 = true := by decide +kernel
theorem gu33_8 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 8 = true := by decide +kernel
theorem gu33_9 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 7 0 3 3 22 9 = true := by decide +kernel
theorem gu33_end : doneSlices (rgsFrom (3 + 3) 0) 22 10 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
