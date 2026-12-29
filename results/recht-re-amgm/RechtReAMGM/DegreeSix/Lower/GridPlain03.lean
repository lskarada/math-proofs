module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gu33_2 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 3 22 2 = true := by decide +kernel
theorem gu33_3 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 3 22 3 = true := by decide +kernel
theorem gu33_4 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 3 22 4 = true := by decide +kernel
theorem gu33_5 : framePart (Nat.pow 2 128) witness.t₀ witness.D₀
    (witness.a.map NamedFam.fam) 8 0 3 3 22 5 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
