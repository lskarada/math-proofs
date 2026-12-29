module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw6_1 : wordPart witness 6 40 1 = true := by decide +kernel
theorem gw6_2 : wordPart witness 6 40 2 = true := by decide +kernel
theorem gw6_3 : wordPart witness 6 40 3 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
