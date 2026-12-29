module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_1 : wordPart witness 7 40 1 = true := by decide +kernel
theorem gw7_2 : wordPart witness 7 40 2 = true := by decide +kernel
theorem gw7_3 : wordPart witness 7 40 3 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
