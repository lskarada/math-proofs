module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_13 : wordPart witness 7 40 13 = true := by decide +kernel
theorem gw7_14 : wordPart witness 7 40 14 = true := by decide +kernel
theorem gw7_15 : wordPart witness 7 40 15 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
