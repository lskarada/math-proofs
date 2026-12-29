module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_4 : wordPart witness 7 40 4 = true := by decide +kernel
theorem gw7_5 : wordPart witness 7 40 5 = true := by decide +kernel
theorem gw7_6 : wordPart witness 7 40 6 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
