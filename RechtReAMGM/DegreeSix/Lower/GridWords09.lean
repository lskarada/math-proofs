module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_19 : wordPart witness 7 40 19 = true := by decide +kernel
theorem gw7_20 : wordPart witness 7 40 20 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
