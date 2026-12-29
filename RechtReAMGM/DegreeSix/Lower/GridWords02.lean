module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw6_4 : wordPart witness 6 40 4 = true := by decide +kernel
theorem gw6_5 : wordPart witness 6 40 5 = true := by decide +kernel
theorem gw6_end : doneSlices (allRGS 6) 40 6 = true := by decide +kernel
theorem gw7_0 : wordPart witness 7 40 0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
