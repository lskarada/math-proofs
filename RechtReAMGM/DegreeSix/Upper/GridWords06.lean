module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_10 : wordPart witness 7 40 10 = true := by decide +kernel
theorem gw7_11 : wordPart witness 7 40 11 = true := by decide +kernel
theorem gw7_12 : wordPart witness 7 40 12 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
