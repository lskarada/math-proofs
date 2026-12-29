module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_16 : wordPart witness 7 40 16 = true := by decide +kernel
theorem gw7_17 : wordPart witness 7 40 17 = true := by decide +kernel
theorem gw7_18 : wordPart witness 7 40 18 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
