module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_7 : wordPart witness 7 40 7 = true := by decide +kernel
theorem gw7_8 : wordPart witness 7 40 8 = true := by decide +kernel
theorem gw7_9 : wordPart witness 7 40 9 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
