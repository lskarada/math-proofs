module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw7_21 : wordPart witness 7 40 21 = true := by decide +kernel
theorem gw7_end : doneSlices (allRGS 7) 40 22 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
