module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Slices

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem gw0_0 : wordPart witness 0 1 0 = true := by decide +kernel
theorem gw0_end : doneSlices (allRGS 0) 1 1 = true := by decide +kernel
theorem gw1_0 : wordPart witness 1 1 0 = true := by decide +kernel
theorem gw1_end : doneSlices (allRGS 1) 1 1 = true := by decide +kernel
theorem gw2_0 : wordPart witness 2 2 0 = true := by decide +kernel
theorem gw2_end : doneSlices (allRGS 2) 2 1 = true := by decide +kernel
theorem gw3_0 : wordPart witness 3 5 0 = true := by decide +kernel
theorem gw3_end : doneSlices (allRGS 3) 5 1 = true := by decide +kernel
theorem gw4_0 : wordPart witness 4 15 0 = true := by decide +kernel
theorem gw4_end : doneSlices (allRGS 4) 15 1 = true := by decide +kernel
theorem gw5_0 : wordPart witness 5 40 0 = true := by decide +kernel
theorem gw5_1 : wordPart witness 5 40 1 = true := by decide +kernel
theorem gw5_end : doneSlices (allRGS 5) 40 2 = true := by decide +kernel
theorem gw6_0 : wordPart witness 6 40 0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
