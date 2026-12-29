-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Elementary

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData

theorem f0_2_ok : f0_2.ok = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
