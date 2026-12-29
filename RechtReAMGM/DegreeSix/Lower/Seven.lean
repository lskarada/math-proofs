-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Lower.Elementary

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData

theorem f0_2_ok : f0_2.ok = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
