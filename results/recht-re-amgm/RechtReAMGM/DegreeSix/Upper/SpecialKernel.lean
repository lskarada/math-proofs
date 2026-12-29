-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.BoxNull

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem special_kernel :
    Box.ker (Nat.pow 2 128) 23 m1_0 nullVec = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
