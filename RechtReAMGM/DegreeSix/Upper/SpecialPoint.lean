-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.CompactSDD

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem special_point :
    Box.sdd (Nat.pow 2 127) 22 (coefMat 0 (minorMat m1_0)) point = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
