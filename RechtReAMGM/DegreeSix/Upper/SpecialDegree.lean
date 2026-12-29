-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.BoxShift

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem special_degree :
    degLE f1_0.ts.length (Box.shifted (Nat.pow 2 127) (minorMat m1_0)) = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
