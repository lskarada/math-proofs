-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_0_6 :
    certAt (Nat.pow 2 127) 23 m1_0 f1_0.ts 6 = true := by decide +kernel

theorem ord1_0_degree :
    degLE f1_0.ts.length m1_0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
