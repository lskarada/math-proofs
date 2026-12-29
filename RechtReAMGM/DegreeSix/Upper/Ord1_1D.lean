-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_1_9 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 9 = true := by decide +kernel

theorem ord1_1_10 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 10 = true := by decide +kernel

theorem ord1_1_degree :
    degLE f1_1.ts.length m1_1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
