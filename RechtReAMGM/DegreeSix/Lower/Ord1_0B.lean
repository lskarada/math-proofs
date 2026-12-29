-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_0_3 :
    certAt (Nat.pow 2 127) 23 m1_0 f1_0.ts 3 = true := by decide +kernel

theorem ord1_0_4 :
    certAt (Nat.pow 2 127) 23 m1_0 f1_0.ts 4 = true := by decide +kernel

theorem ord1_0_5 :
    certAt (Nat.pow 2 127) 23 m1_0 f1_0.ts 5 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
