-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_11_0 :
    certAt (Nat.pow 2 127) 10 m1_11 f1_11.ts 0 = true := by decide +kernel

theorem ord1_11_1 :
    certAt (Nat.pow 2 127) 10 m1_11 f1_11.ts 1 = true := by decide +kernel

theorem ord1_11_2 :
    certAt (Nat.pow 2 127) 10 m1_11 f1_11.ts 2 = true := by decide +kernel

theorem ord1_11_3 :
    certAt (Nat.pow 2 127) 10 m1_11 f1_11.ts 3 = true := by decide +kernel

theorem ord1_11_degree :
    degLE f1_11.ts.length m1_11 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
