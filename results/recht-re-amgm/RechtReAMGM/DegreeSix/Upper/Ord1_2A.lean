-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_2_0 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 0 = true := by decide +kernel

theorem ord1_2_1 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 1 = true := by decide +kernel

theorem ord1_2_2 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 2 = true := by decide +kernel

theorem ord1_2_3 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 3 = true := by decide +kernel

theorem ord1_2_4 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 4 = true := by decide +kernel

theorem ord1_2_5 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 5 = true := by decide +kernel

theorem ord1_2_6 :
    certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts 6 = true := by decide +kernel

theorem ord1_2_degree :
    degLE f1_2.ts.length m1_2 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
