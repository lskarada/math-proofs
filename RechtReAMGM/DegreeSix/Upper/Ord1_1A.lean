-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_1_0 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 0 = true := by decide +kernel

theorem ord1_1_1 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 1 = true := by decide +kernel

theorem ord1_1_2 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 2 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
