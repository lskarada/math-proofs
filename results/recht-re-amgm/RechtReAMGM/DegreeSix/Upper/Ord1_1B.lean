-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_1_3 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 3 = true := by decide +kernel

theorem ord1_1_4 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 4 = true := by decide +kernel

theorem ord1_1_5 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 5 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
