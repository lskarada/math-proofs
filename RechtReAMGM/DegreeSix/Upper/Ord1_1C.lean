-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord1_1_6 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 6 = true := by decide +kernel

theorem ord1_1_7 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 7 = true := by decide +kernel

theorem ord1_1_8 :
    certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts 8 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
