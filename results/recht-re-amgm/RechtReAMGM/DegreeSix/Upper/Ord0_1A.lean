-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord0_1_0 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 0 = true := by decide +kernel

theorem ord0_1_1 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 1 = true := by decide +kernel

theorem ord0_1_2 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 2 = true := by decide +kernel

theorem ord0_1_3 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 3 = true := by decide +kernel

theorem ord0_1_4 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 4 = true := by decide +kernel

theorem ord0_1_5 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 5 = true := by decide +kernel

theorem ord0_1_6 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 6 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
