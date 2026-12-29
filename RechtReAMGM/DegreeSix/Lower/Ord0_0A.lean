-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Lower.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord0_0_0 :
    certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts 0 = true := by decide +kernel

theorem ord0_0_1 :
    certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts 1 = true := by decide +kernel

theorem ord0_0_2 :
    certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts 2 = true := by decide +kernel

theorem ord0_0_3 :
    certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts 3 = true := by decide +kernel

theorem ord0_0_4 :
    certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts 4 = true := by decide +kernel

theorem ord0_0_degree :
    degLE f0_0.ts.length m0_0 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Lower.CertData
