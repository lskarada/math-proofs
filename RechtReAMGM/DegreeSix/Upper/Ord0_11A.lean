-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord0_11_0 :
    certAt (Nat.pow 2 127) 7 m0_11 f0_11.ts 0 = true := by decide +kernel

theorem ord0_11_1 :
    certAt (Nat.pow 2 127) 7 m0_11 f0_11.ts 1 = true := by decide +kernel

theorem ord0_11_2 :
    certAt (Nat.pow 2 127) 7 m0_11 f0_11.ts 2 = true := by decide +kernel

theorem ord0_11_3 :
    certAt (Nat.pow 2 127) 7 m0_11 f0_11.ts 3 = true := by decide +kernel

theorem ord0_11_degree :
    degLE f0_11.ts.length m0_11 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
