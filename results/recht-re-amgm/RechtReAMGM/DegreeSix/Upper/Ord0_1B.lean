-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem ord0_1_7 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 7 = true := by decide +kernel

theorem ord0_1_8 :
    certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts 8 = true := by decide +kernel

theorem ord0_1_degree :
    degLE f0_1.ts.length m0_1 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
