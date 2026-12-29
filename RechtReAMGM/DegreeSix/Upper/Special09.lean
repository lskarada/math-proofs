-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness
public import RechtReAMGM.DegreeSix.Parts
public import RechtReAMGM.DegreeSix.BoxShift

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

theorem special_17 :
    certAt (Nat.pow 2 127) 22 (Box.shifted (Nat.pow 2 127) (minorMat m1_0))
      f1_0.ts 17 = true := by decide +kernel

theorem special_18 :
    certAt (Nat.pow 2 127) 22 (Box.shifted (Nat.pow 2 127) (minorMat m1_0))
      f1_0.ts 18 = true := by decide +kernel

end RechtReAMGM.DegreeSix.Upper.CertData
