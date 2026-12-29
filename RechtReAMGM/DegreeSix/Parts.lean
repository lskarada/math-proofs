module

public import RechtReAMGM.DegreeSix.FiniteDefs
public import RechtReAMGM.DegreeSix.CompactSDD

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core

/-- A single coefficient and its corresponding congruence witness. -/
def certAt (h k : Nat) (M : PMat) (ts : List IMat) (r : Nat) : Bool :=
  Box.sdd h k (coefMat r M) (ts.getD r [])

end RechtReAMGM.DegreeSix.Core
