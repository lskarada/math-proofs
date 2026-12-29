module

public import RechtReAMGM.DegreeSix.Bilinear
public import RechtReAMGM.DegreeSix.Balanced

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

/-- Check diagonal dominance using one bounded integer per row of the congruence.
The additional width and magnitude guards justify exact recovery of all entries. -/
def sdd (h k : Nat) (C T : IMat) : Bool :=
  let packed := (transpose k T).map (action (Nat.mul 2 h) C T)
  C.length == k && C.all (fun r => r.length == k) && C == transpose k C &&
    T.length == k && T.all (fun r => r.length == k) && lowerPos T 0 &&
    packed.all (fun x => Nat.blt x.2 h) && rowsDD (packed.map (fun x => decode h k x.1)) 0

end RechtReAMGM.DegreeSix.Core.Box
