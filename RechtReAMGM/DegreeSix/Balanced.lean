module

public import RechtReAMGM.DegreeSix.Kronecker

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

/-- Read exactly `k` base-`2h` digits, constant term first.
Shifting by `h` before Euclidean division selects digits in `[-h, h)` for positive `h`. -/
def decode (h k : Nat) (x : Int) : ZPoly :=
  match k with
  | 0 => []
  | n + 1 =>
    let y := Int.add x (Int.ofNat h)
    let b := Int.ofNat (Nat.mul 2 h)
    Int.sub (Int.emod y b) (Int.ofNat h) :: decode h n (Int.ediv y b)

end RechtReAMGM.DegreeSix.Core.Box
