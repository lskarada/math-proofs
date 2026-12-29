module

public import RechtReAMGM.DegreeSix.Core.Defs

/-!
# Bounded integer substitution

Each pair records a polynomial value at a common base and an upper bound on
the sum of absolute coefficients. Only the final comparison needs a bound
strictly below the base.
-/

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

abbrev Rep := Int × Nat

def zero : Rep := (Int.ofNat 0, 0)

def horner (b : Nat) : ZPoly → Int
  | [] => Int.ofNat 0
  | c :: p => Int.add c (Int.mul (Int.ofNat b) (horner b p))

def ofPoly (b : Nat) (p : ZPoly) : Rep := (horner b p, sumAbs p)

def add (x y : Rep) : Rep := (Int.add x.1 y.1, Nat.add x.2 y.2)

def mul (x y : Rep) : Rep := (Int.mul x.1 y.1, Nat.mul x.2 y.2)

def smul (c : Int) (x : Rep) : Rep := (Int.mul c x.1, Nat.mul c.natAbs x.2)

def test (b : Nat) (x y : Rep) : Bool :=
  decide (x.1 = y.1) && Nat.blt (Nat.add x.2 y.2) b

end RechtReAMGM.DegreeSix.Core.Box
