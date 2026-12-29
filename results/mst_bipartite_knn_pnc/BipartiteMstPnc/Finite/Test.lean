module

public import BipartiteMstPnc.Finite.Fast

-- LAYER_B_EVALUATOR

/-!
# Boolean checks of a supplied packed table

Rows can be checked separately. Only entries in the inclusive square
from zero to `n` are required, even when the supplied function is total.
-/

@[expose] public section

namespace MstDisjoint

/-- The offsets are indexed from zero, so the divisors start at one. -/
def scalesOK (N L D z n : Nat) : Bool :=
  Nat.ble 2 n &&
  Nat.ble (Nat.mul n n) N &&
  Nat.blt 0 L &&
  Nat.blt 0 D &&
  Nat.blt (Nat.mul (Nat.add n n) L) z &&
  fastAll (fun r => Nat.beq (Nat.mod L (Nat.succ r)) 0) N &&
  fastAll (fun r => Nat.beq (Nat.mod D (Nat.succ r)) 0) (Nat.mul 2 n)

def rowOK (N L z : Nat) (T : Nat → Nat → Nat) (n a : Nat) : Bool :=
  fastAll (fun b => Nat.beq (T a b) (fastStep N L z T a b)) (Nat.succ n)

def gridOK (N L z : Nat) (T : Nat → Nat → Nat) (n : Nat) : Bool :=
  fastAll (rowOK N L z T n) (Nat.succ n)

def gapOK (L D z : Nat) (T : Nat → Nat → Nat) (n : Nat) : Bool :=
  let x := Nat.mul (Nat.mul L D) (Nat.sub (Nat.mul 2 n) 1)
  let y := Nat.mul (Nat.mul x (Nat.sub n 1)) (Nat.sub (Nat.mul 3 n) 1)
  Nat.blt y (Nat.mul (Nat.mul n n) (fastReadout D z T n))

def certificateOK (N L D z : Nat) (T : Nat → Nat → Nat) (n : Nat) : Bool :=
  scalesOK N L D z n && gridOK N L z T n && gapOK L D z T n

end MstDisjoint
