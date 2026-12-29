module

public import BipartiteMstPnc.Finite.Range
public import BipartiteMstPnc.Finite.Triangle

-- LAYER_B_EVALUATOR

/-!
# One packed table for all sizes from 3 through 16

The scales are the least common multiples through 256 and 32.
The radix is a power of two strictly larger than `32 * L`.
-/

@[expose] public section

namespace MstDisjoint.Complete

def N : Nat := 256
def L : Nat :=
  Nat.add
    (Nat.mul 0x7199517ad55ab8e6c471d107bcd3305f56b7f6e299f
      0x1000000000000000000000000000000000000000000000000)
    0x8b7570c646756fcb051558e3430a5b3eef622ac3c1d93300
def D : Nat := 144403552893600
def z : Nat := Nat.pow 4 184
def T : Nat → Nat → Nat := Triangle.table N L z 16

theorem sizes : (Nat.ble 2 16 &&
    Nat.ble (Nat.mul 16 16) N &&
    Nat.blt 0 L &&
    Nat.blt 0 D &&
    Nat.blt (Nat.mul (Nat.add 16 16) L) z) = true := rfl

theorem upperL :
    fastAll (fun r => Nat.beq (Nat.mod L (Nat.succ (Nat.add 128 r))) 0) 128 = true := rfl

theorem allD :
    fastAll (fun r => Nat.beq (Nat.mod D (Nat.succ r)) 0) (Nat.mul 2 16) = true := rfl

theorem gaps : gapsOK L D z T 3 16 = true := rfl

end MstDisjoint.Complete
