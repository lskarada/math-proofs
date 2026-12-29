module

public import BipartiteMstPnc.Finite.Fast

-- LAYER_B_EVALUATOR

/-!
# Lower triangular packed grid

A row of length `b` contains cells at columns less than `b`. Lookup reflects
the upper triangle so that a proper child always occurs earlier in the fold.
-/

@[expose] public section

namespace MstDisjoint.Triangle

def emptyRow (_ : Nat) : Nat := 0
def emptyRows (_ : Nat) : Nat → Nat := emptyRow

def putCell (row : Nat → Nat) (b x j : Nat) : Nat :=
  bif Nat.beq j b then x else row j

def putRow (rows : Nat → Nat → Nat) (a : Nat) (row : Nat → Nat) (i j : Nat) : Nat :=
  bif Nat.beq i a then row j else rows i j

def mirror (rows : Nat → Nat → Nat) (i j : Nat) : Nat :=
  bif Nat.ble j i then rows i j else rows j i

/-- Compute each new cell using the already completed rows and current prefix. -/
def fillRow (N L z : Nat) (R : Nat → Nat → Nat) (a : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) emptyRow
    (fun b r => putCell r b (fastStep N L z (mirror (putRow R a r)) a b))

/-- Complete the rows with indices strictly below the argument. -/
def rows (N L z : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) emptyRows
    (fun a R => putRow R a (fillRow N L z R a (Nat.succ a)))

def table (N L z n : Nat) : Nat → Nat → Nat :=
  mirror (rows N L z (Nat.succ n))

end MstDisjoint.Triangle
