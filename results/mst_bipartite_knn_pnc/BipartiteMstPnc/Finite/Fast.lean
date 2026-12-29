module

-- LAYER_B_EVALUATOR

/-!
# Natural number folds for the packed grid

The length recursors have constant result types. Keeping the box summand
independent of the rectangle gives every prefix the same coefficients.
-/

@[expose] public section

namespace MstDisjoint

/-- Sum the first `n` values of `f`, starting at zero. -/
def fastSum (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (f i))

/-- Check the first `n` values of `f`, starting at zero. -/
def fastAll (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ok => ok && f i)

/-- Walk one row of Pascal's triangle using successive ratios. -/
def fastChoose (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun k c => Nat.div (Nat.mul c (Nat.sub n k)) (Nat.succ k))

def fastBoxTerm (L z r : Nat) : Nat :=
  Nat.mul (Nat.div L (Nat.succ r)) (Nat.pow z r)

def fastBox (L z k : Nat) : Nat :=
  fastSum (fastBoxTerm L z) k

def fastBoundary (a b i j : Nat) : Nat :=
  Nat.add (Nat.mul i (Nat.sub b j)) (Nat.mul j (Nat.sub a i))

def fastMult (a b i j : Nat) : Nat :=
  Nat.mul (fastChoose a i) (fastChoose b j)

/-- In the 368-bit packing, drop the lower digits and mask out the higher ones. -/
def fastSlice (z k c x : Nat) : Nat :=
  bif Nat.beq z (Nat.pow 4 184) then
    Nat.land (Nat.shiftRight x (Nat.mul 368 c)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 368 k)) 1)
  else Nat.mod (Nat.div x (Nat.pow z c)) (Nat.pow z k)

/-- The full rectangle is excluded before looking in the table. -/
def fastChild (z k : Nat) (T : Nat → Nat → Nat) (a b i j : Nat) : Nat :=
  bif Nat.beq i a && Nat.beq j b then 0 else
    Nat.mul (fastMult a b i j) (fastSlice z k (fastBoundary a b i j) (T i j))

def fastStep (N L z : Nat) (T : Nat → Nat → Nat) (a b : Nat) : Nat :=
  let k := Nat.sub N (Nat.mul a b)
  Nat.sub (Nat.mul (Nat.add a b) (fastBox L z k))
    (fastSum (fun i => fastSum (fastChild z k T a b i) (Nat.succ b)) (Nat.succ a))

def fastDigit (z x r : Nat) : Nat :=
  fastSlice z 1 r x

/-- Only a positive boundary requires a digit from the table. -/
def fastReadTerm (D z : Nat) (T : Nat → Nat → Nat) (n i j : Nat) : Nat :=
  let s := Nat.add i j
  let c := fastBoundary n n i j
  bif Nat.beq c 0 then 0 else
    let w := Nat.mul (Nat.mul (fastMult n n i j) 2) (Nat.sub (Nat.mul 2 n) s)
    let m := Nat.mul (Nat.mul w (Nat.sub s 1)) (Nat.div D s)
    Nat.mul m (fastDigit z (T i j) (Nat.sub c 1))

def fastReadout (D z : Nat) (T : Nat → Nat → Nat) (n : Nat) : Nat :=
  fastSum (fun i => fastSum (fastReadTerm D z T n i) (Nat.succ n)) (Nat.succ n)

end MstDisjoint
