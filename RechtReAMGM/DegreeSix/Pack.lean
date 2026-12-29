module

public import RechtReAMGM.DegreeSix.FiniteDefs

/-! # Decoding the integer data of a degree-six witness -/

@[expose] public section

namespace RechtReAMGM.DegreeSix

open RechtReAMGM.DegreeSix.Core

/-- Assemble the 240-bit limbs, least significant first. -/
def limbs : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.add w (Nat.mul (Nat.pow 2 240) (limbs ws))

/-- Read exactly `n` signed coefficients, constant term first.
The radix is `base` itself. Digits `0, 1, 2, 3, …` encode `0, -1, 1, -2, …`. -/
def unpack (n base : Nat) (ws : List Nat) : ZPoly :=
  go n (limbs ws)
where
  go : Nat → Nat → ZPoly
    | 0, _ => []
    | m + 1, x =>
      let d := Nat.mod x base
      let a := Nat.div d 2
      let z := bif Nat.beq (Nat.mod d 2) 0 then Int.ofNat a else Int.negSucc a
      z :: go m (Nat.div x base)

/-- Mirror the stored lower triangle, including the diagonal. -/
def symM (n base : Nat) (rows : List (List (List Nat))) : PMat :=
  let lo := rows.map (List.map (unpack n base))
  let ix := List.range rows.length
  ix.map fun i => ix.map fun j => pentry lo (Nat.max i j) (Nat.min i j)

/-- Each packed row supplies all `k` entries, including trailing zeros. -/
def rowsT (k base : Nat) (rows : List (List Nat)) : IMat :=
  rows.map (unpack k base)

/-- A singleton search tree. -/
def tip (k : Nat) (p : ZPoly) : IntTree := .node k p .leaf .leaf

example : unpack 3 (Nat.pow 2 240) [5, 4] = [-3, 2, 0] := rfl
example : symM 2 8 [[[2]], [[3], [9]]] =
    [[[1, 0], [-2, 0]], [[-2, 0], [-1, -1]]] := rfl
example : rowsT 3 8 [[4], [24]] = [[2, 0, 0], [0, -2, 0]] := rfl

end RechtReAMGM.DegreeSix
