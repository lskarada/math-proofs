module

public import RechtReAMGM.DegreeSix.BoxShift
public import RechtReAMGM.DegreeSix.BalancedSound

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

theorem good_shift (b : ℕ) (p : ZPoly) : Good b (ZPoly.shift 1 p) (shift b p) := by
  induction p with
  | nil => exact good_zero b
  | cons c p ih =>
    rw [ZPoly.shift, shift]
    exact (good_ofPoly b [c]).add ((good_ofPoly b [1, 1]).mul ih)

private theorem length_add (p q : ZPoly) :
    (ZPoly.add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [ZPoly.add]
  | cons c p ih =>
    cases q with
    | nil => simp [ZPoly.add]
    | cons d q =>
      simp only [ZPoly.add, List.length_cons, ih]
      omega

private theorem length_smul (c : ℤ) (p : ZPoly) :
    (ZPoly.smul c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons d p ih => simp only [ZPoly.smul, List.length_cons, ih]

private theorem length_shift_cons (c : ℤ) (p : ZPoly) :
    (ZPoly.shift 1 (c :: p)).length = (c :: p).length + 1 := by
  induction p generalizing c with
  | nil => rfl
  | cons d p ih =>
    rw [ZPoly.shift]
    simp only [ZPoly.mul, length_add, length_smul, List.length_cons, List.length_nil, ih d]
    omega

/-- Entrywise bounds suffice to recover the exact shifted matrix, including trailing zeros. -/
theorem shifted_eq {h : ℕ} {M : PMat} (ht : shiftOK h M = true) :
    shifted h M = shiftMat 1 M := by
  simp only [shiftOK, List.all_eq_true, Nat.blt_eq] at ht
  unfold shifted shiftMat
  apply List.map_congr_left
  intro r hr
  apply List.map_congr_left
  intro p hp
  cases p with
  | nil => rfl
  | cons c p =>
    exact decode_sound (h := h) (good_shift (Nat.mul 2 h) (c :: p))
      (ht r hr (c :: p) hp) (length_shift_cons c p)

end RechtReAMGM.DegreeSix.Core.Box
