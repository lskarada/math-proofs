module

public import RechtReAMGM.DegreeSix.Kronecker
public import RechtReAMGM.DegreeSix.Core.ZPoly

/-!
# Soundness of bounded integer substitution

The two polynomials need only satisfy a joint bound. Equality of the
evaluations forces the difference of their constant terms to be a multiple
of the base. Its absolute value is strictly smaller, so the terms agree.
Cancel the base and repeat, accounting for trailing zeros.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

/-- The first coordinate is exact. The second may overestimate the coefficient sum. -/
def Good (b : ℕ) (p : ZPoly) (x : Rep) : Prop :=
  ZPoly.eval p (Int.ofNat b) = x.1 ∧ sumAbs p ≤ x.2

theorem good_zero (b : ℕ) : Good b [] zero := ⟨rfl, le_rfl⟩

private theorem eval_horner (b : ℕ) (p : ZPoly) :
    ZPoly.eval p (Int.ofNat b) = horner b p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a + (b : ℤ) * ZPoly.eval p (Int.ofNat b) = a + (b : ℤ) * horner b p
    rw [ih]

theorem good_ofPoly (b : ℕ) (p : ZPoly) : Good b p (ofPoly b p) :=
  ⟨eval_horner b p, le_rfl⟩

private theorem sumAbs_add : ∀ (p q : ZPoly),
    sumAbs (ZPoly.add p q) ≤ sumAbs p + sumAbs q
  | [], q => by simp [ZPoly.add, sumAbs]
  | a :: p, [] => by simp [ZPoly.add, sumAbs]
  | a :: p, c :: q => by
    change (a + c).natAbs + sumAbs (ZPoly.add p q) ≤
      (a.natAbs + sumAbs p) + (c.natAbs + sumAbs q)
    rw [Nat.add_add_add_comm a.natAbs (sumAbs p)]
    exact Nat.add_le_add (Int.natAbs_add_le a c) (sumAbs_add p q)

private theorem sumAbs_smul (c : ℤ) (p : ZPoly) :
    sumAbs (ZPoly.smul c p) = c.natAbs * sumAbs p := by
  induction p with
  | nil => simp [ZPoly.smul, sumAbs]
  | cons a p ih =>
    change (c * a).natAbs + sumAbs (ZPoly.smul c p) = c.natAbs * (a.natAbs + sumAbs p)
    rw [Int.natAbs_mul, ih, Nat.mul_add]

private theorem sumAbs_mul (p q : ZPoly) :
    sumAbs (ZPoly.mul p q) ≤ sumAbs p * sumAbs q := by
  induction p with
  | nil => simp [ZPoly.mul, sumAbs]
  | cons a p ih =>
    rw [ZPoly.mul]
    refine (sumAbs_add _ _).trans ?_
    rw [sumAbs_smul]
    change a.natAbs * sumAbs q + (0 + sumAbs (ZPoly.mul p q)) ≤
      (a.natAbs + sumAbs p) * sumAbs q
    rw [Nat.zero_add, Nat.add_mul]
    exact Nat.add_le_add_left ih _

variable {b : ℕ} {p q : ZPoly} {x y : Rep}

theorem Good.add (hp : Good b p x) (hq : Good b q y) :
    Good b (ZPoly.add p q) (Box.add x y) := by
  refine ⟨?_, (sumAbs_add p q).trans (Nat.add_le_add hp.2 hq.2)⟩
  change ZPoly.eval (ZPoly.add p q) (Int.ofNat b) = x.1 + y.1
  rw [ZPoly.eval_add, hp.1, hq.1]

theorem Good.mul (hp : Good b p x) (hq : Good b q y) :
    Good b (ZPoly.mul p q) (Box.mul x y) := by
  refine ⟨?_, (sumAbs_mul p q).trans (Nat.mul_le_mul hp.2 hq.2)⟩
  change ZPoly.eval (ZPoly.mul p q) (Int.ofNat b) = x.1 * y.1
  rw [ZPoly.eval_mul, hp.1, hq.1]

theorem Good.smul (hp : Good b p x) (c : ℤ) :
    Good b (ZPoly.smul c p) (Box.smul c x) := by
  constructor
  · have h : ZPoly.eval (ZPoly.smul c p) (Int.ofNat b) =
        c * ZPoly.eval p (Int.ofNat b) := ZPoly.evalIn_smul c p (Int.ofNat b)
    exact h.trans (congrArg (c * ·) hp.1)
  · change sumAbs (ZPoly.smul c p) ≤ c.natAbs * x.2
    rw [sumAbs_smul]
    exact Nat.mul_le_mul_left _ hp.2

private theorem digits {a c u v : ℤ}
    (he : a + (b : ℤ) * u = c + (b : ℤ) * v) (hl : a.natAbs + c.natAbs < b) :
    a = c ∧ u = v := by
  have hd : (b : ℤ) ∣ a - c := by
    refine ⟨v - u, ?_⟩
    rw [mul_sub]
    omega
  have hac : a = c := Int.eq_of_sub_eq_zero
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (lt_of_le_of_lt (Int.natAbs_sub_le a c) hl))
  subst c
  exact ⟨rfl, mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0) (add_left_cancel he)⟩

private theorem isZero_of_eval (he : ZPoly.eval p (Int.ofNat b) = 0) (hl : sumAbs p < b) :
    ZPoly.isZero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a + (b : ℤ) * ZPoly.eval p (Int.ofNat b) = 0 at he
    change a.natAbs + sumAbs p < b at hl
    have h : a + (b : ℤ) * ZPoly.eval p (Int.ofNat b) = 0 + (b : ℤ) * 0 := by
      rw [he, mul_zero, add_zero]
    obtain ⟨ha, ht⟩ := digits h (by rw [Int.natAbs_zero]; omega)
    simp only [ZPoly.isZero, Bool.and_eq_true, beq_iff_eq]
    exact ⟨ha, ih ht (by omega)⟩

private theorem eqv_of_eval (he : ZPoly.eval p (Int.ofNat b) = ZPoly.eval q (Int.ofNat b))
    (hl : sumAbs p + sumAbs q < b) : ZPoly.eqv p q = true := by
  induction p generalizing q with
  | nil =>
    rw [ZPoly.eqv]
    exact isZero_of_eval he.symm (by simpa [sumAbs] using hl)
  | cons a p ih =>
    cases q with
    | nil =>
      rw [ZPoly.eqv]
      exact isZero_of_eval he (by simpa [sumAbs] using hl)
    | cons c q =>
      change a + (b : ℤ) * ZPoly.eval p (Int.ofNat b) =
        c + (b : ℤ) * ZPoly.eval q (Int.ofNat b) at he
      change (a.natAbs + sumAbs p) + (c.natAbs + sumAbs q) < b at hl
      obtain ⟨ha, ht⟩ := digits he (by omega)
      simp only [ZPoly.eqv, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha, ih (q := q) ht (by omega)⟩

/-- A successful comparison proves equality up to trailing zeros. -/
theorem test_sound (hp : Good b p x) (hq : Good b q y) (ht : test b x y = true) :
    ZPoly.eqv p q = true := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at ht
  exact eqv_of_eval (hp.1.trans (ht.1.trans hq.1.symm))
    (lt_of_le_of_lt (Nat.add_le_add hp.2 hq.2) ht.2)

end RechtReAMGM.DegreeSix.Core.Box
