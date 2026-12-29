module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
open Real MeasureTheory Set
namespace BipartiteMSTProof

/-- Elementary improper exponential integral `∫_{0}^{∞} exp(-c t) dt = 1 / c` for `c > 0`. -/
lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
  simp [div_neg, neg_div]

/-- **Theorem 3 Improper Integral & Imbalance Bound Identity**:
for all `n ≥ 2`, `∫_0^∞ (1 - e^{-t}) e^{-(2n-2)t} dt = 1 / (2(n-1)(2n-1))` and
`4 - 2/n - 2 n (n - 1) ∫_0^∞ (1 - e^{-t}) e^{-(2n-2)t} dt = 4 - 2/n - n/(2n-1)`
(which equals `7/3` at `n = 2`). -/
theorem theorem3_integral_and_bound (n : ℕ) (hn : 2 ≤ n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) ∧
    4 - 2 / (n : ℝ) -
      2 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      4 - 2 / (n : ℝ) - (n : ℝ) / (2 * (n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  have hc2 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hfun : (fun t : ℝ => (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 2) * t) - Real.exp (-(2 * (n : ℝ) - 1) * t)) := by
    funext t
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2; ring
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 2) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 1) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hI : (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) := by
    rw [hfun, MeasureTheory.integral_sub hint1 hint2,
      integral_exp_neg_mul_Ioi_zero hc1, integral_exp_neg_mul_Ioi_zero hc2]
    field_simp [hc1.ne', hc2.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
    ring
  refine ⟨hI, ?_⟩
  rw [hI]
  field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0), hc2.ne']

theorem theorem3_bound_n2 :
    (4 : ℝ) - 2 / (2 : ℝ) - (2 : ℝ) / (2 * (2 : ℝ) - 1) = 7 / 3 := by
  norm_num

end BipartiteMSTProof
