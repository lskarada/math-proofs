module

public import CoalescentLambert.Defs
import CoalescentLambert.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open LambertEuler (y1 y2 criticalRoot uCrit tParam gammaParam gammaCrit tGel)
open LambertEulerProof

namespace LambertCritical

/-- At equal weights, the two selected coordinates coincide at a known interior point. -/
theorem known_case :
    let t := 2 * Real.log 2
    1 < t ∧ y1 1 t = Real.log 2 ∧ y2 1 t = Real.log 2 := by
  have hl := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
  norm_num at hl
  have ht : 1 < 2 * Real.log 2 := by linarith
  have hg : tGel 1 < 2 * Real.log 2 := by simpa [tGel] using ht
  have he : Real.log 2 * Real.exp (-Real.log 2) =
      2 * Real.log 2 * Real.exp (-(2 * Real.log 2)) := by
    rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have h := (bipartite_LE_unique (by norm_num : (0 : ℝ) < 1) hg).2.2
    (Real.log 2) (Real.log 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simpa only [neg_mul, one_mul] using he) (by simpa only [neg_mul, one_mul] using he)
  exact ⟨ht, h.1.symm, h.2.symm⟩

private theorem ratio_param {u : ℝ} (hu : 3 < u) : u / tParam u = gammaParam u := by
  have hb := tParam_bounds hu
  have hγ : 0 < gammaParam u := by linarith [gammaParam_gt_self hu.le]
  have ht := ((gt_tGel_iff hγ).mp hb.1).1
  exact (div_eq_iff ht.ne').2 hb.2.2.symm

/-- The specified root gives the positive branch with product strictly below one. -/
theorem nonvacuity :
    ∃ u, criticalRoot u ∧
      let T := (u ^ 2 - 3 * u + 1) / (u * (u - 2))
      let γ := u / T
      0 < γ ∧ 1 / Real.sqrt γ < T ∧
      0 < y1 γ T ∧ 0 < y2 γ T ∧ y1 γ T * y2 γ T < 1 := by
  obtain ⟨h4, h5, he, _⟩ := uCrit_spec
  refine ⟨uCrit, ⟨h4, h5, sub_eq_zero.mp he⟩, ?_⟩
  have h3 : 3 < uCrit := by linarith
  have hγ : 0 < gammaParam uCrit := by linarith [gammaParam_gt_self h3.le]
  have ht := (tParam_bounds h3).1
  have hr : uCrit / ((uCrit ^ 2 - 3 * uCrit + 1) / (uCrit * (uCrit - 2))) =
      gammaParam uCrit := ratio_param h3
  dsimp only
  rw [hr]
  exact ⟨hγ, ht, y1_pos hγ ht, y2_pos hγ ht, y1_mul_y2_lt_one hγ ht⟩

/-- Without the root equation even stationarity fails midway from 4 to the root. -/
theorem target_not_trivial :
    ¬ (∀ u : ℝ, 4 < u → u < 5 →
      let T := (u ^ 2 - 3 * u + 1) / (u * (u - 2))
      HasDerivAt (y1 (u / T)) 0 T) := by
  intro hall
  let u := (4 + uCrit) / 2
  obtain ⟨h4, h5, _, _⟩ := uCrit_spec
  have hu : 4 < u := by dsimp [u]; linarith
  have huc : u < uCrit := by dsimp [u]; linarith
  have h3 : 3 < u := by linarith
  have hγ : 1 ≤ gammaParam u := by linarith [gammaParam_gt_self h3.le]
  have hlt : gammaParam u < gammaCrit := gammaParam_strictMonoOn hu.le h4.le huc
  have ht := (tParam_bounds h3).1
  have hn := (theorem2_regime1_strict_lt hγ hlt).1 _ ht
  have hd := hasDerivAt_y1 (lt_of_lt_of_le zero_lt_one hγ) ht
  have hz : HasDerivAt (y1 (u / tParam u)) 0 (tParam u) := hall u hu (huc.trans h5)
  rw [ratio_param h3] at hz
  exact hn.ne (hd.unique hz)

/-- Throughout the regime the epsilon selector is defined by a unique witness. -/
theorem branch_selected {γ t : ℝ} (hγ : 0 < γ) (ht : 1 / Real.sqrt γ < t) :
    0 < y2 γ t ∧ y2 γ t < t ∧
    t * Real.exp (γ * t * (Real.exp (y2 γ t - t) - 1)) - y2 γ t = 0 ∧
    y1 γ t * y2 γ t < 1 ∧
    ∀ b, 0 < b → b < t → t * Real.exp (γ * t * (Real.exp (b - t) - 1)) - b = 0 →
      b = y2 γ t := by
  have h := y2_spec hγ ht
  exact ⟨h.1, h.2.1, h.2.2.1, y1_mul_y2_lt_one hγ ht, h.2.2.2.2.2.2⟩

end LambertCritical
