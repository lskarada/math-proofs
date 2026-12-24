-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
-- SCOPED_TARGET: Complete all-d resolution of n=2 column F(d,2) = max(4/3, (3d-1)/(2d))
--   of COLT 2025 Q1 (Hanneke et al., PMLR 291:6225-6229) + (d=4, n=3) lower bound > 6/5
--   (covering exact-3 and at-most-3 budgets; general n >= 3 remains open).
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

open BigOperators Finset

namespace MathStudio.PS1_COLT25_MeanSelection

/-- Empirical mean of a finite multiset `x : Fin N → Fin d → ℝ`. -/
noncomputable def meanVec {N d : ℕ} (x : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  fun c => (∑ k : Fin N, x k c) / (N : ℝ)

/-- Mean squared Euclidean loss `L_D(h) = (1/N) ∑_k ‖x_k - h‖₂²`. -/
noncomputable def sqLoss {N d : ℕ} (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ c : Fin d, (x k c - h c) ^ 2) / (N : ℝ)

/-- Theorem 0: `meanVec x` achieves the global minimum `L_D*` of `sqLoss x h`. -/
theorem meanVec_minimizes_sqLoss {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x (meanVec x) ≤ sqLoss x h := by
  sorry

/-- Theorem 1 (COLT 2025 Exact All-d Upper Bound for n = 2):
For all d ≥ 1 and every nonempty finite multiset D ⊂ ℝ^d, there exist i, j ∈ D (with replacement)
whose midpoint achieves loss ≤ max(4/3, (3d-1)/(2d)) * L_D*. -/
theorem mean_selection_n2_upper {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ i j : Fin N,
      sqLoss x (fun c => (x i c + x j c) / 2) ≤
        max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 2 (COLT 2025 Exact Matching All-d Lower Bound for n = 2):
For every d ≥ 1, there exists a finite multiset D ⊂ ℝ^d with L_D* > 0 for which every midpoint
(with replacement) incurs loss ≥ max(4/3, (3d-1)/(2d)) * L_D*. -/
theorem mean_selection_n2_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ i j : Fin N,
        max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c) / 2) := by
  sorry

/-- Theorem 3 (COLT 2025 n = 3 Counterexample in ℝ⁴, covering both exact-3 and at-most-3):
There exists a finite multiset D ⊂ ℝ⁴ with L_D* > 0 for which every 1-, 2-, and 3-point average
(with replacement) incurs loss ≥ (943/783) * L_D* > (6/5) * L_D*. -/
theorem mean_selection_d4_n3_lower :
    ∃ (N : ℕ) (x : Fin N → Fin 4 → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧ (6 / 5 : ℝ) < 943 / 783 ∧
      (∀ i j : Fin N,
        (943 / 783 : ℝ) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c) / 2)) ∧
      (∀ i j k : Fin N,
        (943 / 783 : ℝ) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c + x k c) / 3)) := by
  sorry

end MathStudio.PS1_COLT25_MeanSelection
