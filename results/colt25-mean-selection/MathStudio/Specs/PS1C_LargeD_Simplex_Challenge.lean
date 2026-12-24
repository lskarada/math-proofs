-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
-- SCOPED_TARGET: Large-d regular-simplex regime of COLT 2025 Q1 (Hanneke et al.,
--   PMLR 291:6225-6229): F(d, n) = 1 + (d + 1 - n) / (d * n) for all n >= 2 and
--   all d >= 400 * n^4 (with matching regular-simplex lower bound for all d >= n >= 2).
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

open BigOperators Finset

namespace MathStudio.PS1C_LargeD_Simplex

/-- Empirical mean of a finite multiset `x : Fin N → Fin d → ℝ`. -/
noncomputable def meanVec {N d : ℕ} (x : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  fun c => (∑ k : Fin N, x k c) / (N : ℝ)

/-- Mean squared Euclidean loss `L_D(h) = (1/N) ∑_k ‖x_k - h‖₂²`. -/
noncomputable def sqLoss {N d : ℕ} (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ c : Fin d, (x k c - h c) ^ 2) / (N : ℝ)

/-- Empirical mean of an `n`-tuple selection `I : Fin n → Fin N` (with replacement). -/
noncomputable def tupleMean {N d n : ℕ} (x : Fin N → Fin d → ℝ)
    (I : Fin n → Fin N) : Fin d → ℝ :=
  fun c => (∑ t : Fin n, x (I t) c) / (n : ℝ)

/-- Theorem 0: `meanVec x` achieves the global minimum `L_D*` of `sqLoss x h`. -/
theorem meanVec_minimizes_sqLoss {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x (meanVec x) ≤ sqLoss x h := by
  sorry

/-- Theorem 1 (Large-d Regular-Simplex Upper Bound): for all `n ≥ 2` and `d ≥ 400 * n^4`. -/
theorem mean_selection_largeD_upper {d n N : ℕ}
    (hn : 2 ≤ n) (hd : 400 * n ^ 4 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin n → Fin N,
      sqLoss x (tupleMean x I) ≤
        (1 + ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 2 (Matching Regular d-Simplex Lower Bound): for all `d ≥ n ≥ 2`. -/
theorem mean_selection_regSimplex_lower {d n : ℕ} (hn : 2 ≤ n) (hd : n ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        (1 + ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  sorry

end MathStudio.PS1C_LargeD_Simplex
