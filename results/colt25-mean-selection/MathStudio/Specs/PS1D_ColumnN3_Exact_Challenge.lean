-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
-- SCOPED_TARGET: Complete exact n = 3 column of COLT 2025 Q1 (Hanneke et al.,
--   PMLR 291:6225-6229) for all d >= 4:
--   F(4, 3) = (47 - sqrt 13) / 36, F(5, 3) = (61 - 2 * sqrt 10) / 45,
--   and F(d, 3) = (4 * d - 2) / (3 * d) for all d >= 6 (upper & matching lower bounds).
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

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

/-- Theorem 1 (Exact Irrational Upper Bound for `d = 4, n = 3`):
`F(4, 3) ≤ (47 - √13) / 36`. -/
theorem mean_selection_d4_n3_upper {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin 4 → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((47 - Real.sqrt 13) / 36) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 2 (Matching Irrational Lower Bound for `d = 4, n = 3`):
for every `ε > 0`, some finite multiset in `ℝ⁴` has worst-case ratio `≥ (47 - √13)/36 - ε`. -/
theorem mean_selection_d4_n3_lower :
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (x : Fin N → Fin 4 → ℝ),
        1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
        ∀ I : Fin 3 → Fin N,
          ((47 - Real.sqrt 13) / 36 - ε) * sqLoss x (meanVec x) ≤
            sqLoss x (tupleMean x I) := by
  sorry

/-- Theorem 3 (Exact Irrational Upper Bound for `d = 5, n = 3`):
`F(5, 3) ≤ (61 - 2√10) / 45`. -/
theorem mean_selection_d5_n3_upper {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin 5 → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((61 - 2 * Real.sqrt 10) / 45) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 4 (Matching Irrational Lower Bound for `d = 5, n = 3`):
for every `ε > 0`, some finite multiset in `ℝ⁵` has worst-case ratio `≥ (61 - 2√10)/45 - ε`. -/
theorem mean_selection_d5_n3_lower :
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (x : Fin N → Fin 5 → ℝ),
        1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
        ∀ I : Fin 3 → Fin N,
          ((61 - 2 * Real.sqrt 10) / 45 - ε) * sqLoss x (meanVec x) ≤
            sqLoss x (tupleMean x I) := by
  sorry

/-- Theorem 5 (Exact Regular-Simplex Upper Bound for all `d ≥ 6, n = 3`):
`F(d, 3) ≤ (4d - 2) / (3d) = 1 + (d - 2) / (3d)`. -/
theorem mean_selection_dge6_n3_upper {d N : ℕ} (hd : 6 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((4 * (d : ℝ) - 2) / (3 * (d : ℝ))) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 6 (Matching Regular-Simplex Lower Bound for all `d ≥ 6, n = 3`):
for every `d ≥ 6`, some finite multiset in `ℝ^d` achieves exact ratio `(4d - 2) / (3d)`. -/
theorem mean_selection_dge6_n3_lower {d : ℕ} (hd : 6 ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin 3 → Fin N,
        ((4 * (d : ℝ) - 2) / (3 * (d : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  sorry

end MathStudio.PS1D_ColumnN3_Exact
