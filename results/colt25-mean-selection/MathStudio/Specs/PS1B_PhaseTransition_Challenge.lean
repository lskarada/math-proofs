-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
-- SCOPED_TARGET: Exact d = 3 <-> 4 phase transition of COLT 2025 Q1 (Hanneke et al.,
--   PMLR 291:6225-6229): F(d, n) = 2n/(2n-1) for all 1 <= d <= 3 (and d = 0), and
--   F(d, n) > 2n/(2n-1) for all d >= 4, n >= 2 (exact F(d,n) for d >= 4, n >= 3 open).
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

open BigOperators Finset

namespace MathStudio.PS1B_PhaseTransition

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

/-- Theorem 1 (Exact All-n Upper Bound for d ≤ 3): for every d ≤ 3, n ≥ 2, N ≥ 1. -/
theorem mean_selection_d3_upper {d n N : ℕ} (hd : d ≤ 3) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin n → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) := by
  sorry

/-- Theorem 2 (Matching All-n Lower Bound for all d ≥ 1, n ≥ 2). -/
theorem mean_selection_lower {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  sorry

/-- Theorem 3 (Sharp Breakdown for all d ≥ 4, n ≥ 2 with explicit margin > 0). -/
theorem mean_selection_d4_breakdown {d n : ℕ} (hd : 4 ≤ d) (hn : 2 ≤ n) :
    let m : ℝ := (4 * ((n : ℝ) - 1)) /
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1))
    0 < m ∧
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1) + m) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  sorry

end MathStudio.PS1B_PhaseTransition
