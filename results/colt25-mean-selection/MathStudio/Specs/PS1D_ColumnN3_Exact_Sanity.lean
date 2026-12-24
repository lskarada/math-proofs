import MathStudio.Specs.PS1D_ColumnN3_Exact_Challenge
import Mathlib.Tactic

open BigOperators Finset MathStudio.PS1D_ColumnN3_Exact

namespace MathStudio.PS1D_ColumnN3_Exact_Sanity

/-- Gate 1 Known-Case Witness (1D Extremizer embedded in ℝ⁴ for n = 3):
6-point multiset `{0, 0, 0, 0, 0, e_0} ⊂ ℝ⁴` has `L_D* = 5/36 > 0` and exact minimum 3-sample
loss `(6/5) * L_D* = 1/6 < ((47 - √13)/36) * L_D*`. -/
theorem lit_witness_1d_in_r4_n3 :
    let x : Fin 6 → Fin 4 → ℝ := fun k c => if k = 5 ∧ c = 0 then 1 else 0
    sqLoss x (meanVec x) = 5 / 36 ∧
    sqLoss x (tupleMean x ![0, 0, 0]) = (6 / 5 : ℝ) * sqLoss x (meanVec x) ∧
    ∀ I : Fin 3 → Fin 6, (6 / 5 : ℝ) * sqLoss x (meanVec x) ≤ sqLoss x (tupleMean x I) := by
  intro x
  have hm : ∀ c : Fin 4, meanVec x c = if c = 0 then 1 / 6 else 0 := by
    intro c; fin_cases c <;> simp [meanVec, x]
  have hl : sqLoss x (meanVec x) = 5 / 36 := by
    simp [sqLoss, Fin.sum_univ_six, Fin.sum_univ_four, x, hm]; norm_num
  refine ⟨hl, ?_, ?_⟩
  · rw [hl]
    have htm : ∀ c : Fin 4, tupleMean x ![0, 0, 0] c = 0 := by
      intro c; simp only [tupleMean, Fin.sum_univ_three, x]; simp
    simp only [sqLoss, Fin.sum_univ_six, Fin.sum_univ_four, x, htm]; norm_num
  · intro I
    rw [hl]
    have htm0 : tupleMean x I 0 = ((if I 0 = 5 then (1 : ℝ) else 0) +
        (if I 1 = 5 then (1 : ℝ) else 0) + (if I 2 = 5 then (1 : ℝ) else 0)) / 3 := by
      simp only [tupleMean, Fin.sum_univ_three, x]; norm_num
    have htm_nz : ∀ c : Fin 4, c ≠ 0 → tupleMean x I c = 0 := by
      intro c hc; fin_cases c
      · exact absurd rfl hc
      · simp [tupleMean, x]
      · simp [tupleMean, x]
      · simp [tupleMean, x]
    have hloss : sqLoss x (tupleMean x I) =
        (5 * (tupleMean x I 0) ^ 2 + (1 - tupleMean x I 0) ^ 2) / 6 := by
      simp [sqLoss, Fin.sum_univ_six, Fin.sum_univ_four, x,
        htm_nz 1 (by decide), htm_nz 2 (by decide), htm_nz 3 (by decide)]; ring
    rw [hloss, htm0]
    by_cases h0 : I 0 = 5 <;> by_cases h1 : I 1 = 5 <;> by_cases h2 : I 2 = 5 <;>
      (simp [h0, h1, h2]; norm_num)

/-- Gate 1 Anti-Tautology Check 1 (constant tightness at d = 4, n = 3):
Replacing `(47 - √13)/36` by `119/100 < 6/5` makes Theorem 1 provably FALSE. -/
theorem target_not_trivial_d4_const :
    ¬ (∀ (N : ℕ) (_ : 1 ≤ N) (x : Fin N → Fin 4 → ℝ), ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤ (119 / 100 : ℝ) * sqLoss x (meanVec x)) := by
  intro h
  let x : Fin 6 → Fin 4 → ℝ := fun k c => if k = 5 ∧ c = 0 then 1 else 0
  obtain ⟨I, hI⟩ := h 6 (by norm_num) x
  have ⟨hl, _, hlb⟩ := lit_witness_1d_in_r4_n3
  have h1 := hlb I
  rw [hl] at hI h1
  linarith

/-- Gate 1 Anti-Tautology Check 2 (load-bearing `6 ≤ d` hypothesis in Theorem 5):
Dropping `6 ≤ d` down to `d = 4` makes `(4d - 2)/(3d) = 7/6 < 6/5` provably FALSE on `ℝ⁴`. -/
theorem target_not_trivial_drop_d6 :
    ¬ (∀ (N : ℕ) (_ : 1 ≤ N) (x : Fin N → Fin 4 → ℝ), ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤ ((4 * (4 : ℝ) - 2) / (3 * (4 : ℝ))) * sqLoss x (meanVec x)) := by
  intro h
  let x : Fin 6 → Fin 4 → ℝ := fun k c => if k = 5 ∧ c = 0 then 1 else 0
  obtain ⟨I, hI⟩ := h 6 (by norm_num) x
  have ⟨hl, _, hlb⟩ := lit_witness_1d_in_r4_n3
  have h1 := hlb I
  rw [hl] at hI h1
  linarith

end MathStudio.PS1D_ColumnN3_Exact_Sanity
