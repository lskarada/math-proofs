import MathStudio.Specs.PS1C_LargeD_Simplex_Challenge
import Mathlib.Tactic

open BigOperators Finset MathStudio.PS1C_LargeD_Simplex

namespace MathStudio.PS1C_LargeD_Simplex_Sanity

private def regTet3 : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private lemma regTet3_mean (c : Fin 3) : meanVec regTet3 c = 0 := by
  fin_cases c <;> simp [meanVec, regTet3, Fin.sum_univ_four]

private lemma regTet3_opt : sqLoss regTet3 (meanVec regTet3) = 3 := by
  simp only [sqLoss, Fin.sum_univ_four, Fin.sum_univ_three, regTet3_mean]
  simp [regTet3]; norm_num

/-- Gate 1 Known-Case Witness (Regular 3-Simplex in ℝ³, n = 2):
4-point regular tetrahedron achieves exact L_D* = 3 > 0 and exact lower bound
(1 + (3 + 1 - 2) / (3 * 2)) * L_D* = (4/3) * 3 = 4, attained at every distinct pair. -/
theorem lit_witness_regTet3_n2 :
    sqLoss regTet3 (meanVec regTet3) = 3 ∧
    sqLoss regTet3 (tupleMean regTet3 ![0, 1]) =
      (1 + ((3 : ℝ) + 1 - 2) / (3 * 2)) * sqLoss regTet3 (meanVec regTet3) ∧
    ∀ I : Fin 2 → Fin 4,
      (1 + ((3 : ℝ) + 1 - 2) / (3 * 2)) * sqLoss regTet3 (meanVec regTet3) ≤
        sqLoss regTet3 (tupleMean regTet3 I) := by
  refine ⟨regTet3_opt, ?_, ?_⟩
  · rw [regTet3_opt]
    have htm : tupleMean regTet3 ![0, 1] = ![1, 0, 0] := by
      ext c; fin_cases c <;> simp [tupleMean, Fin.sum_univ_two, regTet3]
    rw [htm]
    simp [sqLoss, Fin.sum_univ_four, Fin.sum_univ_three, regTet3]; norm_num
  · intro I
    rw [regTet3_opt]
    have htm : tupleMean regTet3 I =
        fun c => (regTet3 (I 0) c + regTet3 (I 1) c) / 2 := by
      ext c; simp [tupleMean, Fin.sum_univ_two]
    rw [htm]
    generalize I 0 = a, I 1 = b
    fin_cases a <;> fin_cases b <;>
      (simp [sqLoss, regTet3, Fin.sum_univ_four, Fin.sum_univ_three]; norm_num)

/-- Gate 1 Anti-Tautology Check 1 (constant tightness):
Replacing `1 + (d+1-n)/(d*n)` by `13/10 < 4/3` at `d = 3, n = 2` is provably False. -/
theorem target_not_trivial_const :
    ¬ (∀ (x : Fin 4 → Fin 3 → ℝ), ∃ I : Fin 2 → Fin 4,
      sqLoss x (tupleMean x I) ≤ (13 / 10 : ℝ) * sqLoss x (meanVec x)) := by
  intro h
  obtain ⟨I, hI⟩ := h regTet3
  have ⟨hl, _, hlb⟩ := lit_witness_regTet3_n2
  have h1 := hlb I
  rw [hl] at hI h1
  linarith

/-- Gate 1 Anti-Tautology Check 2 (load-bearing large-d hypothesis):
Dropping `400 * n^4 ≤ d` down to `n ≤ d` makes Theorem 1 provably FALSE at `d = 4, n = 3`
(`1 + (4 + 1 - 3)/(4 * 3) = 7/6 < 6/5`), witnessed by `{0,0,0,0,0,e_0} ⊂ ℝ⁴`. -/
theorem target_not_trivial_drop_hd :
    ¬ (∀ (N : ℕ) (_ : 1 ≤ N) (x : Fin N → Fin 4 → ℝ), ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        (1 + ((4 : ℝ) + 1 - 3) / (4 * 3)) * sqLoss x (meanVec x)) := by
  intro h
  let x : Fin 6 → Fin 4 → ℝ := fun k c => if k = 5 ∧ c = 0 then 1 else 0
  obtain ⟨I, hI⟩ := h 6 (by norm_num) x
  have hm : ∀ c : Fin 4, meanVec x c = if c = 0 then 1 / 6 else 0 := by
    intro c; fin_cases c <;> simp [meanVec, x]
  have hl : sqLoss x (meanVec x) = 5 / 36 := by
    simp [sqLoss, Fin.sum_univ_six, Fin.sum_univ_four, x, hm]; norm_num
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
  rw [hl, hloss, htm0] at hI
  by_cases h0 : I 0 = 5 <;> by_cases h1 : I 1 = 5 <;> by_cases h2 : I 2 = 5 <;>
    (simp [h0, h1, h2] at hI; norm_num at hI)

end MathStudio.PS1C_LargeD_Simplex_Sanity
