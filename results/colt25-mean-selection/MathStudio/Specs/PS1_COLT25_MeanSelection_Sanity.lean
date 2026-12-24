import MathStudio.Specs.PS1_COLT25_MeanSelection_Challenge
import Mathlib.Tactic

open BigOperators Finset MathStudio.PS1_COLT25_MeanSelection

namespace MathStudio.PS1_COLT25_MeanSelection_Sanity

/-- Gate 1 Known-Case Literature Witness (Hanneke-Moran-Shlimovich-Yehudayoff COLT 2025):
In d = 1, the 4-point multiset {0, 0, 0, 1} has L_D* = 3/16 > 0 and every 2-point average
(with replacement) achieves loss ≥ (4/3) * L_D* = 1/4, with exact equality at (0, 0) and (0, 1). -/
theorem lit_witness_1d_n2 :
    let x : Fin 4 → Fin 1 → ℝ := fun k _ => if k = 3 then 1 else 0
    sqLoss x (meanVec x) = 3 / 16 ∧
    sqLoss x (fun c => (x 0 c + x 0 c) / 2) = (4 / 3 : ℝ) * sqLoss x (meanVec x) ∧
    sqLoss x (fun c => (x 0 c + x 3 c) / 2) = (4 / 3 : ℝ) * sqLoss x (meanVec x) ∧
    ∀ i j : Fin 4, (4 / 3 : ℝ) * sqLoss x (meanVec x) ≤ sqLoss x (fun c => (x i c + x j c) / 2) := by
  intro x
  have hm : meanVec x 0 = 1 / 4 := by
    simp [meanVec, x]
  have hl : sqLoss x (meanVec x) = 3 / 16 := by
    simp [sqLoss, Fin.sum_univ_four, x, hm]; norm_num
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [hl]; simp [sqLoss, x]; norm_num
  · rw [hl]; simp [sqLoss, Fin.sum_univ_four, x]; norm_num
  · intro i j
    rw [hl]
    fin_cases i <;> fin_cases j <;> simp [sqLoss, Fin.sum_univ_four, x] <;> norm_num

/-- Gate 1 Anti-Tautology Check:
Strictly replacing `4/3` with `13/10` makes Theorem 1 strictly FALSE even at d = 1! -/
theorem target_not_trivial_below_four_thirds :
    ¬ (∀ (x : Fin 4 → Fin 1 → ℝ), ∃ i j : Fin 4,
      sqLoss x (fun c => (x i c + x j c) / 2) ≤ (13 / 10 : ℝ) * sqLoss x (meanVec x)) := by
  intro h
  let x : Fin 4 → Fin 1 → ℝ := fun k _ => if k = 3 then 1 else 0
  obtain ⟨i, j, hij⟩ := h x
  have ⟨hl, _, _, hlb⟩ := lit_witness_1d_n2
  have h1 := hlb i j
  linarith

end MathStudio.PS1_COLT25_MeanSelection_Sanity
