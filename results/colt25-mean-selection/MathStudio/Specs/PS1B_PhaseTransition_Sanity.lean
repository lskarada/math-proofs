import MathStudio.Specs.PS1B_PhaseTransition_Challenge
import Mathlib.Tactic

open BigOperators Finset MathStudio.PS1B_PhaseTransition

namespace MathStudio.PS1B_PhaseTransition_Sanity

/-- Gate 1 Known-Case Literature Witness (COLT 2025, d = 1, n = 3):
The 6-point multiset {0, 0, 0, 0, 0, 1} in ℝ¹ has L_D* = 5/36 > 0 and every 3-tuple average
(with replacement) achieves loss ≥ (6/5) * L_D* = 1/6, with exact equality at (0,0,0) and (0,0,1). -/
theorem lit_witness_1d_n3 :
    let x : Fin 6 → Fin 1 → ℝ := fun k _ => if k = 5 then 1 else 0
    sqLoss x (meanVec x) = 5 / 36 ∧
    sqLoss x (tupleMean x (fun _ : Fin 3 => (0 : Fin 6))) =
      (6 / 5 : ℝ) * sqLoss x (meanVec x) ∧
    sqLoss x (tupleMean x ![0, 0, 5]) =
      (6 / 5 : ℝ) * sqLoss x (meanVec x) ∧
    ∀ I : Fin 3 → Fin 6,
      (6 / 5 : ℝ) * sqLoss x (meanVec x) ≤ sqLoss x (tupleMean x I) := by
  intro x
  have hm : meanVec x 0 = 1 / 6 := by
    simp [meanVec, x]
  have hl : sqLoss x (meanVec x) = 5 / 36 := by
    simp [sqLoss, Fin.sum_univ_six, x, hm]; norm_num
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [hl]; simp [sqLoss, tupleMean, x]; norm_num
  · rw [hl]
    have htm : tupleMean x ![0, 0, 5] 0 = 1 / 3 := by
      simp only [tupleMean, Fin.sum_univ_three, x]
      norm_num
    simp [sqLoss, Fin.sum_univ_six, x, htm]; norm_num
  · intro I
    rw [hl]
    have htm : tupleMean x I 0 = ((if I 0 = 5 then (1 : ℝ) else 0) +
        (if I 1 = 5 then (1 : ℝ) else 0) + (if I 2 = 5 then (1 : ℝ) else 0)) / 3 := by
      simp only [tupleMean, Fin.sum_univ_three, x]
      norm_num
    have hloss : sqLoss x (tupleMean x I) =
        (5 * (tupleMean x I 0) ^ 2 + (1 - tupleMean x I 0) ^ 2) / 6 := by
      simp [sqLoss, Fin.sum_univ_six, x]; ring
    rw [hloss, htm]
    by_cases h0 : I 0 = 5 <;> by_cases h1 : I 1 = 5 <;> by_cases h2 : I 2 = 5 <;>
      simp [h0, h1, h2] <;> norm_num

/-- Gate 1 Anti-Tautology Check (constant tightness at n = 3):
Strictly replacing 6/5 with 119/100 makes Theorem 1 strictly FALSE even at d = 1, n = 3! -/
theorem target_not_trivial_n3 :
    ¬ (∀ (x : Fin 6 → Fin 1 → ℝ), ∃ I : Fin 3 → Fin 6,
      sqLoss x (tupleMean x I) ≤ (119 / 100 : ℝ) * sqLoss x (meanVec x)) := by
  intro h
  let x : Fin 6 → Fin 1 → ℝ := fun k _ => if k = 5 then 1 else 0
  obtain ⟨I, hI⟩ := h x
  have ⟨hl, _, _, hlb⟩ := lit_witness_1d_n3
  have h1 := hlb I
  linarith

private def intSimplex4 : Fin 5 → Fin 4 → ℝ :=
  ![![5, 0, 0, 0], ![0, 5, 0, 0], ![0, 0, 5, 0], ![0, 0, 0, 5], ![4, 4, 4, 4]]

private lemma intSimplex4_mean (c : Fin 4) : meanVec intSimplex4 c = 9 / 5 := by
  fin_cases c <;> simp [meanVec, intSimplex4, Fin.sum_univ_five] <;> norm_num

private lemma intSimplex4_opt : sqLoss intSimplex4 (meanVec intSimplex4) = 496 / 25 := by
  simp only [sqLoss, Fin.sum_univ_five, Fin.sum_univ_four, intSimplex4_mean]
  simp [intSimplex4]; norm_num

private lemma intSimplex4_pair_lb (a b : Fin 5) :
    (4 / 3 : ℝ) * (496 / 25) <
      sqLoss intSimplex4 (fun c => (intSimplex4 a c + intSimplex4 b c) / 2) := by
  fin_cases a <;> fin_cases b <;>
    (simp [sqLoss, intSimplex4, Fin.sum_univ_five, Fin.sum_univ_four]; norm_num)

/-- Gate 1 Anti-Tautology Check (load-bearing hypothesis `d ≤ 3` in Theorem 1):
Dropping `d ≤ 3` to allow `d = 4` makes Theorem 1 provably FALSE (witnessed at d = 4, n = 2
by a pure integer 5-point dataset in ℤ⁴ where every midpoint incurs loss > (4/3) * L_D*)! -/
theorem target_not_trivial_drop_d3 :
    ¬ (∀ (N : ℕ) (_ : 1 ≤ N) (x : Fin N → Fin 4 → ℝ), ∃ I : Fin 2 → Fin N,
      sqLoss x (tupleMean x I) ≤ (4 / 3 : ℝ) * sqLoss x (meanVec x)) := by
  intro h
  obtain ⟨I, hI⟩ := h 5 (by norm_num) intSimplex4
  have htm : tupleMean intSimplex4 I =
      fun c => (intSimplex4 (I 0) c + intSimplex4 (I 1) c) / 2 := by
    ext c; simp [tupleMean, Fin.sum_univ_two]
  rw [htm, intSimplex4_opt] at hI
  have hlb := intSimplex4_pair_lb (I 0) (I 1)
  linarith

end MathStudio.PS1B_PhaseTransition_Sanity
