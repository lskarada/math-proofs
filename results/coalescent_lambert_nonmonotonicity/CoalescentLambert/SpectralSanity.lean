module

public import CoalescentLambert.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open Filter
open scoped Topology BigOperators

open LambertEuler (bpMap picardIter minimalFixedPoint)

namespace LambertSpectral

/-- The period-two kernel meets all hypotheses. Its threshold is attained at one,
and time two crosses the threshold with the very same eigenvalue. -/
theorem sanity_periodic :
    let V : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    let α : Fin 2 → ℝ := fun _ => 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => V i j * α j
    let isEigen := fun z : ℂ => ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i
    (∀ i j, 0 ≤ V i j) ∧ (∃ a b, 0 < V a b) ∧
    (∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j) ∧
    (∀ i, 0 < α i) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
    (∀ z, isEigen z → 1 * ‖z‖ ≤ 1) ∧
    (∃ z, isEigen z ∧ 1 * ‖z‖ = 1 ∧ 1 < 2 * ‖z‖) := by
  intro V α M isEigen
  refine ⟨?_, ⟨0, 1, ?_⟩, ?_, ?_, zero_lt_one, by norm_num, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V]
  · simp [V]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by simp [V])
    · exact .single (by simp [V])
    · exact .refl
  · intro i
    exact zero_lt_one
  · rintro z ⟨v, hv, he⟩
    have h₀ : v 1 = z * v 0 := by simpa [Fin.sum_univ_two, M, V, α] using he 0
    have h₁ : v 0 = z * v 1 := by simpa [Fin.sum_univ_two, M, V, α] using he 1
    have hn : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact h₀.trans (by rw [h, mul_zero]; rfl)
    have hz : z ^ 2 = 1 := by
      apply mul_right_cancel₀ hn
      rw [pow_two, mul_assoc, ← h₀, ← h₁, one_mul]
    rcases sq_eq_one_iff.mp hz with rfl | rfl <;> simp
  · refine ⟨1, ⟨fun _ => 1, ?_, ?_⟩, by simp, by norm_num⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two, M, V, α]

/-- Dropping irreducibility leaves a supercritical example whose second row
forces every Picard iterate after the initial one to equal one there. -/
theorem target_not_trivial :
    let V : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    let α : Fin 2 → ℝ := fun _ => 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => V i j * α j
    let isEigen := fun z : ℂ => ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i
    (∀ i j, 0 ≤ V i j) ∧ (∃ a b, 0 < V a b) ∧
    (∀ i, 0 < α i) ∧ (0 : ℝ) < 2 ∧
    (∃ z, isEigen z ∧ 1 < 2 * ‖z‖) ∧
    ¬ (∀ i, 0 < minimalFixedPoint M 2 i ∧ minimalFixedPoint M 2 i < 1) := by
  intro V α M isEigen
  refine ⟨?_, ⟨0, 0, ?_⟩, fun _ => zero_lt_one, by norm_num, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V]
  · simp [V]
  · refine ⟨1, ⟨![1, 0], ?_, ?_⟩, by norm_num⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two, M, V, α]
  · have hlim : Tendsto (fun n : ℕ => picardIter M 2 n 1) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      apply (eventually_ge_atTop (1 : ℕ)).mono
      rintro (_ | n) hn
      · exact False.elim (Nat.not_succ_le_zero 0 hn)
      · simp [picardIter, bpMap, M, V, α, Fin.sum_univ_two]
    have he : minimalFixedPoint M 2 1 = 1 := by
      apply tendsto_nhds_unique _ hlim
      exact Classical.epsilon_spec
        (p := fun x : ℝ => Tendsto (fun n : ℕ => picardIter M 2 n 1) atTop (𝓝 x))
        ⟨1, hlim⟩
    intro h
    exact (ne_of_lt (h 1).2) he

end LambertSpectral
