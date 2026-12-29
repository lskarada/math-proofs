module

public import RechtReAMGM.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix BigOperators

namespace RechtReAMGM.DegreeSix.Lower

private theorem unit_eval (M : Matrix (Fin 1) (Fin 1) ℝ) :
    qForm M (fun _ => 1) = Matrix.uniqueRingEquiv M := by
  change (star (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ => 1)) = M default default
  simp [dotProduct, Matrix.mulVec]

private theorem scalar_one :
    Matrix.uniqueRingEquiv (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  change (1 : Matrix (Fin 1) (Fin 1) ℝ) default default = 1
  simp

private theorem scalar_words (A : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ) :
    qForm (distinctWordSum 6 A) (fun _ => 1) =
      ∑ σ : Fin 6 ↪ Fin 8, ∏ k, Matrix.uniqueRingEquiv (A (σ k)) := by
  rw [unit_eval, distinctWordSum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let p : Matrix (Fin 1) (Fin 1) ℝ →* ℝ :=
    { toFun := fun M => M default default
      map_one' := by simp
      map_mul' := by intro M N; simp [Matrix.mul_apply] }
  change p (List.ofFn fun k => A (σ k)).prod = ∏ k, p (A (σ k))
  rw [map_list_prod, List.map_ofFn, Fin.prod_ofFn]
  rfl

/-- The identity family saturates the sum constraint and gives one per embedding. -/
theorem identity_tuple :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    (8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (∑ _i : Fin 8, 1) ∧
    qForm 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
    qForm (distinctWordSum 6 (fun _ : Fin 8 => (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fun _ => 1) = (Nat.descFactorial 8 6 : ℝ) := by
  refine ⟨.one, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · rw [unit_eval, scalar_one]
  · rw [scalar_words]
    simp only [scalar_one, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The lower endpoint is attained at the zero vector, including in dimension zero. -/
theorem zero_vector {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    -(Nat.descFactorial n 6 : ℝ) * qForm 1 (0 : Fin d → 𝕜) =
      qForm (distinctWordSum 6 A) 0 := by
  simp [qForm]

private noncomputable def weight (j i : Fin 8) : ℝ := if i = j then -7 else 1

private theorem sum_weight (j : Fin 8) : ∑ i, weight j i = 0 := by
  have h (i : Fin 8) : weight j i = 1 - (if i = j then (8 : ℝ) else 0) := by
    unfold weight
    split <;> norm_num
  simp_rw [h]
  norm_num [Finset.sum_sub_distrib, nsmul_eq_mul]

/-- Six choices contribute -7 and two contribute 1, for every fixed word. -/
private theorem sum_word (σ : Fin 6 ↪ Fin 8) :
    (∑ j, ∏ k, weight j (σ k)) = -40 := by
  have h (j : Fin 8) :
      (∏ k, weight j (σ k)) = 1 - ∑ k, (if σ k = j then (8 : ℝ) else 0) := by
    have hu : ∀ a b, σ a = j → σ b = j → a = b :=
      fun _ _ ha hb => σ.injective (ha.trans hb.symm)
    unfold weight
    rw [Fintype.prod_ite_eq_ite_exists (fun k => σ k = j) hu,
      Fintype.sum_ite_eq_ite_exists (fun k => σ k = j) hu]
    split <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  norm_num [nsmul_eq_mul]

/-- Dropping individual positive semidefiniteness breaks the bound even at n = 8. -/
theorem target_not_trivial :
    ∃ (A : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ),
      ((8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm (distinctWordSum 6 A) v < -(Nat.descFactorial 8 6 : ℝ) * qForm 1 v := by
  have ht : (∑ j, ∑ σ : Fin 6 ↪ Fin 8, ∏ k, weight j (σ k)) <
      ∑ _j : Fin 8, -(Nat.descFactorial 8 6 : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_word]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.descFactorial]
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_of_sum_lt ht
  let e : Matrix (Fin 1) (Fin 1) ℝ ≃+* ℝ := Matrix.uniqueRingEquiv
  let A (i : Fin 8) := e.symm (weight j i)
  have he (i : Fin 8) : Matrix.uniqueRingEquiv (A i) = weight j i := e.apply_symm_apply _
  refine ⟨A, fun _ => 1, ?_, ?_⟩
  · have hz : ∑ i, A i = 0 := by
      apply e.injective
      rw [map_sum, map_zero]
      exact (Finset.sum_congr rfl fun i _ => he i).trans (sum_weight j)
    rw [hz, sub_zero]
    exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 8)
  · rw [scalar_words, unit_eval, scalar_one, mul_one]
    simp_rw [he]
    exact hj

end RechtReAMGM.DegreeSix.Lower
