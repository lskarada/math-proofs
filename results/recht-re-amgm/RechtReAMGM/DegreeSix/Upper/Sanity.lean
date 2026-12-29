module

public import RechtReAMGM.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.List.OfFn

@[expose] public section

open Matrix BigOperators

namespace RechtReAMGM.DegreeSix.Upper

private theorem unit_form : qForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) = 1 := by
  rw [qForm, one_mulVec, dotProduct, Fin.sum_univ_one]
  simp

private theorem constant_words (c : ℝ) :
    qForm (distinctWordSum 6 (fun _ : Fin 7 => c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (fun _ => 1) =
      (Nat.descFactorial 7 6 : ℝ) * c ^ 6 := by
  simp only [distinctWordSum, List.ofFn_const, List.prod_replicate, smul_pow, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  have hre (x : ℝ) : RCLike.re x = x := rfl
  rw [qForm, hre, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul]
  rw [dotProduct, Fin.sum_univ_one, nsmul_eq_mul, smul_eq_mul]
  simp

/-- The normalization permits the identity family, where equality holds at a unit vector. -/
theorem identity_saturates :
    ∃ (A : Fin 7 → Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((7 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm 1 v = 1 ∧
      qForm (distinctWordSum 6 A) v = (Nat.descFactorial 7 6 : ℝ) * qForm 1 v := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => .one, ?_, unit_form, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ofNat_smul_eq_nsmul ℝ, sub_self]
    exact .zero
  · simpa only [one_smul, one_pow, unit_form] using constant_words 1

/-- With the sum condition dropped, seven copies of 2I exceed the bound by a factor of 64. -/
theorem target_not_trivial :
    ∃ (A : Fin 7 → Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      (Nat.descFactorial 7 6 : ℝ) * qForm 1 v < qForm (distinctWordSum 6 A) v := by
  refine ⟨fun _ => (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), fun _ => 1,
    fun _ => PosSemidef.one.smul (zero_le_two (α := ℝ)), ?_⟩
  rw [unit_form, constant_words]
  exact mul_lt_mul_of_pos_left (one_lt_pow₀ one_lt_two (by decide))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide)))

end RechtReAMGM.DegreeSix.Upper
