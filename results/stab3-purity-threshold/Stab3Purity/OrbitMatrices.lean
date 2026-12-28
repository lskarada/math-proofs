module

public import Stab3Purity.Defs

@[expose] public section

open Matrix BigOperators

namespace Stab3Purity

/-! Entry and transpose identities shared by both orbit blocks.
Keep the orbit count and matrix dimension abstract throughout the expansion. -/

lemma orbitPair_apply {ι : Type} (A B : Matrix ι ι ℝ) (c : ℝ) (i j : ι) :
    (A + c • B) i j = A i j + c * B i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma orbitPair_transpose {ι : Type} (A B : Matrix ι ι ℝ) (c : ℝ) :
    (A + c • B)ᵀ = Aᵀ + c • Bᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_smul]

lemma orbitCombination_apply {ι κ : Type} [Fintype κ] (c : κ → ℝ)
    (E : κ → Matrix ι ι ℝ) (i j : ι) :
    (∑ s, c s • E s) i j = ∑ s, c s * E s i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end Stab3Purity
