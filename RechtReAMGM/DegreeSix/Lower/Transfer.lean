module

public import RechtReAMGM.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.List.OfFn

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

namespace RechtReAMGM.DegreeSix.Lower

variable {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}

/-- The coordinate embedding works for either possible value of `im I`. -/
private noncomputable def toC : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp

private lemma toC_star (z : 𝕜) : toC (star z) = star (toC z) := by
  apply Complex.ext
  · exact RCLike.conj_re z
  · exact RCLike.conj_im z

/-- A Gram factor stays a Gram factor after entrywise complexification. -/
private lemma toC_psd {M : Matrix (Fin d) (Fin d) 𝕜} (hM : M.PosSemidef) :
    (toC.mapMatrix M).PosSemidef := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hstar : toC.mapMatrix (star X) = star (toC.mapMatrix X) := by
    ext i j
    exact toC_star (X j i)
  rw [map_mul, hstar, star_eq_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

private lemma toC_qForm (M : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (toC.mapMatrix M) (toC ∘ v) = qForm M v := by
  change RCLike.re (star (toC ∘ v) ⬝ᵥ (toC.mapMatrix M *ᵥ (toC ∘ v))) =
    RCLike.re (toC (star v ⬝ᵥ (M *ᵥ v)))
  simp only [dotProduct, mulVec, Pi.star_apply, Function.comp_apply, map_sum,
    map_mul, toC_star, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma toC_words (m : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    toC.mapMatrix (distinctWordSum m A) =
      distinctWordSum m (fun i => toC.mapMatrix (A i)) := by
  simp only [distinctWordSum, map_sum, map_list_prod, List.map_ofFn, Function.comp_def]

private lemma qForm_add (M N : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (M + N) v = qForm M v + qForm N v := by
  rw [qForm, add_mulVec, dotProduct_add, map_add]
  rfl

private lemma qForm_real_smul (c : ℝ) (M : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (c • M) v = c * qForm M v := by
  rw [qForm, smul_mulVec, dotProduct_smul, RCLike.smul_re]
  rfl

/-- Transfer a normalized complex positivity statement, keeping the sign explicit.
No choice of a nonzero vector is needed, even in dimension zero. -/
theorem signed_of_complex_slice {m : ℕ} (hm : m ≤ n) (s : ℝ)
    (slice : ∀ B : Fin n → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (B i).PosSemidef) →
      ((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, B i).PosSemidef →
      ((1 : Matrix (Fin d) (Fin d) ℂ) +
        s • ((n.descFactorial m : ℝ)⁻¹ • distinctWordSum m B)).PosSemidef)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef)
    (v : Fin d → 𝕜) :
    0 ≤ (n.descFactorial m : ℝ) * qForm 1 v + s * qForm (distinctWordSum m A) v := by
  have hB := slice (fun i => toC.mapMatrix (A i)) (fun i => toC_psd (hA i)) (by
    simpa only [Nat.cast_smul_eq_nsmul, map_sub, map_nsmul, map_one, map_sum] using toC_psd hsum)
  rw [← toC_words] at hB
  have hq := (RCLike.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (toC ∘ v))).1
  change 0 ≤ qForm _ (toC ∘ v) at hq
  have hid : qForm 1 (toC ∘ v) = qForm 1 v := by
    simpa only [map_one] using toC_qForm 1 v
  rw [qForm_add, qForm_real_smul, qForm_real_smul, toC_qForm, hid] at hq
  have hp : 0 < (n.descFactorial m : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
  have h := mul_nonneg hp.le hq
  rwa [mul_add, mul_left_comm _ s, mul_inv_cancel_left₀ hp.ne'] at h

/-- The exact lower normalization, conditional on its complex PSD slice. -/
theorem lower_of_complex_slice (hn : 8 ≤ n)
    (slice : ∀ B : Fin n → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (B i).PosSemidef) →
      ((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, B i).PosSemidef →
      ((1 : Matrix (Fin d) (Fin d) ℂ) +
        ((1 : ℤ) : ℝ) • ((n.descFactorial 6 : ℝ)⁻¹ • distinctWordSum 6 B)).PosSemidef)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      -(Nat.descFactorial n 6 : ℝ) * qForm 1 v ≤ qForm (distinctWordSum 6 A) v := by
  intro v
  rw [neg_mul, ← sub_nonneg, sub_neg_eq_add, add_comm]
  simpa only [Int.cast_one, one_mul] using
    signed_of_complex_slice (le_trans (by decide : 6 ≤ 8) hn) ((1 : ℤ) : ℝ) slice A hA hsum v

end RechtReAMGM.DegreeSix.Lower
