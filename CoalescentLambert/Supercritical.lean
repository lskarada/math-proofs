module

public import CoalescentLambert.Resolvent
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

@[expose] public section

open Matrix
open scoped BigOperators

open LambertEuler (bpMap picardIter minimalFixedPoint)

namespace LambertSpectral

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}

/-- The exponential tangent at zero, applied to the reciprocal exponential. -/
lemma exp_bound {r q : ℝ} (hr : 1 < r) (hq : 0 ≤ q) (hq' : q ≤ (r - 1) / r) :
    Real.exp (-(r * q)) ≤ 1 - q := by
  have hr0 := zero_lt_one.trans hr
  have hqr := (le_div_iff₀ hr0).mp hq'
  have h1 : q ≤ 1 := hq'.trans ((div_le_iff₀ hr0).mpr (by linarith))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ (1 - q) * (r * q + 1) := by
      have hb : 0 ≤ q * (r - 1 - q * r) := mul_nonneg hq (sub_nonneg.mpr hqr)
      linarith only [hb]
    _ ≤ (1 - q) * Real.exp (r * q) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sub_nonneg.mpr h1)

/-- Take absolute values of any complex right eigenvector, without assuming
the existence of a positive Perron vector. -/
lemma modulus_growth (hM : ∀ i j, 0 ≤ M i j) {z : ℂ} {v : Fin k → ℂ}
    (he : ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i)
    (i : Fin k) : ‖z‖ * ‖v i‖ ≤ (M *ᵥ fun j => ‖v j‖) i := by
  calc
    ‖z‖ * ‖v i‖ = ‖∑ j, (M i j : ℂ) * v j‖ := by rw [he, norm_mul]
    _ ≤ ∑ j, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
    _ = ∑ j, M i j * ‖v j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM i j)]
    _ = (M *ᵥ fun j => ‖v j‖) i := rfl

/-- Normalize the modulus by its largest coordinate. The resulting
supersolution is below one at some coordinate, possibly not at all of them. -/
lemma strict_supersolution (hM : ∀ i j, 0 ≤ M i j) (ht : 0 < t)
    {z : ℂ} (he : EigenTest M z) (hr : 1 < t * ‖z‖) :
    ∃ u : Fin k → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, bpMap M t u i ≤ u i) ∧
      ∃ j, u j < 1 := by
  obtain ⟨v, hv, he⟩ := he
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let w := fun l => ‖v l‖
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ w ⟨j, Finset.mem_univ _⟩
  have hwm : 0 < w m := (norm_pos_iff.mpr hj).trans_le (hm j (Finset.mem_univ _))
  let r := t * ‖z‖
  have hr0 : 0 < r := zero_lt_one.trans hr
  let c := ((r - 1) / r) / w m
  have hc : 0 < c := div_pos (div_pos (sub_pos.mpr hr) hr0) hwm
  let q := c • w
  have hq (i) : 0 ≤ q i := mul_nonneg hc.le (norm_nonneg _)
  have hq' (i) : q i ≤ (r - 1) / r := calc
    q i ≤ c * w m := mul_le_mul_of_nonneg_left (hm i (Finset.mem_univ _)) hc.le
    _ = (r - 1) / r := div_mul_cancel₀ _ hwm.ne'
  have hg (i) : r * q i ≤ t * (M *ᵥ q) i := by
    calc
      r * q i = t * (c * (‖z‖ * w i)) := by
        change t * ‖z‖ * (c * w i) = _
        rw [mul_assoc, mul_left_comm ‖z‖]
      _ ≤ t * (c * (M *ᵥ w) i) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (modulus_growth hM he i) hc.le) ht.le
      _ = t * (M *ᵥ q) i := by rw [show q = c • w from rfl, Matrix.mulVec_smul]; rfl
  refine ⟨fun i => 1 - q i, ?_, ?_, ⟨m, sub_lt_self _ (mul_pos hc hwm)⟩⟩
  · intro i
    apply sub_nonneg.mpr
    exact (hq' i).trans ((div_le_iff₀ hr0).mpr (by linarith))
  intro i
  unfold bpMap
  simp only [sub_sub_cancel]
  rw [neg_mul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (hg i))).trans (exp_bound hr (hq i) (hq' i))

/-- Strictness travels against support edges by the fixed-point identity. -/
lemma propagate (hM : ∀ i j, 0 ≤ M i j) (ht : 0 < t)
    {s : Fin k → ℝ} (hs : ∀ i, s i ≤ 1) (hfix : bpMap M t s = s)
    {i j : Fin k} (hp : Relation.ReflTransGen (fun a b => 0 < M a b) i j)
    (hj : s j < 1) : s i < 1 := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact hj
  | @head a b hab _ ih =>
    have hpos : 0 < ∑ l, M a l * (1 - s l) :=
      Finset.sum_pos' (fun l _ => mul_nonneg (hM a l) (sub_nonneg.mpr (hs l)))
        ⟨b, Finset.mem_univ _, mul_pos hab (sub_pos.mpr ih)⟩
    exact (congrFun hfix a).symm.trans_lt
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hpos))

end LambertSpectral
