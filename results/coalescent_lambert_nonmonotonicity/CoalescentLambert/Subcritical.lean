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

/-- A positive entry of a nonnegative vector cannot survive a strict
upper comparison if every entry lies below its scaled matrix image. -/
lemma comparison {a : ℝ} (ha : 0 ≤ a) (hM : ∀ i j, 0 ≤ M i j)
    {x y : Fin k → ℝ} (hy : ∀ i, 0 < y i)
    (hsmall : ∀ i, a * (M *ᵥ y) i < y i)
    (hlarge : ∀ i, x i ≤ a * (M *ᵥ x) i)
    (j : Fin k) (hj : 0 < x j) : False := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun l => x l / y l)
    ⟨j, Finset.mem_univ _⟩
  let c := x i / y i
  have hc : 0 < c := (div_pos hj (hy j)).trans_le (hi j (Finset.mem_univ _))
  have hxy : ∀ l, x l ≤ c * y l := fun l =>
    (div_le_iff₀ (hy l)).mp (hi l (Finset.mem_univ _))
  have hmul : (M *ᵥ x) i ≤ (M *ᵥ (c • y)) i := by
    unfold mulVec dotProduct
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hxy l) (hM i l)
  have he : c * y i = x i := div_mul_cancel₀ _ (hy i).ne'
  exact (lt_irrefl (x i)) (calc
    x i ≤ a * (M *ᵥ x) i := hlarge i
    _ ≤ a * (M *ᵥ (c • y)) i := mul_le_mul_of_nonneg_left hmul ha
    _ = c * (a * (M *ᵥ y) i) := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ < c * y i := mul_lt_mul_of_pos_left (hsmall i) hc
    _ = x i := he)

/-- A finite maximum of the ratios on the positive support gives a
single time a strictly below t, even if t itself is critical. -/
lemma no_strict_growth (hM : ∀ i j, 0 ≤ M i j)
    (h : ∀ z, EigenTest M z → t * ‖z‖ ≤ 1)
    {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hstep : ∀ i, 0 < x i → x i < t * (M *ᵥ x) i)
    (j : Fin k) (hj : 0 < x j) : False := by
  let : Nonempty (Fin k) := ⟨j⟩
  let u := M *ᵥ x
  have hu (i) : 0 ≤ u i := Finset.sum_nonneg (s := Finset.univ)
    fun l _ => mul_nonneg (hM i l) (hx l)
  have hup (i) (hi : 0 < x i) : 0 < u i := by
    apply lt_of_le_of_ne (hu i)
    intro he
    have hs : x i < t * u i := hstep i hi
    rw [← he, mul_zero] at hs
    exact hi.not_ge hs.le
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image
    (Finset.univ.filter fun l => 0 < x l) (fun l => x l / u l)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hip := (Finset.mem_filter.mp hi).2
  let a := x i / u i
  have ha : 0 ≤ a := div_nonneg (hx i) (hu i)
  have hat : a < t := (div_lt_iff₀ (hup i hip)).mpr (hstep i hip)
  obtain ⟨y, hy, hy'⟩ := strict_upper hM h ha hat
  apply comparison ha hM hy hy' _ j hj
  intro l
  by_cases hl : 0 < x l
  · exact (div_le_iff₀ (hup l hl)).mp
      (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
  · exact (le_of_not_gt hl).trans (mul_nonneg ha (hu l))

/-- The critical and subcritical cases need only nonnegativity of the kernel. -/
lemma subcritical (hM : ∀ i j, 0 ≤ M i j)
    (h : ∀ z, EigenTest M z → t * ‖z‖ ≤ 1)
    {s : Fin k → ℝ} (hs : ∀ i, s i ≤ 1) (hfix : bpMap M t s = s) :
    ∀ i, s i = 1 := by
  let x := fun i => 1 - s i
  have hx : ∀ i, 0 ≤ x i := fun i => sub_nonneg.mpr (hs i)
  have hstep (i : Fin k) (hi : 0 < x i) : x i < t * (M *ᵥ x) i := by
    have he : Real.exp (-t * (M *ᵥ x) i) = s i := congrFun hfix i
    have hne : -t * (M *ᵥ x) i ≠ 0 := by
      intro hz
      rw [hz, Real.exp_zero] at he
      exact (sub_pos.mp hi).ne' he
    have htan := Real.add_one_lt_exp hne
    rw [he, neg_mul] at htan
    change 1 - s i < _
    linarith only [htan]
  intro i
  by_contra hn
  exact no_strict_growth hM h hx hstep i (sub_pos.mpr (lt_of_le_of_ne (hs i) hn))

end LambertSpectral
