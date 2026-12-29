module

public import CoalescentLambert.Radius
import CoalescentLambert.Spectral
import CoalescentLambert.Proof
import Mathlib.Tactic.Ring

@[expose] public section

open Filter LambertEuler LambertSpectral
open scoped Topology BigOperators

namespace LambertRegion

variable {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} {α v z : Fin k → ℝ} {t : ℝ}

/-- Normalizing by the initial masses converts the Lambert–Euler equation to
the branching fixed-point equation, with no upper bound on the solution. -/
lemma fixed_iff_equation (ht : 0 < t) (hα : ∀ i, 0 < α i)
    (hz : ∀ i, z i = t * α i * v i) :
    bpMap (weightedMatrix V α) t v = v ↔
      ∀ i, z i * Real.exp (-(∑ j, V i j * z j)) =
        t * α i * Real.exp (-t * ∑ j, V i j * α j) := by
  have he (i) : bpMap (weightedMatrix V α) t v i * Real.exp (-(∑ j, V i j * z j)) =
      Real.exp (-t * ∑ j, V i j * α j) := by
    unfold bpMap weightedMatrix
    rw [← Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  constructor
  · intro h i
    rw [← he i, h, ← mul_assoc, ← hz i]
  intro h
  funext i
  apply mul_right_cancel₀ (Real.exp_pos (-(∑ j, V i j * z j))).ne'
  apply mul_left_cancel₀ (mul_pos ht (hα i)).ne'
  rw [he i, ← mul_assoc, ← hz i]
  exact (h i).symm

/-- Recenter the branching map at any fixed point by multiplying coordinates. -/
lemma bpMap_rescale (hz : ∀ i, z i = t * α i * v i)
    (hfix : bpMap (weightedMatrix V α) t v = v) (u : Fin k → ℝ) (i : Fin k) :
    bpMap (weightedMatrix V α) t (fun j => v j * u j) i =
      v i * bpMap (weightedMatrix V z) 1 u i := by
  conv_rhs => lhs; rw [← hfix]
  unfold bpMap weightedMatrix
  rw [← Real.exp_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz j]
  ring

/-- Zero is invariant under coordinatewise scaling, so the identity holds
at every step of the iteration and passes to its limit. -/
lemma minimal_rescale (hV : ∀ i j, 0 ≤ V i j) (hα : ∀ i, 0 < α i) (ht : 0 < t)
    (hzpos : ∀ i, 0 < z i) (hz : ∀ i, z i = t * α i * v i)
    (hfix : bpMap (weightedMatrix V α) t v = v) (i : Fin k) :
    minimalFixedPoint (weightedMatrix V α) t i =
      v i * minimalFixedPoint (weightedMatrix V z) 1 i := by
  have hiter (n : ℕ) : picardIter (weightedMatrix V α) t n =
      fun j => v j * picardIter (weightedMatrix V z) 1 n j := by
    induction n with
    | zero => simp [picardIter]
    | succ n ih =>
      rw [picardIter, ih]
      exact funext (bpMap_rescale hz hfix _)
  have hA : IsNonnegMatrix (weightedMatrix V α) :=
    fun a b => mul_nonneg (hV a b) (hα b).le
  have hB : IsNonnegMatrix (weightedMatrix V z) :=
    fun a b => mul_nonneg (hV a b) (hzpos b).le
  have hs := tendsto_pi_nhds.mp (picard_spec hA ht).1 i
  have hu := tendsto_pi_nhds.mp (picard_spec hB zero_lt_one).1 i
  exact tendsto_nhds_unique (hs.congr fun n => congrFun (hiter n) i)
    (hu.const_mul (v i))

/-- The closed radius condition is equivalent to the rescaled Picard
limit being identically one. The radius is finite by spectral attainment. -/
lemma radius_iff_one (hV : IsIrreducibleNonzero V) (hz : ∀ i, 0 < z i) :
    spectralRadius ℂ ((weightedMatrix V z).map Complex.ofReal) ≤ 1 ↔
      ∀ i, minimalFixedPoint (weightedMatrix V z) 1 i = 1 := by
  obtain ⟨hnn, hne, hirr⟩ := hV
  have : Nonempty (Fin k) := ⟨hne.choose⟩
  obtain ⟨hsub, hsup⟩ := lambert_spectral_dichotomy_radius V z hnn hne hirr hz zero_lt_one
  rw [← ENNReal.toReal_le_toReal (spectralRadius_attained (weightedMatrix V z)).1
    ENNReal.one_ne_top, ENNReal.toReal_one]
  constructor
  · intro h
    exact hsub (by rw [one_mul]; exact h)
  intro h
  by_contra! hgt
  exact (hsup (by rw [one_mul]; exact hgt) hne.choose).2.ne (h hne.choose)

/-- The Picard limit selects the unique positive solution in the closed spectral region. -/
theorem lambert_region_unique_impl {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hne : ∃ a b, 0 < V a b)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j)
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let A : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun z i j => V i j * z j
    let s := minimalFixedPoint (A α) t
    let y := fun i => t * α i * s i
    let good := fun z : Fin k → ℝ =>
      (∀ i, 0 < z i) ∧
      (∀ i, z i * Real.exp (-(∑ j, V i j * z j)) =
        t * α i * Real.exp (-t * ∑ j, V i j * α j)) ∧
      spectralRadius ℂ ((A z).map Complex.ofReal) ≤ 1
    Tendsto (picardIter (A α) t) atTop (𝓝 s) ∧ good y ∧ ∀ z, good z → z = y := by
  intro A s y good
  have hA : IsNonnegMatrix (A α) := fun i j => mul_nonneg (hV i j) (hα j).le
  obtain ⟨hconv, hs, hfix, _⟩ := picard_spec hA ht
  have hy (i) : 0 < y i := mul_pos (mul_pos ht (hα i)) (hs i).1
  have hydef (i) : y i = t * α i * s i := rfl
  have hirred : IsIrreducibleNonzero V := ⟨hV, hne, hirr⟩
  refine ⟨hconv, ⟨hy, (fixed_iff_equation ht hα hydef).mp hfix, ?_⟩, ?_⟩
  · apply (radius_iff_one hirred hy).mpr
    intro i
    apply mul_left_cancel₀ (hs i).1.ne'
    rw [mul_one]
    exact (minimal_rescale hV hα ht hy hydef hfix i).symm
  rintro z ⟨hz, heq, hrad⟩
  let v := fun i => z i / (t * α i)
  have hzdef (i) : z i = t * α i * v i :=
    (mul_div_cancel₀ _ (mul_pos ht (hα i)).ne').symm
  have hv := (fixed_iff_equation (V := V) ht hα hzdef).mpr heq
  have hu := (radius_iff_one hirred hz).mp hrad
  funext i
  have hsi : s i = v i * minimalFixedPoint (weightedMatrix V z) 1 i :=
    minimal_rescale hV hα ht hz hzdef hv i
  rw [hu i, mul_one] at hsi
  rw [hydef i, hsi, ← hzdef i]

/-- Above the spectral threshold the first Picard limit itself supplies
all fixed-point hypotheses for the strict mass comparison and decay. -/
theorem theorem1_supercritical (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : IsIrreducibleNonzero V) (hα : ∀ i, 0 < α i)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hcrit : 1 < t₁ * (spectralRadius ℂ ((weightedMatrix V α).map Complex.ofReal)).toReal) :
    let M := weightedMatrix V α
    (∀ i, minimalFixedPoint M t₂ i < minimalFixedPoint M t₁ i) ∧
    (∀ i, α i * minimalFixedPoint M t₂ i < α i * minimalFixedPoint M t₁ i) ∧
    (∑ i, α i * minimalFixedPoint M t₂ i < ∑ i, α i * minimalFixedPoint M t₁ i) ∧
    (∀ i, Tendsto (fun t => minimalFixedPoint M t i) atTop (𝓝 0)) := by
  intro M
  have hs := (lambert_spectral_dichotomy_radius V α hV.1 hV.2.1 hV.2.2 hα ht₁).2 hcrit
  have hM : IsNonnegMatrix M := fun i j => mul_nonneg (hV.1 i j) (hα j).le
  have hfix := (picard_spec hM ht₁).2.2.1
  have h := LambertEulerProof.theorem1_irreducible V α hV hα ht₁ ht₁₂
    (fun i => (hs i).1) (fun i => (hs i).2) hfix
  exact ⟨h.1, h.2.1, h.2.2.1 (Fin.pos hV.2.1.choose), h.2.2.2⟩

end LambertRegion
