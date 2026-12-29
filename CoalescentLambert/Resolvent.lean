module

public import CoalescentLambert.Defs
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

@[expose] public section

open Matrix
open scoped BigOperators

namespace LambertSpectral

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}

def EigenTest (M : Matrix (Fin k) (Fin k) ℝ) (z : ℂ) : Prop :=
  ∃ v : Fin k → ℂ, v ≠ 0 ∧ ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i

/-- A singularity of the real pencil before time t violates the spectral bound. -/
lemma pencil_nonsingular (h : ∀ z, EigenTest M z → t * ‖z‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    (1 - a • M).det ≠ 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  intro hdet
  obtain ⟨u, hu, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at he
  have hev : EigenTest M (↑(a⁻¹) : ℂ) := by
    refine ⟨fun i => ↑(u i), ?_, ?_⟩
    · intro hzero
      apply hu
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun hzero i)
    intro i
    have hu' : (∑ j, M i j * u j) = a⁻¹ * u i := by
      have hi : u i = a * (∑ j, M i j * u j) := congrFun he i
      rw [hi, inv_mul_cancel_left₀ ha.ne']
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
      congrArg Complex.ofReal hu'
  have hb := h _ hev
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
    ← div_eq_mul_inv, div_le_iff₀ ha, one_mul] at hb
  exact hat.not_ge hb

lemma pos_until {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : 0 < g 0) (hstep : ∀ z, 0 ≤ z → z ≤ a → 0 ≤ g z → 0 < g z) : 0 < g a := by
  by_contra! h
  obtain ⟨z, ⟨hz, hza⟩, he⟩ := intermediate_value_Icc' ha hg.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g a) (g 0) from ⟨h, h0.le⟩)
  exact (hstep z hz hza he.ge).ne' he

/-- A positive strict upper comparison vector exists at every earlier time.
The intermediate value argument uses the minimum coordinate of the adjugate
solution, so it also works for imprimitive matrices and at the threshold. -/
lemma strict_upper [Nonempty (Fin k)] (hM : ∀ i j, 0 ≤ M i j)
    (h : ∀ z, EigenTest M z → t * ‖z‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    ∃ y : Fin k → ℝ, (∀ i, 0 < y i) ∧ (∀ i, a * (M *ᵥ y) i < y i) := by
  let C (z : ℝ) := 1 - z • M
  have hc : Continuous C := continuous_const.sub (continuous_id.smul continuous_const)
  have hc0 : C 0 = 1 := by simp [C]
  have hp : ∀ z, 0 ≤ z → z ≤ a → 0 < (C z).det := by
    intro z hz hza
    apply pos_until hz hc.matrix_det
    · simp [hc0]
    intro w hw hwz hn
    exact lt_of_le_of_ne hn (pencil_nonsingular h hw ((hwz.trans hza).trans_lt hat)).symm
  let b (z : ℝ) := (C z).adjugate *ᵥ (fun _ => (1 : ℝ))
  have hb : Continuous b := hc.matrix_adjugate.matrix_mulVec continuous_const
  have hid (z : ℝ) (i : Fin k) : b z i - z * (M *ᵥ b z) i = (C z).det := by
    have he : C z *ᵥ b z = (C z).det • (fun _ => (1 : ℝ)) := by
      unfold b
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    conv_lhs at he => lhs; unfold C
    rw [sub_mulVec, one_mulVec, smul_mulVec] at he
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] using congrFun he i
  let d (z : ℝ) := Finset.univ.inf' Finset.univ_nonempty (b z)
  have hd : Continuous d := Continuous.finset_inf'_apply
    (f := fun i z => b z i) Finset.univ_nonempty (fun i _ => (continuous_apply i).comp hb)
  have hdpos : 0 < d a := by
    apply pos_until ha hd
    · apply (Finset.lt_inf'_iff _).mpr
      intro i _
      simp [b, hc0]
    intro z hz hza hmin
    have hn : ∀ j, 0 ≤ b z j := fun j => (Finset.le_inf'_iff _ _).mp hmin j (Finset.mem_univ j)
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    have hv : 0 ≤ (M *ᵥ b z) i :=
      Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (hM i j) (hn j)
    exact lt_of_lt_of_le (show 0 < b z i - z * (M *ᵥ b z) i by rw [hid]; exact hp z hz hza)
      (sub_le_self _ (mul_nonneg hz hv))
  refine ⟨b a, fun i => (Finset.lt_inf'_iff _).mp hdpos i (Finset.mem_univ i), fun i => ?_⟩
  exact sub_pos.mp ((hid a i).symm ▸ hp a ha le_rfl : 0 < b a i - a * (M *ᵥ b a) i)

end LambertSpectral
