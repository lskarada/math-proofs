module

import CoalescentLambert.Defs
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LambertEuler
namespace LambertRegionCheck

/-- The scalar critical point is positive, fixed, and on the spectral boundary. -/
theorem critical :
    let V : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let u : Fin 1 → ℝ := fun _ => 1
    IsIrreducibleNonzero V ∧ (∀ i, 0 < u i) ∧ bpMap V 1 u = u ∧
      (∀ i, u i * Real.exp (-(∑ j, V i j * u j)) =
        1 * u i * Real.exp (-1 * ∑ j, V i j * u j)) ∧
      spectralRadius ℂ ((weightedMatrix V u).map Complex.ofReal) = 1 := by
  intro V u
  refine ⟨⟨fun _ _ => zero_le_one, ⟨0, 0, zero_lt_one⟩,
    fun _ _ => Relation.ReflTransGen.single zero_lt_one⟩, fun _ => zero_lt_one,
    ?_, ?_, ?_⟩
  · funext i
    simp [bpMap, u]
  · simp
  · have h : (weightedMatrix V u).map Complex.ofReal = 1 := by
      ext i j
      simp [weightedMatrix, V, u, Matrix.one_apply, Subsingleton.elim i j]
    rw [h, spectrum.spectralRadius_one]

/-- Without the region constraint there are two positive scalar solutions. -/
theorem target_not_trivial
    (h : ∀ t : ℝ, 0 < t → ∀ z : ℝ, 0 < z →
      z * Real.exp (-z) = t * Real.exp (-t) → z = t) : False := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have heq := h (Real.log 2 + Real.log 2) (add_pos hl hl) _ hl (by
    rw [neg_add, Real.exp_add, he]
    ring)
  linarith

end LambertRegionCheck
