module

public import CoalescentLambert.Resolvent
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import CoalescentLambert.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

open scoped ENNReal NNReal

open LambertEuler (bpMap picardIter minimalFixedPoint)

namespace LambertSpectral

variable {k : ℕ}

/-- The coordinate test in the dichotomy is exactly membership in the
spectrum of the entrywise complexification. -/
theorem eigenTest_iff_mem_spectrum (M : Matrix (Fin k) (Fin k) ℝ) (z : ℂ) :
    EigenTest M z ↔ z ∈ spectrum ℂ (M.map Complex.ofReal) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (funext he), hv⟩
  intro hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  exact ⟨v, hv.2, fun i => congrFun hv.apply_eq_smul i⟩

/-- The supremum in Mathlib's extended-real radius is a finite maximum.
We identify the maximizing eigenvalue before passing to real numbers. -/
theorem spectralRadius_attained [Nonempty (Fin k)] (M : Matrix (Fin k) (Fin k) ℝ) :
    spectralRadius ℂ (M.map Complex.ofReal) ≠ ∞ ∧
    ∃ z, EigenTest M z ∧ (spectralRadius ℂ (M.map Complex.ofReal)).toReal = ‖z‖ ∧
      ∀ w, EigenTest M w → ‖w‖ ≤ ‖z‖ := by
  let C := M.map Complex.ofReal
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image (spectrum ℂ C) (fun w => ‖w‖₊)
    C.finite_spectrum (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ C)
  have hr : spectralRadius ℂ C = (‖z‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact le_antisymm (iSup₂_le fun w hw => ENNReal.coe_le_coe.mpr (hmax w hw))
      (le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ C) => (‖w‖₊ : ℝ≥0∞)) z hz)
  refine ⟨hr.trans_ne ENNReal.coe_ne_top, z, (eigenTest_iff_mem_spectrum M z).mpr hz,
    (congrArg ENNReal.toReal hr).trans (toReal_coe_nnNorm z), ?_⟩
  exact fun w hw => NNReal.coe_le_coe.mpr (hmax w ((eigenTest_iff_mem_spectrum M w).mp hw))

/-- Both threshold tests, including the non-strict critical endpoint. -/
theorem spectralRadius_tests [Nonempty (Fin k)] (M : Matrix (Fin k) (Fin k) ℝ)
    {t : ℝ} (ht : 0 < t) :
    ((∀ z, EigenTest M z → t * ‖z‖ ≤ 1) ↔
      t * (spectralRadius ℂ (M.map Complex.ofReal)).toReal ≤ 1) ∧
    ((∃ z, EigenTest M z ∧ 1 < t * ‖z‖) ↔
      1 < t * (spectralRadius ℂ (M.map Complex.ofReal)).toReal) := by
  obtain ⟨_, z, hz, hr, hmax⟩ := spectralRadius_attained M
  rw [hr]
  have hle (w : ℂ) (hw : EigenTest M w) : t * ‖w‖ ≤ t * ‖z‖ :=
    mul_le_mul_of_nonneg_left (hmax w hw) ht.le
  exact ⟨⟨fun h => h z hz, fun h w hw => (hle w hw).trans h⟩,
    ⟨fun ⟨w, hw, h⟩ => h.trans_le (hle w hw), fun h => ⟨z, hz, h⟩⟩⟩

/-- The frozen dichotomy stated with Mathlib's complex spectral radius. -/
theorem lambert_spectral_dichotomy_radius {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hne : ∃ a b, 0 < V a b)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j)
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let M : Matrix (Fin k) (Fin k) ℝ := fun i j => V i j * α j
    (t * (spectralRadius ℂ (M.map Complex.ofReal)).toReal ≤ 1 →
      ∀ i, minimalFixedPoint M t i = 1) ∧
    (1 < t * (spectralRadius ℂ (M.map Complex.ofReal)).toReal →
      ∀ i, 0 < minimalFixedPoint M t i ∧ minimalFixedPoint M t i < 1) := by
  intro M
  have : Nonempty (Fin k) := ⟨hne.choose⟩
  obtain ⟨hsub, hsup⟩ := spectralRadius_tests M ht
  have h := lambert_spectral_dichotomy_impl V α hV hne hirr hα ht
  exact ⟨fun hb => h.1 (hsub.mpr hb), fun hb => h.2 (hsup.mpr hb)⟩

end LambertSpectral
