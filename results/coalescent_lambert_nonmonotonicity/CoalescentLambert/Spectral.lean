module

public import CoalescentLambert.Defs
import CoalescentLambert.Subcritical
import CoalescentLambert.Supercritical
import CoalescentLambert.Proof

@[expose] public section

open Filter
open scoped Topology BigOperators

open LambertEuler (bpMap picardIter minimalFixedPoint)

namespace LambertSpectral

/-- Convergence, positivity, fixedness and leastness of the Picard limit. -/
lemma picard_spec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (ht : 0 < t) :
    Tendsto (picardIter M t) atTop (𝓝 (minimalFixedPoint M t)) ∧
    (∀ i, 0 < minimalFixedPoint M t i ∧ minimalFixedPoint M t i ≤ 1) ∧
    bpMap M t (minimalFixedPoint M t) = minimalFixedPoint M t ∧
    (∀ u : Fin k → ℝ, (∀ i, 0 ≤ u i) → (∀ i, bpMap M t u i ≤ u i) →
      ∀ i, minimalFixedPoint M t i ≤ u i) := by
  exact ⟨LambertEulerProof.tendsto_picardIter hM ht.le,
    LambertEulerProof.minimalFixedPoint_spec hM ht.le⟩

theorem lambert_spectral_dichotomy_impl {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hne : ∃ a b, 0 < V a b)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j)
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let M : Matrix (Fin k) (Fin k) ℝ := fun i j => V i j * α j
    let isEigen := fun z : ℂ => ∃ v : Fin k → ℂ, v ≠ 0 ∧
      ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i
    ((∀ z, isEigen z → t * ‖z‖ ≤ 1) → ∀ i, minimalFixedPoint M t i = 1) ∧
    ((∃ z, isEigen z ∧ 1 < t * ‖z‖) →
      ∀ i, 0 < minimalFixedPoint M t i ∧ minimalFixedPoint M t i < 1) := by
  intro M isEigen
  have hM : ∀ i j, 0 ≤ M i j :=
    (LambertEulerProof.irreducible_nonzero_weighted_properties V α ⟨hV, hne, hirr⟩ hα).1
  obtain ⟨_, hs, hfix, hmin⟩ := picard_spec hM ht
  have hs1 := fun i => (hs i).2
  constructor
  · intro h
    exact subcritical hM h hs1 hfix
  rintro ⟨z, he, hz⟩ i
  obtain ⟨u, hu, hsub, j, hj⟩ := strict_supersolution hM ht he hz
  have hp : Relation.ReflTransGen (fun a b => 0 < M a b) i j :=
    Relation.ReflTransGen.mono (r := fun a b => 0 < V a b)
      (fun _ b hab => mul_pos hab (hα b)) i j (hirr i j)
  exact ⟨(hs i).1, propagate hM ht hs1 hfix hp ((hmin u hu hsub j).trans_lt hj)⟩

end LambertSpectral
