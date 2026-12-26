module

public import CoalescentLambert.Defs
import CoalescentLambert.Proof

@[expose] public section

open Real Filter Set
open scoped Topology BigOperators

namespace LambertEuler

theorem theorem1_irreducible {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : IsIrreducibleNonzero V) (hα : ∀ i, 0 < α i)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) {s₁ : Fin k → ℝ}
    (hs₁_pos : ∀ j, 0 < s₁ j) (hs₁_lt : ∀ j, s₁ j < 1)
    (hs₁_fp : bpMap (weightedMatrix V α) t₁ s₁ = s₁) :
    (∀ i, minimalFixedPoint (weightedMatrix V α) t₂ i < s₁ i) ∧
    (∀ i, α i * minimalFixedPoint (weightedMatrix V α) t₂ i < α i * s₁ i) ∧
    (0 < k →
      ∑ i : Fin k, α i * minimalFixedPoint (weightedMatrix V α) t₂ i <
      ∑ i : Fin k, α i * s₁ i) ∧
    (∀ i, Tendsto (fun t => minimalFixedPoint (weightedMatrix V α) t i)
      atTop (𝓝 0)) :=
  LambertEulerProof.theorem1_irreducible V α hV hα ht₁ ht₁₂ hs₁_pos hs₁_lt hs₁_fp

theorem bipartite_LE_unique {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    (0 < y1 γ t ∧ y1 γ t < γ * t ∧ 0 < y2 γ t ∧ y2 γ t < t) ∧
    (y1 γ t * Real.exp (-y2 γ t) = γ * t * Real.exp (-t) ∧
     y2 γ t * Real.exp (-y1 γ t) = t * Real.exp (-γ * t)) ∧
    (∀ a b : ℝ, 0 < a → a < γ * t → 0 < b → b < t →
      a * Real.exp (-b) = γ * t * Real.exp (-t) →
      b * Real.exp (-a) = t * Real.exp (-γ * t) →
      a = y1 γ t ∧ b = y2 γ t) :=
  LambertEulerProof.bipartite_LE_unique hγ ht

theorem bipartite_y_is_minimalFixedPoint {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    let M := weightedMatrix bipartiteV (bipartiteAlpha γ)
    let s : Fin 2 → ℝ := ![y1 γ t / (γ * t), y2 γ t / t]
    bpMap M t s = s ∧ s = minimalFixedPoint M t :=
  LambertEulerProof.bipartite_y_is_minimalFixedPoint hγ ht

theorem y2_strictAntiOn {γ : ℝ} (hγ : 1 ≤ γ) :
    StrictAntiOn (fun t => y2 γ t) (Ioi (tGel γ)) :=
  LambertEulerProof.y2_strictAntiOn hγ

theorem tendsto_y1Deriv_y2Deriv_tGel {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (fun t => y1Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (γ * (Real.sqrt γ - 3) / (Real.sqrt γ + 1))) ∧
    Tendsto (fun t => y2Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (-(3 * Real.sqrt γ - 1) / (Real.sqrt γ + 1))) :=
  LambertEulerProof.tendsto_y1Deriv_y2Deriv_tGel hγ

theorem uCrit_spec :
    4 < uCrit ∧ uCrit < 5 ∧ HParam uCrit = 0 ∧
      ∀ v, 4 ≤ v → HParam v = 0 → v = uCrit :=
  LambertEulerProof.uCrit_spec

theorem gammaCrit_bounds :
    (32 / 5 : ℝ) < gammaCrit ∧ gammaCrit < 75 / 11 ∧ gammaCrit < 9 :=
  LambertEulerProof.gammaCrit_bounds

theorem theorem2_regime1_strict_lt {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ < gammaCrit) :
    (∀ t, tGel γ < t → y1Deriv γ t < 0) ∧
    StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ)) :=
  LambertEulerProof.theorem2_regime1_strict_lt hγ1 hγ2

theorem theorem2_regime1_critical :
    y1Deriv gammaCrit tCrit = 0 ∧
    (∀ t, tGel gammaCrit < t → t ≠ tCrit → y1Deriv gammaCrit t < 0) ∧
    StrictAntiOn (fun t => y1 gammaCrit t) (Ioi (tGel gammaCrit)) :=
  LambertEulerProof.theorem2_regime1_critical

theorem theorem2_regime2 {γ : ℝ} (hγ1 : gammaCrit < γ) (hγ2 : γ < 9) :
    ∃ tMin tMax : ℝ,
      tGel γ < tMin ∧ tMin < tMax ∧ tMax < 1 ∧
      (∀ t, tGel γ < t → t < tMin → y1Deriv γ t < 0) ∧
      y1Deriv γ tMin = 0 ∧
      (∀ t, tMin < t → t < tMax → 0 < y1Deriv γ t) ∧
      y1Deriv γ tMax = 0 ∧
      (∀ t, tMax < t → y1Deriv γ t < 0) ∧
      StrictAntiOn (fun t => y1 γ t) (Ioc (tGel γ) tMin) ∧
      StrictMonoOn (fun t => y1 γ t) (Icc tMin tMax) ∧
      StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) :=
  LambertEulerProof.theorem2_regime2 hγ1 hγ2

theorem theorem2_regime3 {γ : ℝ} (hγ : 9 ≤ γ) :
    ∃ tMax : ℝ,
      tGel γ < tMax ∧ tMax < 1 ∧
      (∀ t, tGel γ < t → t < tMax → 0 < y1Deriv γ t) ∧
      y1Deriv γ tMax = 0 ∧
      (∀ t, tMax < t → y1Deriv γ t < 0) ∧
      StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) ∧
      StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) :=
  LambertEulerProof.theorem2_regime3 hγ

theorem theorem2_complete_phase_diagram :
    (∀ γ, 1 ≤ γ → ∀ t, tGel γ < t → y1 γ t * y2 γ t < 1) ∧
    (∀ γ, 1 ≤ γ → StrictAntiOn (fun t => y2 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, 1 ≤ γ →
      Tendsto (fun t => y1Deriv γ t) (𝓝[>] (tGel γ))
        (𝓝 (γ * (Real.sqrt γ - 3) / (Real.sqrt γ + 1))) ∧
      Tendsto (fun t => y2Deriv γ t) (𝓝[>] (tGel γ))
        (𝓝 (-(3 * Real.sqrt γ - 1) / (Real.sqrt γ + 1)))) ∧
    ((32 / 5 : ℝ) < gammaCrit ∧ gammaCrit < 75 / 11 ∧ gammaCrit < 9) ∧
    (∀ γ, 1 ≤ γ → γ ≤ gammaCrit → StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, gammaCrit < γ → γ < 9 →
      ∃ tMin tMax : ℝ, tGel γ < tMin ∧ tMin < tMax ∧ tMax < 1 ∧
        StrictAntiOn (fun t => y1 γ t) (Ioc (tGel γ) tMin) ∧
        StrictMonoOn (fun t => y1 γ t) (Icc tMin tMax) ∧
        StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
        ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, 9 ≤ γ →
      ∃ tMax : ℝ, tGel γ < tMax ∧ tMax < 1 ∧
        StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) ∧
        StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
        ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) :=
  LambertEulerProof.theorem2_complete_phase_diagram

end LambertEuler
