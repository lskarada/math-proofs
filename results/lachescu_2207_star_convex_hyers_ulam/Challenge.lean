-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Lachescu2207StarConvex

/-- `δ`-`ω`-`m`-star-convexity on `C ⊆ ℝ^N` (`δ = 0` is exact `ω`-`m`-star-convexity). -/
def IsDeltaOmegaMStarConvex {N : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin N))) (m δ : ℝ) (ω : ℝ → ℝ)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ lam : ℝ, 0 < lam → lam < 1 →
    Φ ((1 - lam) • x + (lam * m) • y) ≤
      (1 - lam) * Φ x + m * lam * Φ y - m * lam * (1 - lam) * ω ‖x - y‖ + δ

theorem lachescu_2207_problem1_disproof (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ k : ℝ, 0 < k ∧
      ∀ (C : Set (EuclideanSpace ℝ (Fin N))),
        Convex ℝ C → (0 : EuclideanSpace ℝ (Fin N)) ∈ C →
      ∀ (m : ℝ), 0 < m → m ≤ 1 →
      ∀ (ω : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ ω t) → ω 0 = 0 →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (Φ : EuclideanSpace ℝ (Fin N) → ℝ), IsDeltaOmegaMStarConvex C m δ ω Φ →
        ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
          IsDeltaOmegaMStarConvex C m 0 ω Ψ ∧ ∀ x ∈ C, |Φ x - Ψ x| ≤ k * δ := by
  sorry

theorem lachescu_2207_counterexample_m_obstruction (N : ℕ) (hN : 1 ≤ N)
    (C : Set (EuclideanSpace ℝ (Fin N))) (hC : Convex ℝ C)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) (k : ℝ) (hk : 0 < k) :
    ∃ (m : ℝ) (Φ : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < m ∧ m ≤ 1 ∧
      IsDeltaOmegaMStarConvex C m δ (fun t => c * t ^ 2) Φ ∧
      (∃ Ψ₀, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ₀) ∧
      ∀ Ψ, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ →
        k * δ < |Φ 0 - Ψ 0| := by
  sorry

theorem lachescu_2207_counterexample_linear_modulus (N : ℕ) (hN : 1 ≤ N) :
    IsDeltaOmegaMStarConvex (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      1 (1 / 2) id (fun _ => 0) ∧
    ¬ ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDeltaOmegaMStarConvex
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) 1 0 id Ψ := by
  sorry

end Lachescu2207StarConvex
