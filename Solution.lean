module

public import Lachescu2207StarConvex.Defs
import Lachescu2207StarConvex.Proof

@[expose] public section

namespace Lachescu2207StarConvex

theorem lachescu_2207_problem1_disproof (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ k : ℝ, 0 < k ∧
      ∀ (C : Set (EuclideanSpace ℝ (Fin N))),
        Convex ℝ C → (0 : EuclideanSpace ℝ (Fin N)) ∈ C →
      ∀ (m : ℝ), 0 < m → m ≤ 1 →
      ∀ (ω : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ ω t) → ω 0 = 0 →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (Φ : EuclideanSpace ℝ (Fin N) → ℝ), IsDeltaOmegaMStarConvex C m δ ω Φ →
        ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
          IsDeltaOmegaMStarConvex C m 0 ω Ψ ∧ ∀ x ∈ C, |Φ x - Ψ x| ≤ k * δ :=
  lachescu_2207_problem1_disproof_impl N hN

theorem lachescu_2207_counterexample_m_obstruction (N : ℕ) (hN : 1 ≤ N)
    (C : Set (EuclideanSpace ℝ (Fin N))) (hC : Convex ℝ C)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) (k : ℝ) (hk : 0 < k) :
    ∃ (m : ℝ) (Φ : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < m ∧ m ≤ 1 ∧
      IsDeltaOmegaMStarConvex C m δ (fun t => c * t ^ 2) Φ ∧
      (∃ Ψ₀, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ₀) ∧
      ∀ Ψ, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ →
        k * δ < |Φ 0 - Ψ 0| :=
  lachescu_2207_counterexample_m_obstruction_impl N hN C hC h0 c hc δ hδ k hk

theorem lachescu_2207_counterexample_linear_modulus (N : ℕ) (hN : 1 ≤ N) :
    IsDeltaOmegaMStarConvex (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      1 (1 / 2) id (fun _ => 0) ∧
    ¬ ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDeltaOmegaMStarConvex
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) 1 0 id Ψ :=
  lachescu_2207_counterexample_linear_modulus_impl N hN

end Lachescu2207StarConvex
