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

end Lachescu2207StarConvex
