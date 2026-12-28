module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace Marinescu2305ThreeConvex

/-- Third divided difference `[x₀, x₁, x₂, x₃; f]` defined recursively. -/
noncomputable def dividedDiff3 (f : ℝ → ℝ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  let d1 a b := (f b - f a) / (b - a)
  let d2 a b c := (d1 b c - d1 a b) / (c - a)
  (d2 x₁ x₂ x₃ - d2 x₀ x₁ x₂) / (x₃ - x₀)

/-- `f` admits a tight tangent parabola at every `a ∈ interior I`: there exists `c : ℝ` such
that `P(x) = f a + f' a * (x - a) + c * (x - a) ^ 2` lies above `f` on `I ∩ (-∞, a]` and below
`f` on `I ∩ [a, ∞)`. -/
def HasTightTangentParabolas (I : Set ℝ) (f f' : ℝ → ℝ) : Prop :=
  ∀ a ∈ interior I, ∃ c : ℝ,
    (∀ x ∈ I, x ≤ a → f x ≤ f a + f' a * (x - a) + c * (x - a) ^ 2) ∧
    (∀ x ∈ I, a ≤ x → f a + f' a * (x - a) + c * (x - a) ^ 2 ≤ f x)

end Marinescu2305ThreeConvex
