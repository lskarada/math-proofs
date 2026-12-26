-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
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

/-- Key intermediate theorem: under tight tangent parabolas on an interval `I`, the derivative
`f'` is convex on `interior I`. -/
theorem marinescu_2305_deriv_convex
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ConvexOn ℝ (interior I) f' := by
  sorry

/-- Marinescu–Niculescu (arXiv:2305.04353, Problem 1): a function continuous on an interval `I`
and differentiable on `interior I` that admits a tight tangent parabola at every point of
`interior I` is 3-convex on `I`. -/
theorem marinescu_2305_tight_tangent_parabola_three_convex
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf : ContinuousOn f I)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → 0 ≤ dividedDiff3 f x₀ x₁ x₂ x₃ := by
  sorry

end Marinescu2305ThreeConvex
