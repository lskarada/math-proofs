module

public import Marinescu2305ThreeConvex.Defs
import Marinescu2305ThreeConvex.Proof

@[expose] public section

namespace Marinescu2305ThreeConvex

/-- Key intermediate theorem: under tight tangent parabolas on an interval `I`, the derivative
`f'` is convex on `interior I`. -/
theorem marinescu_2305_deriv_convex
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ConvexOn ℝ (interior I) f' :=
  marinescu_2305_deriv_convex_impl I hI f f' hf' htp

/-- Marinescu–Niculescu (arXiv:2305.04353, Problem 1): a function continuous on an interval `I`
and differentiable on `interior I` that admits a tight tangent parabola at every point of
`interior I` is 3-convex on `I`. -/
theorem marinescu_2305_tight_tangent_parabola_three_convex
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf : ContinuousOn f I)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → 0 ≤ dividedDiff3 f x₀ x₁ x₂ x₃ :=
  marinescu_2305_tight_tangent_parabola_three_convex_impl I hI f f' hf hf' htp

end Marinescu2305ThreeConvex
