module

public import Marinescu2305ThreeConvex.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Marinescu2305ThreeConvex

/-- Positive sanity check: `f(x) = x ^ 3` has derivative `3 * x ^ 2` everywhere. -/
theorem cube_hasDerivAt (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * a ^ 2) a := by
  simpa using hasDerivAt_pow 3 a

/-- Positive sanity check: `f(x) = x ^ 3` admits tight tangent parabolas on any set `I`
with quadratic coefficient `c_a = 3 * a`. -/
theorem cube_hasTightTangentParabolas (I : Set ℝ) :
    HasTightTangentParabolas I (fun x : ℝ => x ^ 3) (fun x : ℝ => 3 * x ^ 2) := by
  intro a _
  refine ⟨3 * a, ?_, ?_⟩
  · intro x _ hxa
    have hdiff : x ^ 3 - (a ^ 3 + 3 * a ^ 2 * (x - a) + 3 * a * (x - a) ^ 2) = (x - a) ^ 3 := by
      ring
    have hle : (x - a) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (x - a)]
    linarith
  · intro x _ hax
    have hdiff : x ^ 3 - (a ^ 3 + 3 * a ^ 2 * (x - a) + 3 * a * (x - a) ^ 2) = (x - a) ^ 3 := by
      ring
    have hge : 0 ≤ (x - a) ^ 3 := by nlinarith [sq_nonneg (x - a)]
    linarith

/-- Positive sanity check: the third divided difference of `x ^ 3` on any strictly increasing
quadruple equals `1`. -/
theorem cube_dividedDiff3_eq_one {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    dividedDiff3 (fun x : ℝ => x ^ 3) x₀ x₁ x₂ x₃ = 1 := by
  unfold dividedDiff3
  have h10 : x₁ - x₀ ≠ 0 := by linarith
  have h21 : x₂ - x₁ ≠ 0 := by linarith
  have h32 : x₃ - x₂ ≠ 0 := by linarith
  have h20 : x₂ - x₀ ≠ 0 := by linarith
  have h31 : x₃ - x₁ ≠ 0 := by linarith
  have h30 : x₃ - x₀ ≠ 0 := by linarith
  field_simp
  ring

/-- Positive sanity check on `[0, 1]`: `f(x) = x ^ 3` satisfies all hypotheses (interval,
continuity, differentiability, tight tangent parabolas) and both conclusions (convex derivative
and nonnegative third divided differences). -/
theorem cube_positive_case_Icc :
    (Set.Icc (0 : ℝ) 1).OrdConnected ∧
    ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc (0 : ℝ) 1) ∧
    (∀ a ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt (fun x : ℝ => x ^ 3) (3 * a ^ 2) a) ∧
    HasTightTangentParabolas (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x ^ 3) (fun x : ℝ => 3 * x ^ 2) ∧
    ConvexOn ℝ (interior (Set.Icc (0 : ℝ) 1)) (fun x : ℝ => 3 * x ^ 2) ∧
    (∀ x₀ x₁ x₂ x₃ : ℝ,
      x₀ ∈ Set.Icc (0 : ℝ) 1 → x₁ ∈ Set.Icc (0 : ℝ) 1 →
      x₂ ∈ Set.Icc (0 : ℝ) 1 → x₃ ∈ Set.Icc (0 : ℝ) 1 →
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → 0 ≤ dividedDiff3 (fun x : ℝ => x ^ 3) x₀ x₁ x₂ x₃) := by
  refine ⟨Set.ordConnected_Icc, (continuous_pow 3).continuousOn,
    fun a _ => cube_hasDerivAt a, cube_hasTightTangentParabolas _, ?_, ?_⟩
  · refine ⟨(convex_Icc (0 : ℝ) 1).interior, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hgap :
        a * (3 * x ^ 2) + b * (3 * y ^ 2) - 3 * (a * x + b * y) ^ 2 =
          3 * a * b * (x - y) ^ 2 := by
      have h1 : a + b = 1 := hab
      calc
        a * (3 * x ^ 2) + b * (3 * y ^ 2) - 3 * (a * x + b * y) ^ 2
            = 3 * (a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2) := by
                rw [h1]; ring
        _ = 3 * a * b * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ 3 * a * b * (x - y) ^ 2 := by positivity
    linarith
  · intro x₀ x₁ x₂ x₃ _ _ _ _ h01 h12 h23
    rw [cube_dividedDiff3_eq_one h01 h12 h23]
    norm_num

/-- Non-triviality check: `f(x) = -(x ^ 3)` on `Set.univ` is continuous and differentiable
everywhere, yet violates `HasTightTangentParabolas`, `ConvexOn ℝ (interior Set.univ) f'`,
and `0 ≤ dividedDiff3` (taking value `-1 < 0` on `0 < 1 < 2 < 3`). -/
theorem target_not_trivial :
    (Set.univ : Set ℝ).OrdConnected ∧
    ContinuousOn (fun x : ℝ => -(x ^ 3)) Set.univ ∧
    (∀ a ∈ interior (Set.univ : Set ℝ), HasDerivAt (fun x : ℝ => -(x ^ 3)) (-(3 * a ^ 2)) a) ∧
    ¬ HasTightTangentParabolas Set.univ (fun x : ℝ => -(x ^ 3)) (fun x : ℝ => -(3 * x ^ 2)) ∧
    ¬ ConvexOn ℝ (interior (Set.univ : Set ℝ)) (fun x : ℝ => -(3 * x ^ 2)) ∧
    dividedDiff3 (fun x : ℝ => -(x ^ 3)) 0 1 2 3 = -1 ∧
    ¬ (∀ x₀ x₁ x₂ x₃ : ℝ,
        x₀ ∈ (Set.univ : Set ℝ) → x₁ ∈ (Set.univ : Set ℝ) →
        x₂ ∈ (Set.univ : Set ℝ) → x₃ ∈ (Set.univ : Set ℝ) →
        x₀ < x₁ → x₁ < x₂ → x₂ < x₃ →
        0 ≤ dividedDiff3 (fun x : ℝ => -(x ^ 3)) x₀ x₁ x₂ x₃) := by
  have hdd : dividedDiff3 (fun x : ℝ => -(x ^ 3)) 0 1 2 3 = -1 := by
    norm_num [dividedDiff3]
  refine ⟨Set.ordConnected_univ, (continuous_pow 3).neg.continuousOn,
    fun a _ => (cube_hasDerivAt a).neg, ?_, ?_, hdd, ?_⟩
  · intro htp
    have h0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
    obtain ⟨c, hle, hge⟩ := htp 0 h0
    have h1 := hle (-1) (Set.mem_univ _) (by norm_num)
    have h2 := hge 1 (Set.mem_univ _) (by norm_num)
    norm_num at h1 h2
    linarith
  · intro hconv
    have hmem : ∀ x : ℝ, x ∈ interior (Set.univ : Set ℝ) := by simp
    have h := hconv.2 (hmem (-1)) (hmem 1)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    norm_num at h
  · intro h3
    have h := h3 0 1 2 3 (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (by norm_num) (by norm_num) (by norm_num)
    linarith

end Marinescu2305ThreeConvex
