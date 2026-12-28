module

public import Lachescu2207StarConvex.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Lachescu2207StarConvex

/-- Known positive case: for `m = 1`, `ω = 0`, `Φ = 0` is `δ`-`ω`-`1`-star-convex and has
exact `Ψ = 0` with zero error. -/
theorem sanity_positive_zero (N : ℕ) (C : Set (EuclideanSpace ℝ (Fin N)))
    (δ : ℝ) (hδ : 0 ≤ δ) (k : ℝ) (hk : 0 ≤ k) :
    IsDeltaOmegaMStarConvex C 1 δ (fun _ => 0) (fun _ => 0) ∧
    ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDeltaOmegaMStarConvex C 1 0 (fun _ => 0) Ψ ∧
      ∀ x ∈ C, |(0 : ℝ) - Ψ x| ≤ k * δ := by
  refine ⟨?_, fun _ => 0, ?_, ?_⟩
  · intro x _ y _ lam _ _
    linarith
  · intro x _ y _ lam _ _
    linarith
  · intro x _
    simp only [sub_self, abs_zero]
    positivity

/-- Non-vacuity witness: `Ψ₀(x) = c * ‖x‖^2` is exact `0`-`ω`-`m`-star-convex for
`ω(t) = c * t^2`, every `m ∈ (0, 1]`, and every `c ≥ 0`. -/
theorem sanity_nonvacuity_quadratic (N : ℕ) (C : Set (EuclideanSpace ℝ (Fin N)))
    (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) (fun x => c * ‖x‖ ^ 2) := by
  intro x _ y _ lam hlam0 hlam1
  have hadd : ‖(1 - lam) • x + (lam * m) • y‖ ^ 2 =
      (1 - lam) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - lam) * (lam * m) * @inner ℝ _ _ x y +
        (lam * m) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x y + ‖y‖ ^ 2 :=
    norm_sub_sq_real x y
  have hslack :
      0 ≤ c * (1 - m) * lam * ((1 - lam) * ‖x‖ ^ 2 + m * lam * ‖y‖ ^ 2) := by
    positivity
  dsimp only
  rw [hadd, hsub]
  have hid :
      (1 - lam) * (c * ‖x‖ ^ 2) + m * lam * (c * ‖y‖ ^ 2) -
        m * lam * (1 - lam) * (c * (‖x‖ ^ 2 - 2 * @inner ℝ _ _ x y + ‖y‖ ^ 2)) + 0 -
        c * ((1 - lam) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - lam) * (lam * m) * @inner ℝ _ _ x y +
          (lam * m) ^ 2 * ‖y‖ ^ 2) =
      c * (1 - m) * lam * ((1 - lam) * ‖x‖ ^ 2 + m * lam * ‖y‖ ^ 2) := by
    ring
  linarith [hid, hslack]

/-- Anti-tautology (`target_not_trivial`): at `m = 1, ω = 0` on `ℝ^1` (`C = Set.univ`),
the constant function `Φ(x) = δ` is `δ`-`0`-`1`-star-convex and DOES have exact `Ψ = 0`
within `1 * δ`, showing `m < 1` (for CE1) and `ω = id` (for CE2) are genuinely needed. -/
theorem target_not_trivial (δ : ℝ) (hδ : 0 < δ) :
    IsDeltaOmegaMStarConvex (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      1 δ (fun _ => 0) (fun _ => δ) ∧
    ∃ Ψ : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsDeltaOmegaMStarConvex (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        1 0 (fun _ => 0) Ψ ∧
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), |δ - Ψ x| ≤ 1 * δ := by
  refine ⟨?_, fun _ => 0, ?_, ?_⟩
  · intro x _ y _ lam _ _
    linarith
  · intro x _ y _ lam _ _
    linarith
  · intro x _
    rw [sub_zero, abs_of_pos hδ, one_mul]

end Lachescu2207StarConvex
