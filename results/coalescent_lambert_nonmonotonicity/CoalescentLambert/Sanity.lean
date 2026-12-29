module

public import CoalescentLambert.Proof
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sanity, Non-Vacuity, Known-Case, and Anti-Tautology Checks for `Challenge.lean`

Instantiates both Theorem 1 and Theorem 2 of `Challenge.lean` on concrete parameter regimes:
- Explicit closed-form nontrivial fixed point for `k = 2`, `V = [[0,1],[1,0]]`, `α = (1, 1)` at
  `t₁ = 2 log 2` (`s = (1/2, 1/2)`, `y₁ = y₂ = log 2`), confirming non-vacuity of Theorem 1 and
  exact agreement of `y1`, `y2` with closed-form solutions.
- Concrete benchmark ratios across all three regimes of Theorem 2:
  - `γ = 1` (symmetric Regime I, exact gelation right derivatives `-1` and `-1`),
  - `γ = 32/5` (cubic double-root boundary strictly inside Regime I, `P_{32/5}(5/8) = 0`),
  - `γ = 15/2` (AKOS Fig. 1 benchmark `α = (15, 2)` strictly inside Regime II),
  - `γ = 9` (Regime II/III boundary with zero initial slope `y₁'(1/3⁺) = 0`, `y₂'(1/3⁺) = -2`),
  - `γ = 10` (strict Regime III interior with strictly positive initial slope `y₁'(t_gel⁺) > 0`).
- Anti-tautology checks proving that dropping hypotheses (`HasPosRow`, `γ ≤ gammaCrit`, `t > tGel γ`)
  makes the corresponding conclusions strictly FALSE.
-/

open Real Filter Set LambertEuler LambertEulerProof
open scoped Topology BigOperators

namespace LambertEulerSanity

/-! ## 1. Concrete Known-Case & Non-Vacuity Check for Theorem 1 and `(y1, y2)` -/

/-- At `k = 2`, `V = [[0,1],[1,0]]`, `α = (1, 1)`, `t₁ = 2 log 2 > 1 = T_gel(1)`, the vector
`s₁ = (1/2, 1/2) ∈ (0, 1)^2` is an explicit nontrivial fixed point of `bpMap M t₁`,
and `(y₁(1, 2 log 2), y₂(1, 2 log 2)) = (log 2, log 2)` exactly. -/
theorem sanity_theorem1_explicit_bipartite_case :
    let M := weightedMatrix bipartiteV (bipartiteAlpha 1)
    let t₁ : ℝ := 2 * Real.log 2
    let s₁ : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
    IsIrreducibleNonzero bipartiteV ∧
    1 < t₁ ∧ t₁ < 2 ∧
    bpMap M t₁ s₁ = s₁ ∧
    y1 1 t₁ = Real.log 2 ∧ y2 1 t₁ = Real.log 2 ∧
    (∀ i : Fin 2, minimalFixedPoint M 2 i < 1 / 2) ∧
    (∑ i : Fin 2, bipartiteAlpha 1 i * minimalFixedPoint M 2 i < 1) ∧
    (∀ i : Fin 2, Tendsto (fun t => minimalFixedPoint M t i) atTop (𝓝 0)) := by
  dsimp only
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have ht1_gt1 : (1 : ℝ) < 2 * Real.log 2 := by linarith
  have ht1_lt2 : 2 * Real.log 2 < 2 := by linarith
  have hfp : bpMap (weightedMatrix bipartiteV (bipartiteAlpha 1)) (2 * Real.log 2) (fun _ => 1 / 2) =
      fun _ => (1 / 2 : ℝ) := by
    ext i
    have hexp : Real.exp (-(2 * Real.log 2) * (1 - 1 / 2 : ℝ)) = 1 / 2 := by
      have harg : -(2 * Real.log 2) * (1 - 1 / 2 : ℝ) = Real.log (1 / 2) := by
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring
      rw [harg, Real.exp_log (by norm_num)]
    fin_cases i
    · simp only [bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, zero_add]
      exact hexp
    · simp only [bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, add_zero]
      exact hexp
  have htgel1 : tGel 1 < 2 * Real.log 2 := by
    unfold tGel; norm_num; exact ht1_gt1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hLE_eq : Real.log 2 = y1 1 (2 * Real.log 2) ∧ Real.log 2 = y2 1 (2 * Real.log 2) := by
    have huniq := (bipartite_LE_unique zero_lt_one htgel1).2.2 (Real.log 2) (Real.log 2)
      hlog2_pos (by linarith) hlog2_pos (by linarith)
    refine huniq ?_ ?_
    · have hexp : Real.exp (-(2 * Real.log 2)) = Real.exp (-Real.log 2) * (1 / 2) := by
        have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        have h2 : -(2 * Real.log 2) = (-Real.log 2) + (-Real.log 2) := by ring
        rw [h2, Real.exp_add, h1]
      rw [hexp]; ring
    · have hexp : Real.exp (-1 * (2 * Real.log 2)) = Real.exp (-Real.log 2) * (1 / 2) := by
        have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        have h2 : -1 * (2 * Real.log 2) = (-Real.log 2) + (-Real.log 2) := by ring
        rw [h2, Real.exp_add, h1]
      rw [hexp]; ring
  have hT1 := theorem1_irreducible bipartiteV (bipartiteAlpha 1) (s₁ := fun _ => 1 / 2)
    bipartiteV_irreducible
    (fun i => by fin_cases i <;> simp [bipartiteAlpha])
    (by linarith : 0 < 2 * Real.log 2) ht1_lt2 (fun _ => by norm_num) (fun _ => by norm_num) hfp
  have hsum_val : ∑ i : Fin 2, bipartiteAlpha 1 i * (1 / 2 : ℝ) = 1 := by
    simp [Fin.sum_univ_two, bipartiteAlpha]; norm_num
  refine ⟨bipartiteV_irreducible, ht1_gt1, ht1_lt2, hfp, hLE_eq.1.symm, hLE_eq.2.symm,
    hT1.1, ?_, hT1.2.2.2⟩
  exact (hT1.2.2.1 (by norm_num)).trans_eq hsum_val

/-! ## 2. Concrete Instantiations Across All Three Regimes of Theorem 2 -/

/-- **Benchmark 1 (`γ = 1`, Symmetric Regime I)**: `T_gel(1) = 1`, both `y₁` and `y₂` are
strictly decreasing on `(1, ∞)`, and both right derivatives at gelation equal `-1`. -/
theorem sanity_gamma_eq_one :
    tGel 1 = 1 ∧
    StrictAntiOn (fun t => y1 1 t) (Ioi 1) ∧
    StrictAntiOn (fun t => y2 1 t) (Ioi 1) ∧
    Tendsto (fun t => y1Deriv 1 t) (𝓝[>] 1) (𝓝 (-1)) ∧
    Tendsto (fun t => y2Deriv 1 t) (𝓝[>] 1) (𝓝 (-1)) := by
  have ht1 : tGel 1 = 1 := by unfold tGel; norm_num
  have hγ_le : (1 : ℝ) ≤ gammaCrit := by linarith [gammaCrit_bounds.1]
  have hlim := tendsto_y1Deriv_y2Deriv_tGel (le_refl (1 : ℝ))
  rw [ht1] at hlim
  have hval1 : (1 : ℝ) * (Real.sqrt 1 - 3) / (Real.sqrt 1 + 1) = -1 := by norm_num
  have hval2 : -(3 * Real.sqrt 1 - 1) / (Real.sqrt 1 + 1) = -1 := by norm_num
  rw [hval1] at hlim
  rw [hval2] at hlim
  refine ⟨ht1, ?_, ?_, hlim.1, hlim.2⟩
  · simpa [ht1] using theorem2_regime1 le_rfl hγ_le
  · simpa [ht1] using y2_strictAntiOn le_rfl

/-- **Benchmark 2 (`γ = 32/5`, Double-Root Boundary Strictly Inside Regime I)**:
`P_{32/5}(t) = -(1/25)(8t - 5)^2(16t - 1)` vanishes at `t = 5/8`, yet `32/5 < γ_c` so
`y₁'(t) < 0` strictly everywhere on `(t_gel(32/5), ∞)` and `y₁` is strictly decreasing. -/
theorem sanity_gamma_eq_32_div_5 :
    (32 / 5 : ℝ) < gammaCrit ∧
    (∀ t : ℝ, PFun (32 / 5) t = -(1 / 25) * (8 * t - 5) ^ 2 * (16 * t - 1)) ∧
    PFun (32 / 5) (5 / 8) = 0 ∧
    (∀ t, tGel (32 / 5) < t → y1Deriv (32 / 5) t < 0) ∧
    StrictAntiOn (fun t => y1 (32 / 5) t) (Ioi (tGel (32 / 5))) := by
  have hlt : (32 / 5 : ℝ) < gammaCrit := gammaCrit_bounds.1
  have hR1 := theorem2_regime1_strict_lt (by norm_num : (1 : ℝ) ≤ 32 / 5) hlt
  refine ⟨hlt, fun t => by unfold PFun; ring, by unfold PFun; norm_num, hR1.1, hR1.2⟩

/-- **Benchmark 3 (`γ = 15/2`, AKOS Fig. 1 Benchmark `α = (15, 2)` — Strictly Inside Regime II)**:
`γ_c < 75/11 < 15/2 < 9`, so `y₁` is strictly decreasing–increasing–decreasing with two critical
points `tGel (15/2) < tMin < tMax < 1`, hence NOT antitone on `(tGel (15/2), ∞)`, while `y₂`
remains strictly decreasing on `(tGel (15/2), ∞)`. -/
theorem sanity_gamma_eq_15_div_2_AKOS_Fig1 :
    gammaCrit < 15 / 2 ∧ (15 / 2 : ℝ) < 9 ∧
    StrictAntiOn (fun t => y2 (15 / 2) t) (Ioi (tGel (15 / 2))) ∧
    (∃ tMin tMax : ℝ,
      tGel (15 / 2) < tMin ∧ tMin < tMax ∧ tMax < 1 ∧
      StrictAntiOn (fun t => y1 (15 / 2) t) (Ioc (tGel (15 / 2)) tMin) ∧
      StrictMonoOn (fun t => y1 (15 / 2) t) (Icc tMin tMax) ∧
      StrictAntiOn (fun t => y1 (15 / 2) t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 (15 / 2) t) (Ioi (tGel (15 / 2)))) := by
  have hgt : gammaCrit < 15 / 2 := lt_trans gammaCrit_bounds.2.1 (by norm_num)
  have hlt : (15 / 2 : ℝ) < 9 := by norm_num
  rcases theorem2_regime2 hgt hlt with
    ⟨tMin, tMax, h1, h2, h3, _, _, _, _, _, hp1, hp2, hp3, hnot⟩
  exact ⟨hgt, hlt, y2_strictAntiOn (by norm_num), ⟨tMin, tMax, h1, h2, h3, hp1, hp2, hp3, hnot⟩⟩

/-- **Benchmark 4 (`γ = 9`, Regime II/III Boundary)**: `T_gel(9) = 1/3`, `P_9(1/3) = 0`,
exact right derivatives at gelation are `y₁'(1/3⁺) = 0` and `y₂'(1/3⁺) = -2`, and `y₁` is
strictly increasing–decreasing with a unique global maximum `tMax ∈ (1/3, 1)`. -/
theorem sanity_gamma_eq_9 :
    tGel 9 = 1 / 3 ∧
    PFun 9 (1 / 3) = 0 ∧
    Tendsto (fun t => y1Deriv 9 t) (𝓝[>] (1 / 3)) (𝓝 0) ∧
    Tendsto (fun t => y2Deriv 9 t) (𝓝[>] (1 / 3)) (𝓝 (-2)) ∧
    (∃ tMax : ℝ, (1 / 3 : ℝ) < tMax ∧ tMax < 1 ∧
      StrictMonoOn (fun t => y1 9 t) (Ioc (1 / 3) tMax) ∧
      StrictAntiOn (fun t => y1 9 t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 9 t) (Ioi (1 / 3))) := by
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht9 : tGel 9 = 1 / 3 := by unfold tGel; rw [hsq9]
  have hlim := tendsto_y1Deriv_y2Deriv_tGel (by norm_num : (1 : ℝ) ≤ 9)
  rw [ht9, hsq9] at hlim
  norm_num at hlim
  rcases theorem2_regime3 (le_refl (9 : ℝ)) with ⟨tMax, h1, h2, _, _, _, hp1, hp2, hnot⟩
  rw [ht9] at h1 hp1 hnot
  exact ⟨ht9, by unfold PFun; norm_num, hlim.1, hlim.2, ⟨tMax, h1, h2, hp1, hp2, hnot⟩⟩

/-- **Benchmark 5 (`γ = 10`, Strict Regime III Interior)**: Strictly positive initial slope
`y₁'(1/√10⁺) > 0`, and `y₁` is strictly increasing–decreasing with unique maximum `tMax ∈ (1/√10, 1)`. -/
theorem sanity_gamma_eq_10 :
    0 < 10 * (Real.sqrt 10 - 3) / (Real.sqrt 10 + 1) ∧
    Tendsto (fun t => y1Deriv 10 t) (𝓝[>] (tGel 10))
      (𝓝 (10 * (Real.sqrt 10 - 3) / (Real.sqrt 10 + 1))) ∧
    (∃ tMax : ℝ, tGel 10 < tMax ∧ tMax < 1 ∧
      StrictMonoOn (fun t => y1 10 t) (Ioc (tGel 10) tMax) ∧
      StrictAntiOn (fun t => y1 10 t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 10 t) (Ioi (tGel 10))) := by
  have hsq_gt3 : (3 : ℝ) < Real.sqrt 10 := by
    have : Real.sqrt (3 ^ 2) < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hpos : 0 < 10 * (Real.sqrt 10 - 3) / (Real.sqrt 10 + 1) := by
    have h1 : 0 < Real.sqrt 10 - 3 := by linarith
    have h2 : 0 < Real.sqrt 10 + 1 := by linarith
    positivity
  have hlim := (tendsto_y1Deriv_y2Deriv_tGel (by norm_num : (1 : ℝ) ≤ 10)).1
  rcases theorem2_regime3 (by norm_num : (9 : ℝ) ≤ 10) with
    ⟨tMax, h1, h2, _, _, _, hp1, hp2, hnot⟩
  exact ⟨hpos, hlim, ⟨tMax, h1, h2, hp1, hp2, hnot⟩⟩

/-! ## 3. Anti-Tautology Checks (Hypothesis Necessity & Non-Degeneracy) -/

/-- **Anti-Tautology 1 (Necessity of `HasPosRow` in Theorem 1)**: For the `1 × 1` zero matrix,
`IsNonnegMatrix 0` holds, yet `minimalFixedPoint 0 t 0 = 1` for all `t ≥ 0` — NOT strictly
decreasing and NOT converging to `0`. -/
theorem anti_tautology_zero_matrix :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsNonnegMatrix M ∧
    ¬ HasPosRow M ∧
    (∀ t : ℝ, 0 ≤ t → minimalFixedPoint M t 0 = 1) ∧
    ¬ (minimalFixedPoint M 2 0 < minimalFixedPoint M 1 0) := by
  dsimp only
  have hnn : IsNonnegMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ _ => le_rfl
  have hnorow : ¬ HasPosRow (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro h; rcases h 0 with ⟨j, hj⟩; simp at hj
  have hval : ∀ t : ℝ, 0 ≤ t → minimalFixedPoint (0 : Matrix (Fin 1) (Fin 1) ℝ) t 0 = 1 := by
    intro t ht
    have hfp := (minimalFixedPoint_spec hnn ht).2.1
    have h0 := congrFun hfp 0
    simp [bpMap] at h0
    exact h0.symm
  refine ⟨hnn, hnorow, hval, ?_⟩
  rw [hval 2 (by norm_num), hval 1 (by norm_num)]
  norm_num

/-- **Anti-Tautology 2 (Necessity of `γ ≤ gammaCrit` in Regime I)**: It is FALSE that `y₁` is
antitone on `(tGel γ, ∞)` for every `γ ≥ 1` (refuted by `γ = 15/2`). -/
theorem anti_tautology_regime1_threshold_needed :
    ¬ (∀ γ : ℝ, 1 ≤ γ → AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) := by
  intro hall
  rcases sanity_gamma_eq_15_div_2_AKOS_Fig1.2.2.2 with ⟨_, _, _, _, _, _, _, _, hnot⟩
  exact hnot (hall (15 / 2) (by norm_num))

/-- **Anti-Tautology 3 (Necessity of `t > tGel γ` for strict convexity sign `g'(t) > 0`)**:
At `t = tGel 4 = 1/2`, `gDerivY 4 (1/2) (1/2) = 0`; below gelation at `t = 1/4`, `gDerivY 4 (1/4) (1/4) = -3/4 < 0`. -/
theorem anti_tautology_subcritical_gDerivY :
    gDerivY 4 (1 / 2) (1 / 2) = 0 ∧ gDerivY 4 (1 / 4) (1 / 4) < 0 := by
  rw [gDerivY_self, gDerivY_self]
  norm_num

/-- **Anti-Tautology 4 (Non-degeneracy of `HParam`, `uCrit`, `gammaCrit`)**:
`HParam` changes sign strictly between `u = 4` and `u = 5`, and `uCrit`, `gammaCrit` are strictly
interior to `(4, 5)` and `(32/5, 75/11)`. -/
theorem anti_tautology_HParam_sign_change :
    HParam 3 = 0 ∧ HParam 4 < 0 ∧ 0 < HParam 5 ∧
    HParam uCrit = 0 ∧ uCrit ≠ 4 ∧ uCrit ≠ 5 ∧
    gammaCrit ≠ 32 / 5 ∧ gammaCrit ≠ 75 / 11 := by
  have hu := uCrit_spec
  have hγ := gammaCrit_bounds
  exact ⟨HParam_three, HParam_four_neg, HParam_five_pos, hu.2.2.1,
    ne_of_gt hu.1, ne_of_lt hu.2.1, ne_of_gt hγ.1, ne_of_lt hγ.2.1⟩

end LambertEulerSanity
