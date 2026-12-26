module

public import CoalescentLambert.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open Real Filter Set LambertEuler
open scoped Topology BigOperators

namespace LambertEulerProof

section GeneralMonotonicity

/-- Every row of `M` contains at least one strictly positive entry. -/
def HasPosRow {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ i : Fin k, ∃ j : Fin k, 0 < M i j

/-- A nonnegative irreducible nonzero matrix `V` scaled on the right by strictly positive `α`
yields a nonnegative matrix `M = V * diag(α)` whose every row has a strictly positive entry. -/
theorem irreducible_nonzero_weighted_properties {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : IsIrreducibleNonzero V) (hα : ∀ i, 0 < α i) :
    IsNonnegMatrix (weightedMatrix V α) ∧ HasPosRow (weightedMatrix V α) := by
  rcases hV with ⟨hnn, ⟨a, b, hab⟩, hconn⟩
  refine ⟨fun i j => mul_nonneg (hnn i j) (hα j).le, fun i => ?_⟩
  cases Relation.ReflTransGen.cases_head (hconn i a) with
  | inl hia =>
      subst hia
      exact ⟨b, mul_pos hab (hα b)⟩
  | inr hstep =>
      rcases hstep with ⟨c, hic, _⟩
      exact ⟨c, mul_pos hic (hα c)⟩

lemma bpMap_mono {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) {x y : Fin k → ℝ} (hxy : ∀ j, x j ≤ y j) :
    ∀ i, bpMap M t x i ≤ bpMap M t y i := by
  intro i
  unfold bpMap
  apply Real.exp_le_exp.mpr
  have hsum : ∑ j : Fin k, M i j * (1 - y j) ≤ ∑ j : Fin k, M i j * (1 - x j) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (by linarith [hxy j]) (hM i j)
  nlinarith

lemma bpMap_pos {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    0 < bpMap M t x i :=
  Real.exp_pos _

lemma bpMap_le_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) {x : Fin k → ℝ} (hx : ∀ j, x j ≤ 1) (i : Fin k) :
    bpMap M t x i ≤ 1 := by
  unfold bpMap
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ j : Fin k, M i j * (1 - x j) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hM i j) (by linarith [hx j])
  nlinarith

lemma picardIter_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    ∀ n i, 0 ≤ picardIter M t n i
  | 0, _ => le_rfl
  | n + 1, i => (bpMap_pos M t (picardIter M t n) i).le

lemma picardIter_le_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) :
    ∀ n i, picardIter M t n i ≤ 1
  | 0, _ => zero_le_one
  | n + 1, i => bpMap_le_one hM ht (picardIter_le_one hM ht n) i

lemma picardIter_mono {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) (i : Fin k) :
    Monotone (fun n => picardIter M t n i) := by
  have hstep : ∀ n j, picardIter M t n j ≤ picardIter M t (n + 1) j := by
    intro n
    induction n with
    | zero =>
        intro j
        exact (bpMap_pos M t _ j).le
    | succ n ih =>
        intro j
        exact bpMap_mono hM ht ih j
  exact monotone_nat_of_le_succ (fun n => hstep n i)

lemma picardIter_le_of_subsol {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) {u : Fin k → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ i, bpMap M t u i ≤ u i) :
    ∀ n i, picardIter M t n i ≤ u i
  | 0, i => hu0 i
  | n + 1, i => le_trans (bpMap_mono hM ht (picardIter_le_of_subsol hM ht hu0 hu n) i) (hu i)

lemma minimalFixedPoint_eq_ciSup {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) (i : Fin k) :
    minimalFixedPoint M t i = ⨆ n : ℕ, picardIter M t n i := by
  have htend : Tendsto (fun n : ℕ => picardIter M t n i) atTop
      (𝓝 (⨆ n : ℕ, picardIter M t n i)) :=
    tendsto_atTop_ciSup (picardIter_mono hM ht i)
      ⟨1, by rintro _ ⟨n, rfl⟩; exact picardIter_le_one hM ht n i⟩
  have heps := Classical.epsilon_spec (p := fun x : ℝ =>
    Tendsto (fun n : ℕ => picardIter M t n i) atTop (𝓝 x)) ⟨_, htend⟩
  exact tendsto_nhds_unique heps htend

lemma tendsto_picardIter {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) :
    Tendsto (picardIter M t) atTop (𝓝 (minimalFixedPoint M t)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [minimalFixedPoint_eq_ciSup hM ht i]
  exact tendsto_atTop_ciSup (picardIter_mono hM ht i)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact picardIter_le_one hM ht n i⟩

lemma continuous_bpMap {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    Continuous (bpMap M t) := by
  refine continuous_pi fun i => ?_
  unfold bpMap
  fun_prop

/-- Existence and minimality of `minimalFixedPoint M t` in `[0, 1]^k`: for every nonnegative `M`
and `t ≥ 0`, the Picard limit from `0` is a fixed point of `bpMap M t` in `(0, 1]^k` and lies
coordinatewise below every supersolution `u ≥ 0` with `bpMap M t u ≤ u` (hence below every fixed
point in `[0, 1]^k`). -/
theorem minimalFixedPoint_spec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : IsNonnegMatrix M) (ht : 0 ≤ t) :
    (∀ i, 0 < minimalFixedPoint M t i ∧ minimalFixedPoint M t i ≤ 1) ∧
    bpMap M t (minimalFixedPoint M t) = minimalFixedPoint M t ∧
    (∀ u : Fin k → ℝ, (∀ i, 0 ≤ u i) → (∀ i, bpMap M t u i ≤ u i) →
      ∀ i, minimalFixedPoint M t i ≤ u i) := by
  have htend := tendsto_picardIter hM ht
  have hbdd : ∀ i, BddAbove (range fun n => picardIter M t n i) := fun i =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact picardIter_le_one hM ht n i⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [minimalFixedPoint_eq_ciSup hM ht i]
    refine ⟨lt_of_lt_of_le (bpMap_pos M t (picardIter M t 0) i)
      (le_ciSup (hbdd i) 1), ?_⟩
    exact ciSup_le fun n => picardIter_le_one hM ht n i
  · have h1 : Tendsto (fun n => bpMap M t (picardIter M t n)) atTop
        (𝓝 (bpMap M t (minimalFixedPoint M t))) :=
      (continuous_bpMap M t).continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun n => picardIter M t (n + 1)) atTop
        (𝓝 (minimalFixedPoint M t)) :=
      htend.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  · intro u hu0 hu i
    rw [minimalFixedPoint_eq_ciSup hM ht i]
    exact ciSup_le fun n => picardIter_le_of_subsol hM ht hu0 hu n i

/-- Strict coordinatewise comparison: if `s₁ ∈ (0, 1)^k` is a fixed point of `bpMap M t₁` and
`0 < t₁ < t₂`, then `bpMap M t₂ s₁ i < s₁ i` strictly for every coordinate `i`. -/
lemma bpMap_strict_drop {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsNonnegMatrix M) (hrow : HasPosRow M)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) {s₁ : Fin k → ℝ}
    (hs₁_lt : ∀ j, s₁ j < 1) (hs₁_fp : bpMap M t₁ s₁ = s₁) :
    ∀ i, bpMap M t₂ s₁ i < s₁ i := by
  intro i
  conv_rhs => rw [← hs₁_fp]
  unfold bpMap
  apply Real.exp_lt_exp.mpr
  rcases hrow i with ⟨j₀, hj₀⟩
  have hsum_pos : 0 < ∑ j : Fin k, M i j * (1 - s₁ j) := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hM i j) (by linarith [hs₁_lt j])) ?_
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (by linarith [hs₁_lt j₀])⟩
  nlinarith

/-- **Theorem 1 (General Nonnegative Matrix — Coordinatewise Strict Monotonicity, Non-Gel Mass
Monotonicity, and Exponential Decay)**:
For any nonnegative matrix `M` with every row having a positive entry, any `0 < t₁ < t₂`, and
any fixed point `s₁ ∈ (0, 1)^k` of `bpMap M t₁`:
1. The minimal fixed point `s₂ = minimalFixedPoint M t₂` satisfies `s₂ i ≤ bpMap M t₂ s₁ i < s₁ i`
   strictly for every `i : Fin k` (and the same holds for any least fixed point in `[0, 1]^k`).
2. For any strictly positive mass weights `α : Fin k → ℝ` (with `k > 0`), both every component
   non-gel mass `α i * s₂ i < α i * s₁ i` and the total non-gel mass
   `∑ i, α i * s₂ i < ∑ i, α i * s₁ i` decrease strictly.
3. For every `t ≥ t₁`, `minimalFixedPoint M t i ≤ exp(-t * ∑ j, M i j * (1 - s₁ j))`, and hence
   `minimalFixedPoint M t i → 0` as `t → ∞`. -/
theorem theorem1_general_monotonicity {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsNonnegMatrix M) (hrow : HasPosRow M)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {s₁ : Fin k → ℝ}
    (hs₁_pos : ∀ j, 0 < s₁ j) (hs₁_lt : ∀ j, s₁ j < 1)
    (hs₁_fp : bpMap M t₁ s₁ = s₁) :
    (∀ t₂, t₁ < t₂ → ∀ i,
      minimalFixedPoint M t₂ i ≤ bpMap M t₂ s₁ i ∧ minimalFixedPoint M t₂ i < s₁ i) ∧
    (∀ (α : Fin k → ℝ), (∀ i, 0 < α i) → ∀ t₂, t₁ < t₂ →
      (∀ i, α i * minimalFixedPoint M t₂ i < α i * s₁ i) ∧
      (0 < k → ∑ i : Fin k, α i * minimalFixedPoint M t₂ i < ∑ i : Fin k, α i * s₁ i)) ∧
    (∀ t, t₁ ≤ t → ∀ i,
      minimalFixedPoint M t i ≤ Real.exp (-t * ∑ j : Fin k, M i j * (1 - s₁ j))) ∧
    (∀ i, Tendsto (fun t => minimalFixedPoint M t i) atTop (𝓝 0)) := by
  have hsub_le : ∀ t, t₁ ≤ t → ∀ i, bpMap M t s₁ i ≤ s₁ i := by
    intro t ht i
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [hs₁_fp]
    · exact (bpMap_strict_drop hM hrow hlt hs₁_lt hs₁_fp i).le
  have hexp_bound : ∀ t, t₁ ≤ t → ∀ i, minimalFixedPoint M t i ≤ bpMap M t s₁ i := by
    intro t ht i
    have ht0 : 0 ≤ t := le_trans ht₁.le ht
    have hle : ∀ j, minimalFixedPoint M t j ≤ s₁ j :=
      (minimalFixedPoint_spec hM ht0).2.2 s₁ (fun j => (hs₁_pos j).le) (hsub_le t ht)
    have hfp := (minimalFixedPoint_spec hM ht0).2.1
    calc minimalFixedPoint M t i
        = bpMap M t (minimalFixedPoint M t) i := by rw [hfp]
      _ ≤ bpMap M t s₁ i := bpMap_mono hM ht0 hle i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₂ ht₁₂ i
    exact ⟨hexp_bound t₂ ht₁₂.le i,
      lt_of_le_of_lt (hexp_bound t₂ ht₁₂.le i) (bpMap_strict_drop hM hrow ht₁₂ hs₁_lt hs₁_fp i)⟩
  · intro α hα t₂ ht₁₂
    have hcoord : ∀ i, α i * minimalFixedPoint M t₂ i < α i * s₁ i := fun i =>
      mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (hexp_bound t₂ ht₁₂.le i) (bpMap_strict_drop hM hrow ht₁₂ hs₁_lt hs₁_fp i))
        (hα i)
    refine ⟨hcoord, fun hk => ?_⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
  · intro t ht i
    exact hexp_bound t ht i
  · intro i
    rcases hrow i with ⟨j₀, hj₀⟩
    set c : ℝ := ∑ j : Fin k, M i j * (1 - s₁ j)
    have hc_pos : 0 < c := by
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hM i j) (by linarith [hs₁_lt j])) ?_
      exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (by linarith [hs₁_lt j₀])⟩
    have hupper : Tendsto (fun t : ℝ => Real.exp (-t * c)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg : Tendsto (fun t : ℝ => (-c) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
      refine hneg.congr fun t => by ring
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact ((minimalFixedPoint_spec hM ht).1 i).1.le
    · filter_upwards [eventually_ge_atTop t₁] with t ht
      exact hexp_bound t ht i

/-- Corollary directly for nonnegative irreducible nonzero `V` and positive `α`:
combines `irreducible_nonzero_weighted_properties` and `theorem1_general_monotonicity`. -/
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
    (∀ i, Tendsto (fun t => minimalFixedPoint (weightedMatrix V α) t i) atTop (𝓝 0)) := by
  have ⟨hM, hrow⟩ := irreducible_nonzero_weighted_properties V α hV hα
  have hT1 := theorem1_general_monotonicity hM hrow ht₁ hs₁_pos hs₁_lt hs₁_fp
  exact ⟨fun i => (hT1.1 t₂ ht₁₂ i).2, (hT1.2.1 α hα t₂ ht₁₂).1, (hT1.2.1 α hα t₂ ht₁₂).2,
    hT1.2.2.2⟩

end GeneralMonotonicity

/-! ## Part 2: Theorem 2 — Bipartite Post-Gelation Solution, Derivatives, and Phase Diagram -/

section BipartiteStep1

/-- Explicit first `y`-derivative `g_t'(y) = γ * t * exp(y - t) * ψ_t(y) - 1`. -/
noncomputable def gDerivY (γ t y : ℝ) : ℝ :=
  γ * t * Real.exp (y - t) * psi γ t y - 1

/-- Explicit second `y`-derivative `g_t''(y) = γ * t * exp(y - t) * (1 + γ * t * exp(y - t)) * ψ_t(y)`. -/
noncomputable def gDeriv2Y (γ t y : ℝ) : ℝ :=
  γ * t * Real.exp (y - t) * (1 + γ * t * Real.exp (y - t)) * psi γ t y

lemma tGel_pos {γ : ℝ} (hγ : 0 < γ) : 0 < tGel γ := by
  unfold tGel
  positivity

lemma gt_tGel_iff {γ t : ℝ} (hγ : 0 < γ) :
    tGel γ < t ↔ 0 < t ∧ 1 < γ * t ^ 2 := by
  unfold tGel
  have hsq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  constructor
  · intro ht
    have ht_pos : 0 < t := lt_trans (div_pos one_pos hsq_pos) ht
    refine ⟨ht_pos, ?_⟩
    have h1 : 1 < t * Real.sqrt γ := by
      have := (div_lt_iff₀ hsq_pos).mp ht
      linarith
    have h2 : (1 : ℝ) ^ 2 < (t * Real.sqrt γ) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hγ.le] at h2
    nlinarith
  · rintro ⟨ht_pos, hgt⟩
    rw [div_lt_iff₀ hsq_pos]
    have hsq : (1 : ℝ) ^ 2 < (t * Real.sqrt γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ.le]
      nlinarith
    nlinarith [mul_pos ht_pos hsq_pos]

lemma psi_pos {γ t y : ℝ} (ht : 0 < t) : 0 < psi γ t y :=
  mul_pos ht (Real.exp_pos _)

lemma hasDerivAt_psi_y (γ t y : ℝ) :
    HasDerivAt (fun z => psi γ t z) (γ * t * Real.exp (y - t) * psi γ t y) y := by
  unfold psi
  have h1 : HasDerivAt (fun z => z - t) 1 y := (hasDerivAt_id y).sub_const t
  have h2 : HasDerivAt (fun z => Real.exp (z - t) - 1) (Real.exp (y - t)) y := by
    simpa using (h1.exp).sub_const 1
  have h3 : HasDerivAt (fun z => γ * t * (Real.exp (z - t) - 1)) (γ * t * Real.exp (y - t)) y :=
    h2.const_mul (γ * t)
  have h4 := (h3.exp).const_mul t
  convert h4 using 1
  ring

lemma hasDerivAt_gFun_y (γ t y : ℝ) :
    HasDerivAt (fun z => gFun γ t z) (gDerivY γ t y) y := by
  unfold gFun gDerivY
  exact (hasDerivAt_psi_y γ t y).sub (hasDerivAt_id y)

lemma hasDerivAt_gDerivY_y (γ t y : ℝ) :
    HasDerivAt (fun z => gDerivY γ t z) (gDeriv2Y γ t y) y := by
  unfold gDerivY gDeriv2Y
  have h1 : HasDerivAt (fun z => z - t) 1 y := (hasDerivAt_id y).sub_const t
  have h2 : HasDerivAt (fun z => γ * t * Real.exp (z - t)) (γ * t * Real.exp (y - t)) y := by
    simpa using (h1.exp).const_mul (γ * t)
  have h3 := (h2.mul (hasDerivAt_psi_y γ t y)).sub_const 1
  convert h3 using 1
  ring

lemma gDerivY_strictMono {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    StrictMono (fun y => gDerivY γ t y) := by
  refine strictMono_of_deriv_pos fun y => ?_
  rw [(hasDerivAt_gDerivY_y γ t y).deriv]
  unfold gDeriv2Y
  have h1 : 0 < γ * t * Real.exp (y - t) := by positivity
  have h2 : 0 < psi γ t y := psi_pos ht
  positivity

lemma gFun_zero_pos {γ t : ℝ} (ht : 0 < t) : 0 < gFun γ t 0 := by
  unfold gFun
  simpa using psi_pos (γ := γ) (y := 0) ht

lemma gFun_self (γ t : ℝ) : gFun γ t t = 0 := by
  unfold gFun psi
  simp

lemma gDerivY_self (γ t : ℝ) : gDerivY γ t t = γ * t ^ 2 - 1 := by
  unfold gDerivY psi
  simp
  ring

/-- Existence, uniqueness, and exact sign pattern of the post-gelation root `y₂ ∈ (0, t)` of
`gFun γ t y = 0` for `γ > 0` and `t > 1/√γ`. -/
theorem exists_unique_gFun_root {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ < t ∧ gFun γ t y₀ = 0 ∧ gDerivY γ t y₀ < 0 ∧
      (∀ y, 0 ≤ y → y < y₀ → 0 < gFun γ t y) ∧
      (∀ y, y₀ < y → y < t → gFun γ t y < 0) ∧
      (∀ y, 0 < y → y < t → gFun γ t y = 0 → y = y₀) := by
  have ⟨ht_pos, hγt2⟩ := (gt_tGel_iff hγ).mp ht
  -- Step A: Find y_neg ∈ (0, t) with gFun γ t y_neg < 0 using g'(t) = γ t^2 - 1 > 0.
  have hdt : 0 < gDerivY γ t t := by rw [gDerivY_self]; linarith
  have hslope : Tendsto (slope (gFun γ t) t) (𝓝[≠] t) (𝓝 (gDerivY γ t t)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gFun_y γ t t)
  have hev_pos : ∀ᶠ y in 𝓝[≠] t, 0 < slope (gFun γ t) t y :=
    hslope.eventually (Ioi_mem_nhds hdt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rcases hev_pos with ⟨δ, hδ_pos, hδ⟩
  set ε : ℝ := min (t / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_t : ε < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set y_neg : ℝ := t - ε
  have hy_neg_pos : 0 < y_neg := by linarith
  have hy_neg_lt_t : y_neg < t := by linarith
  have hslope_neg : 0 < slope (gFun γ t) t y_neg := by
    apply hδ
    · rw [Real.dist_eq]
      have : y_neg - t = -ε := by ring
      rw [this, abs_neg, abs_of_pos hε_pos]
      exact hε_lt_δ
    · exact ne_of_lt hy_neg_lt_t
  have hg_neg : gFun γ t y_neg < 0 := by
    rw [slope_def_field, gFun_self, sub_zero] at hslope_neg
    have hdenom : y_neg - t < 0 := by linarith
    have := mul_neg_of_pos_of_neg hslope_neg hdenom
    have hcancel : gFun γ t y_neg / (y_neg - t) * (y_neg - t) = gFun γ t y_neg :=
      div_mul_cancel₀ _ (ne_of_lt hdenom)
    linarith
  -- Step B: By IVT on [0, y_neg], there exists y₀ ∈ [0, y_neg] with gFun γ t y₀ = 0.
  have hcont : Continuous (gFun γ t) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_gFun_y γ t y).continuousAt
  have hmem : (0 : ℝ) ∈ Icc (gFun γ t y_neg) (gFun γ t 0) := ⟨hg_neg.le, (gFun_zero_pos ht_pos).le⟩
  rcases intermediate_value_Icc' hy_neg_pos.le hcont.continuousOn hmem with ⟨y₀, ⟨hy₀_ge, hy₀_le⟩, hy₀_zero⟩
  have hy₀_pos : 0 < y₀ := lt_of_le_of_ne hy₀_ge (by
    rintro rfl; linarith [gFun_zero_pos (γ := γ) ht_pos])
  have hy₀_lt_t : y₀ < t := lt_of_le_of_lt hy₀_le hy_neg_lt_t
  -- Step C: By Rolle's theorem on [y₀, t], there is c ∈ (y₀, t) with g'(c) = 0.
  rcases exists_hasDerivAt_eq_zero hy₀_lt_t hcont.continuousOn
      (by rw [hy₀_zero, gFun_self]) (fun z _ => hasDerivAt_gFun_y γ t z) with ⟨c, ⟨hc_gt, hc_lt⟩, hc_zero⟩
  have hg'_mono := gDerivY_strictMono hγ ht_pos
  have hanti : StrictAntiOn (gFun γ t) (Iic c) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic c) hcont.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_gFun_y γ t x).deriv]
    exact lt_of_lt_of_eq (hg'_mono hx) hc_zero
  have hmono : StrictMonoOn (gFun γ t) (Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c) hcont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_gFun_y γ t x).deriv]
    exact lt_of_eq_of_lt hc_zero.symm (hg'_mono hx)
  have hpos_left : ∀ y, 0 ≤ y → y < y₀ → 0 < gFun γ t y := by
    intro y _ hy
    rw [← hy₀_zero]
    exact hanti (le_trans hy.le hc_gt.le) hc_gt.le hy
  have hneg_right : ∀ y, y₀ < y → y < t → gFun γ t y < 0 := by
    intro y hy1 hy2
    rcases le_or_gt y c with hyc | hcy
    · rw [← hy₀_zero]
      exact hanti hc_gt.le hyc hy1
    · rw [← gFun_self γ t]
      exact hmono hcy.le hc_lt.le hy2
  refine ⟨y₀, hy₀_pos, hy₀_lt_t, hy₀_zero, lt_of_lt_of_eq (hg'_mono hc_gt) hc_zero,
    hpos_left, hneg_right, ?_⟩
  intro y hy1 hy2 hyz
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · linarith [hpos_left y hy1.le hlt]
  · rfl
  · linarith [hneg_right y hgt hy2]

lemma y2_spec {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    0 < y2 γ t ∧ y2 γ t < t ∧ gFun γ t (y2 γ t) = 0 ∧ gDerivY γ t (y2 γ t) < 0 ∧
      (∀ y, 0 ≤ y → y < y2 γ t → 0 < gFun γ t y) ∧
      (∀ y, y2 γ t < y → y < t → gFun γ t y < 0) ∧
      (∀ y, 0 < y → y < t → gFun γ t y = 0 → y = y2 γ t) := by
  rcases exists_unique_gFun_root hγ ht with ⟨y₀, hy₀⟩
  have h : 0 < γ ∧ tGel γ < t := ⟨hγ, ht⟩
  have heps := Classical.epsilon_spec
    (p := fun y : ℝ => 0 < y ∧ y < t ∧ gFun γ t y = 0) ⟨y₀, hy₀.1, hy₀.2.1, hy₀.2.2.1⟩
  have heq : y2 γ t = y₀ := by
    simp only [y2, h, and_self, ↓reduceIte]
    exact hy₀.2.2.2.2.2.2 _ heps.1 heps.2.1 heps.2.2
  rw [heq]
  exact hy₀

lemma y2_pos {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) : 0 < y2 γ t :=
  (y2_spec hγ ht).1

lemma y2_lt_t {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) : y2 γ t < t :=
  (y2_spec hγ ht).2.1

lemma psi_y2 {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) : psi γ t (y2 γ t) = y2 γ t := by
  have := (y2_spec hγ ht).2.2.1
  unfold gFun at this
  linarith

lemma y1_pos {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) : 0 < y1 γ t := by
  have ht_pos := ((gt_tGel_iff hγ).mp ht).1
  unfold y1
  positivity

lemma y1_lt_gamma_t {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) : y1 γ t < γ * t := by
  have ht_pos := ((gt_tGel_iff hγ).mp ht).1
  have hy2 := y2_lt_t hγ ht
  unfold y1
  have hexp : Real.exp (y2 γ t - t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith [mul_pos hγ ht_pos]

/-- Strict spectral radius bound `y₁(t) * y₂(t) < 1` throughout `(1/√γ, ∞)`. -/
theorem y1_mul_y2_lt_one {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    y1 γ t * y2 γ t < 1 := by
  have hdg := (y2_spec hγ ht).2.2.2.1
  unfold gDerivY at hdg
  rw [psi_y2 hγ ht] at hdg
  unfold y1
  linarith

/-- Exact equivalence between `(y1 γ t, y2 γ t)` and the bipartite Lambert–Euler system (2)
in `(0, γt) × (0, t)`, including uniqueness. -/
theorem bipartite_LE_unique {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    (0 < y1 γ t ∧ y1 γ t < γ * t ∧ 0 < y2 γ t ∧ y2 γ t < t) ∧
    (y1 γ t * Real.exp (-y2 γ t) = γ * t * Real.exp (-t) ∧
     y2 γ t * Real.exp (-y1 γ t) = t * Real.exp (-γ * t)) ∧
    (∀ a b : ℝ, 0 < a → a < γ * t → 0 < b → b < t →
      a * Real.exp (-b) = γ * t * Real.exp (-t) →
      b * Real.exp (-a) = t * Real.exp (-γ * t) →
      a = y1 γ t ∧ b = y2 γ t) := by
  refine ⟨⟨y1_pos hγ ht, y1_lt_gamma_t hγ ht, y2_pos hγ ht, y2_lt_t hγ ht⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold y1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have hpsi := psi_y2 hγ ht
    unfold psi at hpsi
    have heq : γ * t * (Real.exp (y2 γ t - t) - 1) = y1 γ t - γ * t := by
      unfold y1; ring
    rw [heq] at hpsi
    calc y2 γ t * Real.exp (-y1 γ t)
        = (t * Real.exp (y1 γ t - γ * t)) * Real.exp (-y1 γ t) := by rw [← hpsi]
      _ = t * (Real.exp (y1 γ t - γ * t) * Real.exp (-y1 γ t)) := by ring
      _ = t * Real.exp (-γ * t) := by rw [← Real.exp_add]; congr 2; ring
  · intro a b _ _ hb0 hbt heq1 heq2
    have ha : a = γ * t * Real.exp (b - t) := by
      have h := congrArg (fun z => z * Real.exp b) heq1
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          mul_assoc, ← Real.exp_add] at h
      convert h using 3
      ring
    have hgb : gFun γ t b = 0 := by
      unfold gFun psi
      have h := congrArg (fun z => z * Real.exp a) heq2
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          mul_assoc, ← Real.exp_add] at h
      have hexp : -γ * t + a = γ * t * (Real.exp (b - t) - 1) := by rw [ha]; ring
      rw [hexp] at h
      linarith
    have hb_eq : b = y2 γ t := (y2_spec hγ ht).2.2.2.2.2.2 b hb0 hbt hgb
    exact ⟨by rw [ha, hb_eq]; rfl, hb_eq⟩

/-- Link to Theorem 1: for the `2 × 2` bipartite matrix `V = [[0,1],[1,0]]` and `α = (γ, 1)`,
the normalized vector `s(t) = (y₁(t)/(γt), y₂(t)/t)` is a fixed point of `bpMap (weightedMatrix V α) t`
in `(0, 1)^2` and in fact coincides with `minimalFixedPoint`. -/
lemma bipartiteV_irreducible : IsIrreducibleNonzero bipartiteV := by
  refine ⟨?_, ⟨0, 1, by simp [bipartiteV]⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [bipartiteV]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [bipartiteV])
    · exact Relation.ReflTransGen.single (by simp [bipartiteV])
    · exact Relation.ReflTransGen.refl

theorem bipartite_y_is_minimalFixedPoint {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    let M := weightedMatrix bipartiteV (bipartiteAlpha γ)
    let s : Fin 2 → ℝ := ![y1 γ t / (γ * t), y2 γ t / t]
    bpMap M t s = s ∧ s = minimalFixedPoint M t := by
  have ht_pos := ((gt_tGel_iff hγ).mp ht).1
  have hγt_pos : 0 < γ * t := mul_pos hγ ht_pos
  have hLE := bipartite_LE_unique hγ ht
  have hfp : bpMap (weightedMatrix bipartiteV (bipartiteAlpha γ)) t
      ![y1 γ t / (γ * t), y2 γ t / t] = ![y1 γ t / (γ * t), y2 γ t / t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, zero_add]
      have harg : -t * (1 - y2 γ t / t) = y2 γ t - t := by field_simp [ht_pos.ne']; ring
      rw [harg]
      unfold y1
      field_simp [hγt_pos.ne']
    · simp only [Fin.mk_one, bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, add_zero]
      have harg : -t * (γ * (1 - y1 γ t / (γ * t))) = y1 γ t - γ * t := by
        field_simp [hγ.ne', ht_pos.ne']; ring
      rw [harg]
      have hpsi := psi_y2 hγ ht
      unfold psi at hpsi
      have hexp : γ * t * (Real.exp (y2 γ t - t) - 1) = y1 γ t - γ * t := by
        unfold y1; ring
      rw [hexp] at hpsi
      field_simp [ht_pos.ne']
      linarith
  refine ⟨hfp, ?_⟩
  have ⟨hM, _⟩ := irreducible_nonzero_weighted_properties bipartiteV (bipartiteAlpha γ)
    bipartiteV_irreducible (fun i => by fin_cases i <;> simp [bipartiteAlpha, hγ])
  have hmin := minimalFixedPoint_spec hM ht_pos.le
  set smin := minimalFixedPoint (weightedMatrix bipartiteV (bipartiteAlpha γ)) t
  have hs_le : ∀ i, smin i ≤ (![y1 γ t / (γ * t), y2 γ t / t] : Fin 2 → ℝ) i := by
    refine hmin.2.2 _ ?_ (fun i => by rw [hfp])
    intro i; fin_cases i
    · exact (div_pos (y1_pos hγ ht) hγt_pos).le
    · exact (div_pos (y2_pos hγ ht) ht_pos).le
  have ha0 : 0 < γ * t * smin 0 := mul_pos hγt_pos (hmin.1 0).1
  have hb0 : 0 < t * smin 1 := mul_pos ht_pos (hmin.1 1).1
  have ha1 : γ * t * smin 0 < γ * t := by
    have h0 := hs_le 0; simp only [Matrix.cons_val_zero] at h0
    have := (div_lt_one hγt_pos).mpr (y1_lt_gamma_t hγ ht)
    nlinarith
  have hb1 : t * smin 1 < t := by
    have h1 := hs_le 1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have := (div_lt_one ht_pos).mpr (y2_lt_t hγ ht)
    nlinarith
  have hfp0 : smin 0 = Real.exp (t * smin 1 - t) := by
    have := congrFun hmin.2.1 0
    simp only [bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, one_mul, zero_add] at this
    rw [← this]; congr 1; ring
  have hfp1 : smin 1 = Real.exp (γ * t * smin 0 - γ * t) := by
    have := congrFun hmin.2.1 1
    simp only [bpMap, weightedMatrix, bipartiteV, bipartiteAlpha, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, one_mul, add_zero] at this
    rw [← this]; congr 1; ring
  have heq_ab := hLE.2.2 (γ * t * smin 0) (t * smin 1) ha0 ha1 hb0 hb1
    (by rw [hfp0, mul_assoc, ← Real.exp_add]; congr 2; ring)
    (by rw [hfp1, mul_assoc, ← Real.exp_add]; congr 2; ring)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [← heq_ab.1]
    field_simp [hγt_pos.ne']
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← heq_ab.2]
    field_simp [ht_pos.ne']

/-- Continuity of `t ↦ y₂(γ, t)` at every `t₀ > 1/√γ`, proved directly by bracketing with `g_t`. -/
lemma continuousAt_y2 {γ t₀ : ℝ} (hγ : 0 < γ) (ht₀ : tGel γ < t₀) :
    ContinuousAt (fun t => y2 γ t) t₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hy₀_pos := y2_pos hγ ht₀
  have hy₀_lt := y2_lt_t hγ ht₀
  set η₀ : ℝ := min (ε / 2) (min (y2 γ t₀ / 2) ((t₀ - y2 γ t₀) / 2))
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hη₀_lt_ε : η₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη₀_lt_y : η₀ < y2 γ t₀ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hη₀_lt_gap : η₀ < t₀ - y2 γ t₀ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  set a : ℝ := y2 γ t₀ - η₀
  set b : ℝ := y2 γ t₀ + η₀
  have ha_pos : 0 < a := by linarith
  have hb_lt_t₀ : b < t₀ := by linarith
  have hga : 0 < gFun γ t₀ a := (y2_spec hγ ht₀).2.2.2.2.1 a ha_pos.le (by linarith)
  have hgb : gFun γ t₀ b < 0 := (y2_spec hγ ht₀).2.2.2.2.2.1 b (by linarith) hb_lt_t₀
  have hcont_t : ∀ y, Continuous (fun t => gFun γ t y) := by
    intro y
    unfold gFun psi
    fun_prop
  have hev_a : ∀ᶠ t in 𝓝 t₀, 0 < gFun γ t a :=
    (hcont_t a).continuousAt.eventually (Ioi_mem_nhds hga)
  have hev_b : ∀ᶠ t in 𝓝 t₀, gFun γ t b < 0 :=
    (hcont_t b).continuousAt.eventually (Iio_mem_nhds hgb)
  have hev_tgel : ∀ᶠ t in 𝓝 t₀, tGel γ < t := Ioi_mem_nhds ht₀
  have hev_bt : ∀ᶠ t in 𝓝 t₀, b < t := Ioi_mem_nhds hb_lt_t₀
  have hev := (hev_a.and (hev_b.and (hev_tgel.and hev_bt)))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  rcases hδ ht with ⟨hga_t, hgb_t, htgel_t, hbt_t⟩
  have hspec := y2_spec hγ htgel_t
  have hgt_a : a < y2 γ t := by
    by_contra hnot
    have hle : y2 γ t ≤ a := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hspec.2.2.1] at hga_t; linarith
    · linarith [hspec.2.2.2.2.2.1 a hlt (lt_trans (by linarith) hbt_t)]
  have hlt_b : y2 γ t < b := by
    by_contra hnot
    have hge : b ≤ y2 γ t := le_of_not_gt hnot
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hspec.2.2.1] at hgb_t; linarith
    · linarith [hspec.2.2.2.2.1 b (by linarith) hlt]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit partial `t`-derivative of `gFun γ t y` at fixed `y`. -/
lemma hasDerivAt_gFun_t (γ t y : ℝ) :
    HasDerivAt (fun s => gFun γ s y)
      (Real.exp (γ * t * (Real.exp (y - t) - 1)) *
        (1 + t * (γ * (Real.exp (y - t) - 1) - γ * t * Real.exp (y - t)))) t := by
  unfold gFun psi
  have h1 : HasDerivAt (fun s => y - s) (-1) t := (hasDerivAt_id t).const_sub y
  have he : HasDerivAt (fun s => Real.exp (y - s) - 1) (-Real.exp (y - t)) t := by
    simpa using (h1.exp).sub_const 1
  have hγs : HasDerivAt (fun s => γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  have hmul : HasDerivAt (fun s => γ * s * (Real.exp (y - s) - 1))
      (γ * (Real.exp (y - t) - 1) + γ * t * (-Real.exp (y - t))) t :=
    hγs.fun_mul he
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hprod := (hid.fun_mul hmul.exp).sub_const y
  convert hprod using 1
  ring

/-- **Exact `HasDerivAt` formula (5) for `y₂(t)` on `(1/√γ, ∞)`** via 1D Mean Value Theorem. -/
theorem hasDerivAt_y2 {γ t₀ : ℝ} (hγ : 0 < γ) (ht₀ : tGel γ < t₀) :
    HasDerivAt (fun t => y2 γ t) (y2Deriv γ t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht₀_pos := ((gt_tGel_iff hγ).mp ht₀).1
  have hcont_y2 : ContinuousAt (fun t => y2 γ t) t₀ := continuousAt_y2 hγ ht₀
  -- Define the MVT intermediate point ξ(t) between y2 γ t₀ and y2 γ t.
  have hex_xi : ∀ t, ∃ ξ : ℝ,
      |ξ - y2 γ t₀| ≤ |y2 γ t - y2 γ t₀| ∧
      gFun γ t (y2 γ t) - gFun γ t (y2 γ t₀) = gDerivY γ t ξ * (y2 γ t - y2 γ t₀) := by
    intro t
    have hcg : Continuous (fun y => gFun γ t y) :=
      continuous_iff_continuousAt.mpr fun y => (hasDerivAt_gFun_y γ t y).continuousAt
    rcases lt_trichotomy (y2 γ t) (y2 γ t₀) with hlt | heq | hgt
    · rcases exists_hasDerivAt_eq_slope (gFun γ t) (gDerivY γ t) hlt hcg.continuousOn
          (fun z _ => hasDerivAt_gFun_y γ t z) with ⟨ξ, ⟨h1, h2⟩, hslope⟩
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have hne : y2 γ t₀ - y2 γ t ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        linarith
    · refine ⟨y2 γ t₀, by simp, by simp [heq]⟩
    · rcases exists_hasDerivAt_eq_slope (gFun γ t) (gDerivY γ t) hgt hcg.continuousOn
          (fun z _ => hasDerivAt_gFun_y γ t z) with ⟨ξ, ⟨h1, h2⟩, hslope⟩
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · have hne : y2 γ t - y2 γ t₀ ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        linarith
  choose ξ hξ_dist hξ_eq using hex_xi
  -- Show ξ(t) → y2 γ t₀ as t → t₀.
  have hy2_tend : Tendsto (fun t => y2 γ t) (𝓝[≠] t₀) (𝓝 (y2 γ t₀)) :=
    hcont_y2.tendsto.mono_left nhdsWithin_le_nhds
  have hξ_tend : Tendsto ξ (𝓝[≠] t₀) (𝓝 (y2 γ t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := (Metric.tendsto_nhds.mp hy2_tend) ε hε
    filter_upwards [h] with t ht
    rw [Real.dist_eq] at ht ⊢
    exact lt_of_le_of_lt (hξ_dist t) ht
  -- Show gDerivY γ t (ξ t) → gDerivY γ t₀ (y2 γ t₀) < 0.
  have ht_tend : Tendsto (fun t : ℝ => t) (𝓝[≠] t₀) (𝓝 t₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hexp_diff : Tendsto (fun t => Real.exp (ξ t - t)) (𝓝[≠] t₀)
      (𝓝 (Real.exp (y2 γ t₀ - t₀))) :=
    (Real.continuous_exp.tendsto _).comp (hξ_tend.sub ht_tend)
  have hpsi_tend : Tendsto (fun t => psi γ t (ξ t)) (𝓝[≠] t₀) (𝓝 (psi γ t₀ (y2 γ t₀))) := by
    unfold psi
    exact ht_tend.mul ((Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul ht_tend).mul (hexp_diff.sub tendsto_const_nhds)))
  have hg'_tend : Tendsto (fun t => gDerivY γ t (ξ t)) (𝓝[≠] t₀) (𝓝 (gDerivY γ t₀ (y2 γ t₀))) := by
    unfold gDerivY
    exact (((tendsto_const_nhds.mul ht_tend).mul hexp_diff).mul hpsi_tend).sub tendsto_const_nhds
  have hdg_ne : gDerivY γ t₀ (y2 γ t₀) ≠ 0 := ne_of_lt (y2_spec hγ ht₀).2.2.2.1
  -- Partial t-slope of gFun γ · (y2 γ t₀) converges to ∂_t g(t₀, y2 γ t₀).
  set dtg : ℝ := Real.exp (γ * t₀ * (Real.exp (y2 γ t₀ - t₀) - 1)) *
      (1 + t₀ * (γ * (Real.exp (y2 γ t₀ - t₀) - 1) - γ * t₀ * Real.exp (y2 γ t₀ - t₀)))
  have hdt_tend : Tendsto (slope (fun t => gFun γ t (y2 γ t₀)) t₀) (𝓝[≠] t₀) (𝓝 dtg) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gFun_t γ t₀ (y2 γ t₀))
  -- Exact quotient limit.
  have hquot : Tendsto (fun t => -(slope (fun t => gFun γ t (y2 γ t₀)) t₀ t) / gDerivY γ t (ξ t))
      (𝓝[≠] t₀) (𝓝 (-dtg / gDerivY γ t₀ (y2 γ t₀))) :=
    (hdt_tend.neg).div hg'_tend hdg_ne
  -- Simplify the limit value to y2Deriv γ t₀.
  have hlim_eq : -dtg / gDerivY γ t₀ (y2 γ t₀) = y2Deriv γ t₀ := by
    have hpsi := psi_y2 hγ ht₀
    unfold psi at hpsi
    have hexp_eq : Real.exp (γ * t₀ * (Real.exp (y2 γ t₀ - t₀) - 1)) = y2 γ t₀ / t₀ := by
      field_simp [ht₀_pos.ne']; linarith
    have hy1_def : γ * t₀ * Real.exp (y2 γ t₀ - t₀) = y1 γ t₀ := rfl
    have hdg_eq : gDerivY γ t₀ (y2 γ t₀) = -(1 - y1 γ t₀ * y2 γ t₀) := by
      unfold gDerivY
      rw [psi_y2 hγ ht₀, hy1_def]
      ring
    have hdtg_eq : dtg = (y2 γ t₀ / t₀) * ((1 - γ * t₀) + y1 γ t₀ * (1 - t₀)) := by
      dsimp [dtg]
      rw [hexp_eq]
      have hsub : 1 + t₀ * (γ * (Real.exp (y2 γ t₀ - t₀) - 1) - γ * t₀ * Real.exp (y2 γ t₀ - t₀)) =
          (1 - γ * t₀) + y1 γ t₀ * (1 - t₀) := by
        unfold y1; ring
      rw [hsub]
    have h1m : 1 - y1 γ t₀ * y2 γ t₀ ≠ 0 := by linarith [y1_mul_y2_lt_one hγ ht₀]
    rw [hdtg_eq, hdg_eq]
    unfold y2Deriv
    field_simp [ht₀_pos.ne', h1m]
  rw [← hlim_eq]
  refine hquot.congr' ?_
  have hev_tgel : ∀ᶠ t in 𝓝[≠] t₀, tGel γ < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)
  have hev_ne : ∀ᶠ t in 𝓝[≠] t₀, gDerivY γ t (ξ t) ≠ 0 :=
    hg'_tend.eventually (compl_singleton_mem_nhds hdg_ne)
  filter_upwards [hev_tgel, hev_ne, self_mem_nhdsWithin] with t ht_gel hξ_ne hne
  have hgt_zero : gFun γ t (y2 γ t) = 0 := (y2_spec hγ ht_gel).2.2.1
  have hgt0_zero : gFun γ t₀ (y2 γ t₀) = 0 := (y2_spec hγ ht₀).2.2.1
  have hrel := hξ_eq t
  rw [hgt_zero] at hrel
  have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field, slope_def_field, hgt0_zero, sub_zero]
  field_simp [hsub_ne, hξ_ne]
  linarith

/-- **Exact `HasDerivAt` formula (4) for `y₁(t)` on `(1/√γ, ∞)`**. -/
theorem hasDerivAt_y1 {γ t₀ : ℝ} (hγ : 0 < γ) (ht₀ : tGel γ < t₀) :
    HasDerivAt (fun t => y1 γ t) (y1Deriv γ t₀) t₀ := by
  have ht₀_pos := ((gt_tGel_iff hγ).mp ht₀).1
  have h1m : 1 - y1 γ t₀ * y2 γ t₀ ≠ 0 := by linarith [y1_mul_y2_lt_one hγ ht₀]
  have hy2d := hasDerivAt_y2 hγ ht₀
  have hγt : HasDerivAt (fun t => γ * t) γ t₀ := by
    simpa using (hasDerivAt_id t₀).const_mul γ
  have hexp : HasDerivAt (fun t => Real.exp (y2 γ t - t))
      (Real.exp (y2 γ t₀ - t₀) * (y2Deriv γ t₀ - 1)) t₀ := by
    simpa [mul_comm] using (hy2d.fun_sub (hasDerivAt_id t₀)).exp
  have hprod : HasDerivAt (fun t => y1 γ t)
      (γ * Real.exp (y2 γ t₀ - t₀) +
        γ * t₀ * (Real.exp (y2 γ t₀ - t₀) * (y2Deriv γ t₀ - 1))) t₀ :=
    hγt.fun_mul hexp
  convert hprod using 1
  have hy1_eq : γ * Real.exp (y2 γ t₀ - t₀) = y1 γ t₀ / t₀ := by
    unfold y1; field_simp [ht₀_pos.ne']
  unfold y1Deriv y2Deriv
  calc (y1 γ t₀ / (t₀ * (1 - y1 γ t₀ * y2 γ t₀))) * (1 - t₀ + y2 γ t₀ * (1 - γ * t₀))
      = (y1 γ t₀ / t₀) + y1 γ t₀ * ((y2 γ t₀ / (t₀ * (1 - y1 γ t₀ * y2 γ t₀))) *
          (1 - γ * t₀ + y1 γ t₀ * (1 - t₀)) - 1) := by
            field_simp [ht₀_pos.ne', h1m]; ring
    _ = γ * Real.exp (y2 γ t₀ - t₀) +
        γ * t₀ * (Real.exp (y2 γ t₀ - t₀) *
          (y2 γ t₀ / (t₀ * (1 - y1 γ t₀ * y2 γ t₀)) * (1 - γ * t₀ + y1 γ t₀ * (1 - t₀)) - 1)) := by
            rw [hy1_eq]; unfold y1; ring

/-- Strict negativity of `y₂'(t)` for every `γ ≥ 1` and `t > 1/√γ`. -/
theorem y2Deriv_neg {γ t : ℝ} (hγ : 1 ≤ γ) (ht : tGel γ < t) :
    y2Deriv γ t < 0 := by
  have hγ_pos : 0 < γ := by linarith
  have ⟨ht_pos, hγt2⟩ := (gt_tGel_iff hγ_pos).mp ht
  have hy1_pos := y1_pos hγ_pos ht
  have hy2_pos := y2_pos hγ_pos ht
  have h1m : 0 < 1 - y1 γ t * y2 γ t := by linarith [y1_mul_y2_lt_one hγ_pos ht]
  unfold y2Deriv
  have hpref : 0 < y2 γ t / (t * (1 - y1 γ t * y2 γ t)) := by positivity
  have hbrack : (1 - γ * t) + y1 γ t * (1 - t) < 0 := by
    rcases le_or_gt 1 t with ht1 | ht1
    · have h1 : 1 - t ≤ 0 := by linarith
      have h2 : y1 γ t * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy1_pos.le h1
      rcases eq_or_lt_of_le hγ with rfl | hγ_gt
      · have hgt1 : 1 < t := by simpa [tGel] using ht
        linarith
      · nlinarith
    · have hy1_lt := y1_lt_gamma_t hγ_pos ht
      have h1mt : 0 < 1 - t := by linarith
      have hstep : y1 γ t * (1 - t) < γ * t * (1 - t) := mul_lt_mul_of_pos_right hy1_lt h1mt
      nlinarith
  exact mul_neg_of_pos_of_neg hpref hbrack

/-- **Theorem 2, Part 1**: For every `γ ≥ 1`, `y₂(t)` is strictly decreasing on `(1/√γ, ∞)`. -/
theorem y2_strictAntiOn {γ : ℝ} (hγ : 1 ≤ γ) :
    StrictAntiOn (fun t => y2 γ t) (Ioi (tGel γ)) := by
  have hγ_pos : 0 < γ := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi (tGel γ)) ?_ ?_
  · intro t ht
    exact (hasDerivAt_y2 hγ_pos ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_y2 hγ_pos ht).deriv]
    exact y2Deriv_neg hγ ht

/-- For `γ ≥ 1` and `t ≥ 1` (with `t > 1/√γ`), `y₁'(t) < 0` strictly. -/
theorem y1Deriv_neg_of_one_le {γ t : ℝ} (hγ : 1 ≤ γ) (ht : tGel γ < t) (ht1 : 1 ≤ t) :
    y1Deriv γ t < 0 := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht).1
  have hy1_pos := y1_pos hγ_pos ht
  have hy2_pos := y2_pos hγ_pos ht
  have h1m : 0 < 1 - y1 γ t * y2 γ t := by linarith [y1_mul_y2_lt_one hγ_pos ht]
  unfold y1Deriv
  have hpref : 0 < y1 γ t / (t * (1 - y1 γ t * y2 γ t)) := by positivity
  have hbrack : (1 - t) + y2 γ t * (1 - γ * t) < 0 := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_gt
    · have hgt1 : 1 < t := by simpa [tGel] using ht
      nlinarith
    · have hgt1 : 1 < γ * t := by nlinarith
      have hneg : y2 γ t * (1 - γ * t) < 0 := mul_neg_of_pos_of_neg hy2_pos (by linarith)
      linarith
  exact mul_neg_of_pos_of_neg hpref hbrack

end BipartiteStep1

section BipartiteStep2

/-! ### Step 2: Exact Right-Derivative Limits at Gelation `t ↓ 1/√γ` -/

/-- At `t = tGel γ = 1/√γ`, `g_{tGel}(y) > 0` strictly for all `y < tGel γ`. -/
lemma gFun_tGel_pos {γ y : ℝ} (hγ : 0 < γ) (hy : y < tGel γ) :
    0 < gFun γ (tGel γ) y := by
  have ht_pos : 0 < tGel γ := tGel_pos hγ
  have hcont : Continuous (fun z => gFun γ (tGel γ) z) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_gFun_y γ (tGel γ) z).continuousAt
  have hdg0 : gDerivY γ (tGel γ) (tGel γ) = 0 := by
    rw [gDerivY_self]
    unfold tGel
    rw [div_pow, one_pow, Real.sq_sqrt hγ.le]
    field_simp [hγ.ne']
    ring
  have hanti : StrictAntiOn (fun z => gFun γ (tGel γ) z) (Iic (tGel γ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic (tGel γ)) hcont.continuousOn fun z hz => ?_
    rw [interior_Iic] at hz
    rw [(hasDerivAt_gFun_y γ (tGel γ) z).deriv]
    exact lt_of_lt_of_eq (gDerivY_strictMono hγ ht_pos hz) hdg0
  rw [← gFun_self γ (tGel γ)]
  exact hanti hy.le (le_refl (tGel γ)) hy

/-- As `t ↓ 1/√γ`, `y₂(γ, t) → 1/√γ`. -/
theorem tendsto_y2_tGel {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => y2 γ t) (𝓝[>] (tGel γ)) (𝓝 (tGel γ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht_pos : 0 < tGel γ := tGel_pos hγ
  set δ₀ : ℝ := min (ε / 2) (tGel γ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hδ₀_lt_ε : δ₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ₀_lt_t : δ₀ < tGel γ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set a : ℝ := tGel γ - δ₀
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < tGel γ := by linarith
  have hga_pos : 0 < gFun γ (tGel γ) a := gFun_tGel_pos hγ ha_lt
  have hcont_t : Continuous (fun t => gFun γ t a) := by
    unfold gFun psi; fun_prop
  have hev_g : ∀ᶠ t in 𝓝[>] (tGel γ), 0 < gFun γ t a :=
    nhdsWithin_le_nhds (hcont_t.continuousAt.eventually (Ioi_mem_nhds hga_pos))
  have hev_close : ∀ᶠ t in 𝓝[>] (tGel γ), t < tGel γ + δ₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hev_g, hev_close] with t ht_gt hga_t ht_close
  have hspec := y2_spec hγ ht_gt
  have hlt_t : y2 γ t < t := hspec.2.1
  have hgt_a : a < y2 γ t := by
    by_contra hnot
    have hle : y2 γ t ≤ a := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hspec.2.2.1] at hga_t; linarith
    · linarith [hspec.2.2.2.2.2.1 a hlt (lt_trans ha_lt ht_gt)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- As `t ↓ 1/√γ`, `y₁(γ, t) → √γ`. -/
theorem tendsto_y1_tGel {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => y1 γ t) (𝓝[>] (tGel γ)) (𝓝 (Real.sqrt γ)) := by
  unfold y1
  have ht_id : Tendsto (fun t : ℝ => t) (𝓝[>] (tGel γ)) (𝓝 (tGel γ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hy2 := tendsto_y2_tGel hγ
  have hexp : Tendsto (fun t => Real.exp (y2 γ t - t)) (𝓝[>] (tGel γ)) (𝓝 1) := by
    have hsub : Tendsto (fun t => y2 γ t - t) (𝓝[>] (tGel γ)) (𝓝 0) := by
      simpa using hy2.sub ht_id
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hsub
  have hlim : γ * tGel γ * 1 = Real.sqrt γ := by
    unfold tGel
    have hsq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    rw [mul_one, mul_div_assoc', mul_one, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hγ.le]
  rw [← hlim]
  exact ((tendsto_const_nhds.mul ht_id).mul hexp)

/-- Normalized second-order remainder `R(z) = (-log(1 - z) - z) / z^2` for `z ∈ (0, 1)`. -/
noncomputable def negLogRem (z : ℝ) : ℝ :=
  (-Real.log (1 - z) - z) / z ^ 2

lemma negLogRem_gt_half {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 / 2 : ℝ) < negLogRem z := by
  set f : ℝ → ℝ := fun x => -Real.log (1 - x) - x - x ^ 2 / 2
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (x ^ 2 / (1 - x)) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun u => 1 - u) (-1) x := hid.const_sub 1
    have hlog : HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - x)) x := by
      have := (h1.log h1mx).neg
      convert this using 1
      ring
    have hsq : HasDerivAt (fun u => u ^ 2 / 2) x x := by
      have := (hid.pow 2).div_const 2
      convert this using 1
      ring
    have htot := (hlog.fun_sub hid).fun_sub hsq
    convert htot using 1
    field_simp [h1mx]
    ring
  have hmono : StrictMonoOn f (Icc 0 z) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 z) ?_ ?_
    · intro x hx
      exact (hderiv x ⟨hx.1, lt_of_le_of_lt hx.2 hz1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, lt_trans hx.2 hz1⟩).deriv]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hx_pos : 0 < x := hx.1
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : 0 < f z := by
    rw [← hf0]
    exact hmono (left_mem_Icc.mpr hz0.le) (right_mem_Icc.mpr hz0.le) hz0
  unfold negLogRem
  rw [lt_div_iff₀ (sq_pos_of_pos hz0)]
  dsimp [f] at hfz
  linarith

lemma negLogRem_lt_half_add {z : ℝ} (hz0 : 0 < z) (hz_half : z < 1 / 2) :
    negLogRem z < 1 / 2 + z := by
  set f : ℝ → ℝ := fun x => -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3
  have hderiv : ∀ x ∈ Ico (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt f (x ^ 2 * (3 * x - 2) / (1 - x)) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun u => 1 - u) (-1) x := hid.const_sub 1
    have hlog : HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - x)) x := by
      have := (h1.log h1mx).neg
      convert this using 1
      ring
    have hsq : HasDerivAt (fun u => u ^ 2 / 2) x x := by
      have := (hid.pow 2).div_const 2
      convert this using 1
      ring
    have hcube : HasDerivAt (fun u => u ^ 3) (3 * x ^ 2) x := by
      have := hid.pow 3
      convert this using 1
      ring
    have htot := ((hlog.fun_sub hid).fun_sub hsq).fun_sub hcube
    convert htot using 1
    field_simp [h1mx]
    ring
  have hanti : StrictAntiOn f (Icc 0 z) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 z) ?_ ?_
    · intro x hx
      exact (hderiv x ⟨hx.1, lt_of_le_of_lt hx.2 hz_half⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, lt_trans hx.2 hz_half⟩).deriv]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
      have hneg : 3 * x - 2 < 0 := by linarith [hx.2]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx2 hneg) h1mx
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : f z < 0 := by
    rw [← hf0]
    exact hanti (left_mem_Icc.mpr hz0.le) (right_mem_Icc.mpr hz0.le) hz0
  unfold negLogRem
  rw [div_lt_iff₀ (sq_pos_of_pos hz0)]
  dsimp [f] at hfz
  linarith

lemma tendsto_negLogRem_zero :
    Tendsto negLogRem (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun z : ℝ => (1 / 2 : ℝ) + z) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · have hmem : Ioo (0 : ℝ) (1 / 2 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with z hz
    exact (negLogRem_gt_half hz.1 (lt_trans hz.2 (by norm_num))).le
  · have hmem : Ioo (0 : ℝ) (1 / 2 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with z hz
    exact (negLogRem_lt_half_add hz.1 hz.2).le

/-- **Theorem 2, Part 2 (Exact Right-Derivative Limits at Gelation `t ↓ 1/√γ`)**:
For every `γ ≥ 1`:
- `lim_{t ↓ 1/√γ} y₁'(t) = γ (√γ - 3) / (√γ + 1)`,
- `lim_{t ↓ 1/√γ} y₂'(t) = -(3 √γ - 1) / (√γ + 1) < 0`. -/
theorem tendsto_y1Deriv_y2Deriv_tGel {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (fun t => y1Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (γ * (Real.sqrt γ - 3) / (Real.sqrt γ + 1))) ∧
    Tendsto (fun t => y2Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (-(3 * Real.sqrt γ - 1) / (Real.sqrt γ + 1))) := by
  have hγ_pos : 0 < γ := by linarith
  set s : ℝ := Real.sqrt γ
  have hs_ge1 : 1 ≤ s := by
    have : Real.sqrt 1 ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ
    simpa [s] using this
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ_pos.le
  have htGel_eq : tGel γ = 1 / s := rfl
  set p : ℝ → ℝ := fun t => 1 - y1 γ t / (γ * t)
  set q : ℝ → ℝ := fun t => 1 - y2 γ t / t
  have ht_id : Tendsto (fun t : ℝ => t) (𝓝[>] (tGel γ)) (𝓝 (1 / s)) := by
    rw [← htGel_eq]; exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hy2_t : Tendsto (fun t => y2 γ t) (𝓝[>] (tGel γ)) (𝓝 (1 / s)) := by
    rw [← htGel_eq]; exact tendsto_y2_tGel hγ_pos
  have hy1_t : Tendsto (fun t => y1 γ t) (𝓝[>] (tGel γ)) (𝓝 s) := tendsto_y1_tGel hγ_pos
  have hp_tend0 : Tendsto p (𝓝[>] (tGel γ)) (𝓝 0) := by
    have hdiv : Tendsto (fun t => y1 γ t / (γ * t)) (𝓝[>] (tGel γ)) (𝓝 (s / (γ * (1 / s)))) :=
      hy1_t.div (tendsto_const_nhds.mul ht_id) (by positivity)
    have hval : s / (γ * (1 / s)) = 1 := by
      rw [← hs_sq]; field_simp [hs_pos.ne']
    rw [hval] at hdiv
    simpa [p] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hq_tend0 : Tendsto q (𝓝[>] (tGel γ)) (𝓝 0) := by
    have hdiv : Tendsto (fun t => y2 γ t / t) (𝓝[>] (tGel γ)) (𝓝 ((1 / s) / (1 / s))) :=
      hy2_t.div ht_id (by positivity)
    rw [div_self (by positivity)] at hdiv
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hp_pos_ev : ∀ᶠ t in 𝓝[>] (tGel γ), 0 < p t ∧ p t < 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht).1
    have hγt_pos : 0 < γ * t := mul_pos hγ_pos ht_pos
    refine ⟨by dsimp [p]; linarith [(div_lt_one hγt_pos).mpr (y1_lt_gamma_t hγ_pos ht)],
            by dsimp [p]; linarith [div_pos (y1_pos hγ_pos ht) hγt_pos]⟩
  have hq_pos_ev : ∀ᶠ t in 𝓝[>] (tGel γ), 0 < q t ∧ q t < 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht).1
    refine ⟨by dsimp [q]; linarith [(div_lt_one ht_pos).mpr (y2_lt_t hγ_pos ht)],
            by dsimp [q]; linarith [div_pos (y2_pos hγ_pos ht) ht_pos]⟩
  have hRp_tend : Tendsto (fun t => negLogRem (p t)) (𝓝[>] (tGel γ)) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_negLogRem_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend0 ?_)
    filter_upwards [hp_pos_ev] with t ht; exact ht.1
  have hRq_tend : Tendsto (fun t => negLogRem (q t)) (𝓝[>] (tGel γ)) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_negLogRem_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend0 ?_)
    filter_upwards [hq_pos_ev] with t ht; exact ht.1
  -- Exact algebraic formula for p(t) / (t - 1/s) on t > 1/s.
  have hp_ratio_eq : ∀ t, tGel γ < t →
      p t / (t - 1 / s) =
        (s * t * (s * t + 1)) /
          (t * negLogRem (p t) + negLogRem (q t) * (1 + negLogRem (p t) * p t) ^ 2) := by
    intro t ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht).1
    have hγt_pos : 0 < γ * t := mul_pos hγ_pos ht_pos
    have hp0 : 0 < p t := by dsimp [p]; linarith [(div_lt_one hγt_pos).mpr (y1_lt_gamma_t hγ_pos ht)]
    have hp1 : p t < 1 := by dsimp [p]; linarith [div_pos (y1_pos hγ_pos ht) hγt_pos]
    have hq0 : 0 < q t := by dsimp [q]; linarith [(div_lt_one ht_pos).mpr (y2_lt_t hγ_pos ht)]
    have hq1 : q t < 1 := by dsimp [q]; linarith [div_pos (y2_pos hγ_pos ht) ht_pos]
    have h1mp : 1 - p t = Real.exp (-(t * q t)) := by
      have harg : -(t * q t) = y2 γ t - t := by dsimp [q]; field_simp [ht_pos.ne']; ring
      rw [harg]
      dsimp [p]
      unfold y1
      field_simp [hγt_pos.ne']
      ring
    have h1mq : 1 - q t = Real.exp (-(γ * t * p t)) := by
      have hpsi := psi_y2 hγ_pos ht
      unfold psi at hpsi
      have harg : γ * t * (Real.exp (y2 γ t - t) - 1) = -(γ * t * p t) := by
        dsimp [p]; unfold y1; field_simp [hγt_pos.ne']; ring
      rw [harg] at hpsi
      have hdiv : y2 γ t / t = Real.exp (-(γ * t * p t)) := by
        rw [div_eq_iff ht_pos.ne', mul_comm, hpsi]
      dsimp [q]; linarith
    have hlogp : -Real.log (1 - p t) = t * q t := by
      rw [h1mp, Real.log_exp]; ring
    have hlogq : -Real.log (1 - q t) = γ * t * p t := by
      rw [h1mq, Real.log_exp]; ring
    have hRp : -Real.log (1 - p t) = p t * (1 + negLogRem (p t) * p t) := by
      unfold negLogRem
      field_simp [hp0.ne']
      ring
    have hRq : -Real.log (1 - q t) = q t + negLogRem (q t) * q t ^ 2 := by
      unfold negLogRem
      field_simp [hq0.ne']
      ring
    have hq_from_p : q t = p t * (1 + negLogRem (p t) * p t) / t := by
      have : t * q t = p t * (1 + negLogRem (p t) * p t) := by linarith
      field_simp [ht_pos.ne']
      linarith
    have hmain : (t * negLogRem (p t) + negLogRem (q t) * (1 + negLogRem (p t) * p t) ^ 2) * p t =
        s * t * (s * t + 1) * (t - 1 / s) := by
      set Rq : ℝ := negLogRem (q t)
      have hsub : γ * t * p t = q t + Rq * q t ^ 2 := by linarith
      rw [hq_from_p] at hsub
      have hmul := congrArg (fun z => t ^ 2 * z) hsub
      field_simp [ht_pos.ne'] at hmul
      have hdiff : (t * negLogRem (p t) + Rq * (1 + negLogRem (p t) * p t) ^ 2) * p t =
          γ * t ^ 3 - t := by linear_combination -hmul
      rw [hdiff, ← hs_sq]
      field_simp [hs_pos.ne']
      ring
    have hRp_pos : 0 < negLogRem (p t) := lt_trans (by norm_num) (negLogRem_gt_half hp0 hp1)
    have hRq_pos : 0 < negLogRem (q t) := lt_trans (by norm_num) (negLogRem_gt_half hq0 hq1)
    have hden_pos : 0 < t * negLogRem (p t) + negLogRem (q t) * (1 + negLogRem (p t) * p t) ^ 2 := by
      positivity
    have hsub_pos : 0 < t - 1 / s := by rw [← htGel_eq]; linarith
    rw [div_eq_div_iff hsub_pos.ne' hden_pos.ne']
    linarith
  -- Limit of p(t)/(t - 1/s) is 4s/(s + 1).
  have hp_ratio_tend : Tendsto (fun t => p t / (t - 1 / s)) (𝓝[>] (tGel γ))
      (𝓝 (4 * s / (s + 1))) := by
    have hnum : Tendsto (fun t => s * t * (s * t + 1)) (𝓝[>] (tGel γ))
        (𝓝 (s * (1 / s) * (s * (1 / s) + 1))) :=
      (tendsto_const_nhds.mul ht_id).mul ((tendsto_const_nhds.mul ht_id).add tendsto_const_nhds)
    have hden : Tendsto (fun t =>
        t * negLogRem (p t) + negLogRem (q t) * (1 + negLogRem (p t) * p t) ^ 2)
        (𝓝[>] (tGel γ))
        (𝓝 ((1 / s) * (1 / 2) + (1 / 2) * (1 + (1 / 2) * 0) ^ 2)) :=
      (ht_id.mul hRp_tend).add
        (hRq_tend.mul (((tendsto_const_nhds.add (hRp_tend.mul hp_tend0)).pow 2)))
    have hden_ne : (1 / s) * (1 / 2) + (1 / 2) * (1 + (1 / 2) * 0) ^ 2 ≠ 0 := by positivity
    have hquot := hnum.div hden hden_ne
    have hlim_val : (s * (1 / s) * (s * (1 / s) + 1)) /
        ((1 / s) * (1 / 2) + (1 / 2) * (1 + (1 / 2) * 0) ^ 2) = 4 * s / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      field_simp [hs_pos.ne', hs1]
      ring
    rw [hlim_val] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hp_ratio_eq t ht).symm
  -- Limit of q(t)/(t - 1/s) is 4s^2/(s + 1).
  have hq_ratio_tend : Tendsto (fun t => q t / (t - 1 / s)) (𝓝[>] (tGel γ))
      (𝓝 (4 * s ^ 2 / (s + 1))) := by
    have hprod : Tendsto (fun t => ((1 + negLogRem (p t) * p t) / t) * (p t / (t - 1 / s)))
        (𝓝[>] (tGel γ)) (𝓝 (((1 + (1 / 2) * 0) / (1 / s)) * (4 * s / (s + 1)))) :=
      ((tendsto_const_nhds.add (hRp_tend.mul hp_tend0)).div ht_id (by positivity)).mul hp_ratio_tend
    have hlim_val : ((1 + (1 / 2) * 0) / (1 / s)) * (4 * s / (s + 1)) = 4 * s ^ 2 / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      field_simp [hs_pos.ne', hs1]
      ring
    rw [hlim_val] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hγt_pos : 0 < γ * t := mul_pos hγ_pos ht_pos
    have hp0 : 0 < p t := by dsimp [p]; linarith [(div_lt_one hγt_pos).mpr (y1_lt_gamma_t hγ_pos ht_lt)]
    have h1mp : 1 - p t = Real.exp (-(t * q t)) := by
      have harg : -(t * q t) = y2 γ t - t := by dsimp [q]; field_simp [ht_pos.ne']; ring
      rw [harg]; dsimp [p]; unfold y1; field_simp [hγt_pos.ne']; ring
    have hlogp : -Real.log (1 - p t) = t * q t := by rw [h1mp, Real.log_exp]; ring
    have hRp : -Real.log (1 - p t) = p t * (1 + negLogRem (p t) * p t) := by
      unfold negLogRem; field_simp [hp0.ne']; ring
    have hsub_pos : 0 < t - 1 / s := by rw [← htGel_eq]; linarith
    have hq_eq : q t = p t * (1 + negLogRem (p t) * p t) / t := by
      field_simp [ht_pos.ne']; linarith
    rw [hq_eq]
    field_simp [ht_pos.ne', hsub_pos.ne']
  -- Limit of (1 - y1(t)*y2(t)) / (t - 1/s) is 2*s.
  have hden1m_tend : Tendsto (fun t => (1 - y1 γ t * y2 γ t) / (t - 1 / s))
      (𝓝[>] (tGel γ)) (𝓝 (2 * s)) := by
    have hexpr : Tendsto (fun t =>
        -(s * (s * t + 1)) +
          γ * t ^ 2 * (p t / (t - 1 / s) + q t / (t - 1 / s) - (p t / (t - 1 / s)) * q t))
        (𝓝[>] (tGel γ))
        (𝓝 (-(s * (s * (1 / s) + 1)) +
          γ * (1 / s) ^ 2 * (4 * s / (s + 1) + 4 * s ^ 2 / (s + 1) - (4 * s / (s + 1)) * 0))) := by
      refine (((tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht_id).add tendsto_const_nhds)).neg).add ?_)
      exact (tendsto_const_nhds.mul (ht_id.pow 2)).mul
        ((hp_ratio_tend.add hq_ratio_tend).sub (hp_ratio_tend.mul hq_tend0))
    have hlim_val : -(s * (s * (1 / s) + 1)) +
        γ * (1 / s) ^ 2 * (4 * s / (s + 1) + 4 * s ^ 2 / (s + 1) - (4 * s / (s + 1)) * 0) = 2 * s := by
      have hs1 : s + 1 ≠ 0 := by linarith
      rw [← hs_sq]; field_simp [hs_pos.ne', hs1]; ring
    rw [hlim_val] at hexpr
    refine hexpr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hsub_pos : 0 < t - 1 / s := by rw [← htGel_eq]; linarith
    have hy1_eq : y1 γ t = γ * t * (1 - p t) := by
      dsimp [p]; field_simp [hγ_pos.ne', ht_pos.ne']; ring
    have hy2_eq : y2 γ t = t * (1 - q t) := by
      dsimp [q]; field_simp [ht_pos.ne']; ring
    rw [hy1_eq, hy2_eq, ← hs_sq]
    have hnum_eq : 1 - s ^ 2 * t * (1 - p t) * (t * (1 - q t)) =
        -(s * (s * t + 1)) * (t - 1 / s) + s ^ 2 * t ^ 2 * (p t + q t - p t * q t) := by
      field_simp [hs_pos.ne']; ring
    rw [hnum_eq]
    set d : ℝ := t - 1 / s
    have hd : d ≠ 0 := hsub_pos.ne'
    field_simp [hd]
  -- Limit of [(1 - t) + y2(t)*(1 - γ*t)] / (t - 1/s) is 2*s*(s - 3)/(s + 1).
  have hnum1_tend : Tendsto (fun t => ((1 - t) + y2 γ t * (1 - γ * t)) / (t - 1 / s))
      (𝓝[>] (tGel γ)) (𝓝 (2 * s * (s - 3) / (s + 1))) := by
    have hexpr : Tendsto (fun t =>
        -(s * (s * t + 1)) - t * (1 - γ * t) * (q t / (t - 1 / s)))
        (𝓝[>] (tGel γ))
        (𝓝 (-(s * (s * (1 / s) + 1)) - (1 / s) * (1 - γ * (1 / s)) * (4 * s ^ 2 / (s + 1)))) := by
      refine ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht_id).add tendsto_const_nhds)).neg).sub ?_
      exact (ht_id.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_id))).mul hq_ratio_tend
    have hlim_val : -(s * (s * (1 / s) + 1)) -
        (1 / s) * (1 - γ * (1 / s)) * (4 * s ^ 2 / (s + 1)) = 2 * s * (s - 3) / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      rw [← hs_sq]; field_simp [hs_pos.ne', hs1]; ring
    rw [hlim_val] at hexpr
    refine hexpr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hsub_pos : 0 < t - 1 / s := by rw [← htGel_eq]; linarith
    have hy2_eq : y2 γ t = t * (1 - q t) := by
      dsimp [q]; field_simp [ht_pos.ne']; ring
    rw [hy2_eq, ← hs_sq]
    have hnum_eq : 1 - t + t * (1 - q t) * (1 - s ^ 2 * t) =
        -(s * (s * t + 1)) * (t - 1 / s) - t * (1 - s ^ 2 * t) * q t := by
      field_simp [hs_pos.ne']; ring
    rw [hnum_eq]
    set d : ℝ := t - 1 / s
    have hd : d ≠ 0 := hsub_pos.ne'
    field_simp [hd]
  -- Limit of [(1 - γ*t) + y1(t)*(1 - t)] / (t - 1/s) is -2*s*(3*s - 1)/(s + 1).
  have hnum2_tend : Tendsto (fun t => ((1 - γ * t) + y1 γ t * (1 - t)) / (t - 1 / s))
      (𝓝[>] (tGel γ)) (𝓝 (-(2 * s * (3 * s - 1)) / (s + 1))) := by
    have hexpr : Tendsto (fun t =>
        -(s * (s * t + 1)) - γ * t * (1 - t) * (p t / (t - 1 / s)))
        (𝓝[>] (tGel γ))
        (𝓝 (-(s * (s * (1 / s) + 1)) - γ * (1 / s) * (1 - 1 / s) * (4 * s / (s + 1)))) := by
      refine ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht_id).add tendsto_const_nhds)).neg).sub ?_
      exact ((tendsto_const_nhds.mul ht_id).mul (tendsto_const_nhds.sub ht_id)).mul hp_ratio_tend
    have hlim_val : -(s * (s * (1 / s) + 1)) -
        γ * (1 / s) * (1 - 1 / s) * (4 * s / (s + 1)) = -(2 * s * (3 * s - 1)) / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      rw [← hs_sq]; field_simp [hs_pos.ne', hs1]; ring
    rw [hlim_val] at hexpr
    refine hexpr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hsub_pos : 0 < t - 1 / s := by rw [← htGel_eq]; linarith
    have hy1_eq : y1 γ t = γ * t * (1 - p t) := by
      dsimp [p]; field_simp [hγ_pos.ne', ht_pos.ne']; ring
    rw [hy1_eq, ← hs_sq]
    have hnum_eq : 1 - s ^ 2 * t + s ^ 2 * t * (1 - p t) * (1 - t) =
        -(s * (s * t + 1)) * (t - 1 / s) - s ^ 2 * t * (1 - t) * p t := by
      field_simp [hs_pos.ne']; ring
    rw [hnum_eq]
    set d : ℝ := t - 1 / s
    have hd : d ≠ 0 := hsub_pos.ne'
    field_simp [hd]
  -- Combine into limits of y1Deriv and y2Deriv.
  constructor
  · have hcomb : Tendsto (fun t =>
        (y1 γ t / (t * ((1 - y1 γ t * y2 γ t) / (t - 1 / s)))) *
          (((1 - t) + y2 γ t * (1 - γ * t)) / (t - 1 / s)))
        (𝓝[>] (tGel γ))
        (𝓝 ((s / ((1 / s) * (2 * s))) * (2 * s * (s - 3) / (s + 1)))) :=
      (hy1_t.div (ht_id.mul hden1m_tend) (by positivity)).mul hnum1_tend
    have hval : (s / ((1 / s) * (2 * s))) * (2 * s * (s - 3) / (s + 1)) =
        γ * (s - 3) / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      rw [← hs_sq]; field_simp [hs_pos.ne', hs1]
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hsub_ne : t - 1 / s ≠ 0 := by rw [← htGel_eq]; linarith
    have h1m_ne : 1 - y1 γ t * y2 γ t ≠ 0 := by linarith [y1_mul_y2_lt_one hγ_pos ht_lt]
    unfold y1Deriv
    set d : ℝ := t - 1 / s
    field_simp [ht_pos.ne', hsub_ne, h1m_ne]
  · have hcomb : Tendsto (fun t =>
        (y2 γ t / (t * ((1 - y1 γ t * y2 γ t) / (t - 1 / s)))) *
          (((1 - γ * t) + y1 γ t * (1 - t)) / (t - 1 / s)))
        (𝓝[>] (tGel γ))
        (𝓝 (((1 / s) / ((1 / s) * (2 * s))) * (-(2 * s * (3 * s - 1)) / (s + 1)))) :=
      (hy2_t.div (ht_id.mul hden1m_tend) (by positivity)).mul hnum2_tend
    have hval : ((1 / s) / ((1 / s) * (2 * s))) * (-(2 * s * (3 * s - 1)) / (s + 1)) =
        -(3 * s - 1) / (s + 1) := by
      have hs1 : s + 1 ≠ 0 := by linarith
      field_simp [hs_pos.ne', hs1]
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : tGel γ < t := ht
    have ht_pos := ((gt_tGel_iff hγ_pos).mp ht_lt).1
    have hsub_ne : t - 1 / s ≠ 0 := by rw [← htGel_eq]; linarith
    have h1m_ne : 1 - y1 γ t * y2 γ t ≠ 0 := by linarith [y1_mul_y2_lt_one hγ_pos ht_lt]
    unfold y2Deriv
    set d : ℝ := t - 1 / s
    field_simp [ht_pos.ne', hsub_ne, h1m_ne]

end BipartiteStep2

section BipartiteStep3

/-! ### Step 3: Exact Elimination of `y₂(t)` via `H_γ(t)` and Cubic Factorization of `H_γ'(t)` -/

/-- Auxiliary threshold `η_γ(t) = (1 - t) / (γ t - 1)` on `(1/√γ, 1)`. -/
noncomputable def eta (γ t : ℝ) : ℝ := (1 - t) / (γ * t - 1)

/-- Positive auxiliary exponent argument `x_γ(t) = t - η_γ(t) = (γ t^2 - 1) / (γ t - 1)`. -/
noncomputable def xFun (γ t : ℝ) : ℝ := t - eta γ t

/-- Explicit elementary function `H_γ(t) = ln((1 - t)/(t(γ t - 1))) + γ t (1 - exp(-x_γ(t)))`. -/
noncomputable def HFun (γ t : ℝ) : ℝ :=
  Real.log ((1 - t) / (t * (γ * t - 1))) + γ * t * (1 - Real.exp (-xFun γ t))

/-- Cubic polynomial `P_γ(t) = -γ^2 t^3 + (γ^2 + 2 γ) t^2 - 3 γ t + 1`. -/
noncomputable def PFun (γ t : ℝ) : ℝ :=
  -γ ^ 2 * t ^ 3 + (γ ^ 2 + 2 * γ) * t ^ 2 - 3 * γ * t + 1

/-- Positive prefactor in `H_γ'(t) = HPrefactor γ t * PFun γ t`. -/
noncomputable def HPrefactor (γ t : ℝ) : ℝ :=
  (1 - (1 - xFun γ t) * Real.exp (-xFun γ t)) / (t * (1 - t) * (γ * t - 1))

lemma gamma_mul_t_gt_one {γ t : ℝ} (hγ : 1 < γ) (ht : tGel γ < t) : 1 < γ * t := by
  have hγ_pos : 0 < γ := by linarith
  have hsq_gt1 : 1 < Real.sqrt γ := by
    have : Real.sqrt 1 < Real.sqrt γ := Real.sqrt_lt_sqrt zero_le_one hγ
    simpa using this
  have h1 : 1 / Real.sqrt γ < t := ht
  have h2 : Real.sqrt γ < γ * t := by
    have hmul := mul_lt_mul_of_pos_left h1 hγ_pos
    have hsimp : γ * (1 / Real.sqrt γ) = Real.sqrt γ := by
      have hsq_pos : 0 < Real.sqrt γ := by linarith
      rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hγ_pos.le]
    linarith
  linarith

lemma eta_bounds {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1) :
    0 < eta γ t ∧ eta γ t < t ∧ 0 < xFun γ t := by
  have hγ_pos : 0 < γ := by linarith
  have ⟨_, hγt2⟩ := (gt_tGel_iff hγ_pos).mp ht1
  have hγt_gt1 : 1 < γ * t := gamma_mul_t_gt_one hγ ht1
  have hden : 0 < γ * t - 1 := by linarith
  have heta_pos : 0 < eta γ t := div_pos (by linarith) hden
  have heta_lt : eta γ t < t := by
    unfold eta
    rw [div_lt_iff₀ hden]
    nlinarith
  exact ⟨heta_pos, heta_lt, by unfold xFun; linarith⟩

lemma xFun_eq_div {γ t : ℝ} (hγt : γ * t - 1 ≠ 0) :
    xFun γ t = (γ * t ^ 2 - 1) / (γ * t - 1) := by
  unfold xFun eta
  rw [eq_div_iff hγt, sub_mul, div_mul_cancel₀ _ hγt]
  ring

lemma HFun_eq_log_ratio {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1) :
    HFun γ t = Real.log (eta γ t / psi γ t (eta γ t)) := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht1).1
  have hγt_gt1 : 1 < γ * t := gamma_mul_t_gt_one hγ ht1
  have hden : 0 < γ * t - 1 := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hfrac_pos : 0 < (1 - t) / (t * (γ * t - 1)) := by positivity
  have hratio : eta γ t / psi γ t (eta γ t) =
      ((1 - t) / (t * (γ * t - 1))) * Real.exp (γ * t * (1 - Real.exp (-xFun γ t))) := by
    have harg : -(γ * t * (Real.exp (eta γ t - t) - 1)) =
        γ * t * (1 - Real.exp (-xFun γ t)) := by
      unfold xFun; ring_nf
    unfold psi
    rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg, harg]
    unfold eta
    rw [div_div, mul_comm (γ * t - 1) t]
  rw [hratio, Real.log_mul hfrac_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  rfl

/-- **Exact Sign Equivalence (6)**: On `(1/√γ, 1)` for `γ > 1`, `y₁'(t)` and `H_γ(t)` have the
exact same sign (`>`, `=`, `<`). -/
theorem y1Deriv_sign_iff_HFun {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1) :
    (0 < y1Deriv γ t ↔ 0 < HFun γ t) ∧
    (y1Deriv γ t = 0 ↔ HFun γ t = 0) ∧
    (y1Deriv γ t < 0 ↔ HFun γ t < 0) := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht1).1
  have hγt_gt1 : 1 < γ * t := gamma_mul_t_gt_one hγ ht1
  have hden : 0 < γ * t - 1 := by linarith
  have h1m : 0 < 1 - y1 γ t * y2 γ t := by linarith [y1_mul_y2_lt_one hγ_pos ht1]
  have hy1_pos := y1_pos hγ_pos ht1
  have ⟨heta_pos, heta_lt, _⟩ := eta_bounds hγ ht1 ht2
  have hpsi_pos : 0 < psi γ t (eta γ t) := psi_pos ht_pos
  have hpref_pos : 0 < y1 γ t * (γ * t - 1) / (t * (1 - y1 γ t * y2 γ t)) := by positivity
  have hy1d_eq : y1Deriv γ t =
      (y1 γ t * (γ * t - 1) / (t * (1 - y1 γ t * y2 γ t))) * (eta γ t - y2 γ t) := by
    have hmul : (γ * t - 1) * (eta γ t - y2 γ t) = (1 - t) + y2 γ t * (1 - γ * t) := by
      unfold eta
      rw [mul_sub, mul_div_cancel₀ _ hden.ne']
      ring
    unfold y1Deriv
    rw [← hmul]
    ring
  have hspec := y2_spec hγ_pos ht1
  have hH_eq := HFun_eq_log_ratio hγ ht1 ht2
  -- First prove exact equivalence for each of the three signs via eta vs y2 and gFun(eta).
  have hpos : 0 < y1Deriv γ t ↔ 0 < HFun γ t := by
    rw [hy1d_eq, mul_pos_iff_of_pos_left hpref_pos, hH_eq,
        Real.log_pos_iff (div_pos heta_pos hpsi_pos).le, one_lt_div hpsi_pos]
    constructor
    · intro h
      have hgn : gFun γ t (eta γ t) < 0 := hspec.2.2.2.2.2.1 (eta γ t) (by linarith) heta_lt
      unfold gFun at hgn; linarith
    · intro h
      have hgn : gFun γ t (eta γ t) < 0 := by unfold gFun; linarith
      by_contra hle
      have hle' : eta γ t ≤ y2 γ t := by linarith
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq, hspec.2.2.1] at hgn; linarith
      · linarith [hspec.2.2.2.2.1 (eta γ t) heta_pos.le hlt]
  have hzero : y1Deriv γ t = 0 ↔ HFun γ t = 0 := by
    rw [hy1d_eq, mul_eq_zero, or_iff_right hpref_pos.ne', sub_eq_zero, hH_eq,
        Real.log_eq_zero]
    constructor
    · intro heq
      right; left
      have hgz : gFun γ t (eta γ t) = 0 := by rw [heq]; exact hspec.2.2.1
      unfold gFun at hgz
      exact (div_eq_one_iff_eq hpsi_pos.ne').mpr (by linarith)
    · intro hor
      have hrat1 : eta γ t / psi γ t (eta γ t) = 1 := by
        have hpos_r : 0 < eta γ t / psi γ t (eta γ t) := div_pos heta_pos hpsi_pos
        rcases hor with h0 | h1 | hm1
        · linarith
        · exact h1
        · linarith
      have hgz : gFun γ t (eta γ t) = 0 := by
        unfold gFun
        have := (div_eq_one_iff_eq hpsi_pos.ne').mp hrat1
        linarith
      exact hspec.2.2.2.2.2.2 (eta γ t) heta_pos heta_lt hgz
  have hneg : y1Deriv γ t < 0 ↔ HFun γ t < 0 := by
    constructor
    · intro h
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
      · linarith [hzero.mpr heq.symm]
      · linarith [hpos.mpr hgt]
    · intro h
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
      · linarith [hzero.mp heq.symm]
      · linarith [hpos.mp hgt]
  exact ⟨hpos, hzero, hneg⟩

/-- Boundary limit `lim_{t ↓ 1/√γ} H_γ(t) = 0` for `γ > 1`. -/
theorem tendsto_HFun_tGel {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (HFun γ) (𝓝[>] (tGel γ)) (𝓝 0) := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos : 0 < tGel γ := tGel_pos hγ_pos
  have hsq_gt1 : 1 < Real.sqrt γ := by
    have : Real.sqrt 1 < Real.sqrt γ := Real.sqrt_lt_sqrt zero_le_one hγ
    simpa using this
  have hγt_eq : γ * tGel γ = Real.sqrt γ := by
    unfold tGel; rw [mul_one_div, div_eq_iff (by linarith : Real.sqrt γ ≠ 0), Real.mul_self_sqrt hγ_pos.le]
  have hγt_sub_pos : 0 < γ * tGel γ - 1 := by linarith
  have ht_lt1 : tGel γ < 1 := by
    unfold tGel; rw [div_lt_one (by linarith)]; exact hsq_gt1
  have ht_id : Tendsto (fun t : ℝ => t) (𝓝[>] (tGel γ)) (𝓝 (tGel γ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg_tend : Tendsto (fun t => (1 - t) / (t * (γ * t - 1))) (𝓝[>] (tGel γ)) (𝓝 1) := by
    have hnum : Tendsto (fun t => 1 - t) (𝓝[>] (tGel γ)) (𝓝 (1 - tGel γ)) :=
      tendsto_const_nhds.sub ht_id
    have hden : Tendsto (fun t => t * (γ * t - 1)) (𝓝[>] (tGel γ))
        (𝓝 (tGel γ * (γ * tGel γ - 1))) :=
      ht_id.mul ((tendsto_const_nhds.mul ht_id).sub tendsto_const_nhds)
    have hval : (1 - tGel γ) / (tGel γ * (γ * tGel γ - 1)) = 1 := by
      have hsq : γ * tGel γ ^ 2 = 1 := by
        unfold tGel; rw [div_pow, one_pow, Real.sq_sqrt hγ_pos.le]; field_simp [hγ_pos.ne']
      have hne : tGel γ * (γ * tGel γ - 1) ≠ 0 := by positivity
      rw [div_eq_one_iff_eq hne]
      linarith
    have hdiv := hnum.div hden (by positivity)
    rwa [hval] at hdiv
  have hlog_tend : Tendsto (fun t => Real.log ((1 - t) / (t * (γ * t - 1)))) (𝓝[>] (tGel γ)) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp harg_tend
    simpa [Function.comp_def] using this
  have hx_tend : Tendsto (fun t => xFun γ t) (𝓝[>] (tGel γ)) (𝓝 0) := by
    have hnum : Tendsto (fun t => γ * t ^ 2 - 1) (𝓝[>] (tGel γ)) (𝓝 0) := by
      have hsq : γ * tGel γ ^ 2 - 1 = 0 := by
        unfold tGel; rw [div_pow, one_pow, Real.sq_sqrt hγ_pos.le]; field_simp [hγ_pos.ne']; ring
      have h := ((tendsto_const_nhds (x := γ)).mul (ht_id.pow 2)).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [hsq] at h
    have hden : Tendsto (fun t => γ * t - 1) (𝓝[>] (tGel γ)) (𝓝 (γ * tGel γ - 1)) :=
      (tendsto_const_nhds.mul ht_id).sub tendsto_const_nhds
    have hdiv : Tendsto (fun t => (γ * t ^ 2 - 1) / (γ * t - 1)) (𝓝[>] (tGel γ)) (𝓝 0) := by
      have h := hnum.div hden hγt_sub_pos.ne'
      rwa [zero_div] at h
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt1 := gamma_mul_t_gt_one hγ ht
    exact (xFun_eq_div (by linarith)).symm
  have hexp_tend : Tendsto (fun t => γ * t * (1 - Real.exp (-xFun γ t))) (𝓝[>] (tGel γ)) (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 - Real.exp (-xFun γ t)) (𝓝[>] (tGel γ)) (𝓝 0) := by
      have he : Tendsto (fun t => Real.exp (-xFun γ t)) (𝓝[>] (tGel γ)) (𝓝 1) := by
        have hneg : Tendsto (fun t => -xFun γ t) (𝓝[>] (tGel γ)) (𝓝 0) := by
          simpa using hx_tend.neg
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he
    simpa using (tendsto_const_nhds.mul ht_id).mul h1
  unfold HFun
  simpa using hlog_tend.add hexp_tend

/-- Boundary limit `lim_{t ↑ 1} H_γ(t) = -∞` for `γ > 1`. -/
theorem tendsto_HFun_one {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (HFun γ) (𝓝[<] (1 : ℝ)) atBot := by
  have hγ_pos : 0 < γ := by linarith
  have hsq_gt1 : 1 < Real.sqrt γ := by
    have : Real.sqrt 1 < Real.sqrt γ := Real.sqrt_lt_sqrt zero_le_one hγ
    simpa using this
  have htGel_lt1 : tGel γ < 1 := by
    unfold tGel; rw [div_lt_one (by linarith)]; exact hsq_gt1
  have ht_id : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg_tend : Tendsto (fun t => (1 - t) / (t * (γ * t - 1))) (𝓝[<] (1 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hnum : Tendsto (fun t => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_id
      have hden : Tendsto (fun t => t * (γ * t - 1)) (𝓝[<] (1 : ℝ)) (𝓝 (γ - 1)) := by
        simpa using ht_id.mul ((tendsto_const_nhds.mul ht_id).sub (tendsto_const_nhds (x := (1 : ℝ))))
      have hdiv := hnum.div hden (by linarith)
      rwa [zero_div] at hdiv
    · have hmem : Ioo (tGel γ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT htGel_lt1
      filter_upwards [hmem] with t ht
      have ht_pos := ((gt_tGel_iff hγ_pos).mp ht.1).1
      have hγt_gt1 := gamma_mul_t_gt_one hγ ht.1
      exact ne_of_gt (div_pos (by linarith [ht.2]) (mul_pos ht_pos (by linarith)))
  have hlog_bot : Tendsto (fun t => Real.log ((1 - t) / (t * (γ * t - 1)))) (𝓝[<] (1 : ℝ)) atBot :=
    Real.tendsto_log_nhdsNE_zero.comp harg_tend
  rw [tendsto_atBot] at hlog_bot ⊢
  intro M
  have hmem : Ioo (tGel γ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT htGel_lt1
  filter_upwards [hlog_bot (M - γ), hmem] with t hlog ht
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht.1).1
  have hexp_pos : 0 < Real.exp (-xFun γ t) := Real.exp_pos _
  have hsec : γ * t * (1 - Real.exp (-xFun γ t)) ≤ γ := by
    have h1 : 1 - Real.exp (-xFun γ t) ≤ 1 := by linarith
    have h2 : γ * t ≤ γ := by nlinarith [ht.2]
    nlinarith [mul_pos hγ_pos ht_pos]
  unfold HFun
  linarith

/-- Strict positivity of the prefactor in `H_γ'(t) = HPrefactor γ t * PFun γ t` on `(1/√γ, 1)`. -/
theorem HPrefactor_pos {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1) :
    0 < HPrefactor γ t := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht1).1
  have hγt_gt1 : 1 < γ * t := gamma_mul_t_gt_one hγ ht1
  have ⟨_, _, hx_pos⟩ := eta_bounds hγ ht1 ht2
  have hnum : 0 < 1 - (1 - xFun γ t) * Real.exp (-xFun γ t) := by
    have hexp_gt : 1 + xFun γ t < Real.exp (xFun γ t) := by
      linarith [Real.add_one_lt_exp hx_pos.ne']
    have hexp_pos : 0 < Real.exp (xFun γ t) := Real.exp_pos _
    have hmul : (1 - xFun γ t) * Real.exp (-xFun γ t) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one hexp_pos]
      linarith
    linarith
  have hden : 0 < t * (1 - t) * (γ * t - 1) := by
    have h1mt : 0 < 1 - t := by linarith
    have hγtm1 : 0 < γ * t - 1 := by linarith
    positivity
  exact div_pos hnum hden

/-- **Exact Derivative Factorization (7)**: On `(1/√γ, 1)` for `γ > 1`,
`H_γ'(t) = ((1 - (1 - x_γ(t)) * exp(-x_γ(t))) / (t (1 - t) (γ t - 1))) * P_γ(t)`. -/
theorem hasDerivAt_HFun {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1) :
    HasDerivAt (HFun γ) (HPrefactor γ t * PFun γ t) t := by
  have hγ_pos : 0 < γ := by linarith
  have ht_pos := ((gt_tGel_iff hγ_pos).mp ht1).1
  have hγt_gt1 : 1 < γ * t := gamma_mul_t_gt_one hγ ht1
  have h1mt : 1 - t ≠ 0 := by linarith
  have hγtm1 : γ * t - 1 ≠ 0 := by linarith
  have hden_ne : t * (γ * t - 1) ≠ 0 := mul_ne_zero ht_pos.ne' hγtm1
  -- Derivative of (1 - t) / (t * (γ * t - 1)) and its log.
  have hd_1mt : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have hd_γtm1 : HasDerivAt (fun s => γ * s - 1) γ t := by
    simpa using ((hasDerivAt_id t).const_mul γ).sub_const 1
  have hd_den : HasDerivAt (fun s => s * (γ * s - 1)) (2 * γ * t - 1) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hid.fun_mul hd_γtm1 using 1
    ring
  have hd_frac : HasDerivAt (fun s => (1 - s) / (s * (γ * s - 1)))
      (((-1) * (t * (γ * t - 1)) - (1 - t) * (2 * γ * t - 1)) / (t * (γ * t - 1)) ^ 2) t :=
    hd_1mt.fun_div hd_den hden_ne
  have hfrac_ne : (1 - t) / (t * (γ * t - 1)) ≠ 0 := div_ne_zero h1mt hden_ne
  have hd_log : HasDerivAt (fun s => Real.log ((1 - s) / (s * (γ * s - 1))))
      ((γ * t ^ 2 - 2 * γ * t + 1) / (t * (1 - t) * (γ * t - 1))) t := by
    convert hd_frac.log hfrac_ne using 1
    field_simp [ht_pos.ne', h1mt, hγtm1]
    ring
  -- Derivative of eta and xFun.
  have hd_eta : HasDerivAt (fun s => eta γ s) (-(γ - 1) / (γ * t - 1) ^ 2) t := by
    unfold eta
    convert hd_1mt.fun_div hd_γtm1 hγtm1 using 1
    ring
  have hd_x : HasDerivAt (fun s => xFun γ s)
      ((γ ^ 2 * t ^ 2 - 2 * γ * t + γ) / (γ * t - 1) ^ 2) t := by
    unfold xFun
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hid.fun_sub hd_eta using 1
    field_simp [hγtm1]
    ring
  -- Derivative of γ * t * (1 - exp(-xFun γ t)).
  have hd_negx : HasDerivAt (fun s => -xFun γ s)
      (-((γ ^ 2 * t ^ 2 - 2 * γ * t + γ) / (γ * t - 1) ^ 2)) t := hd_x.neg
  have hd_1mexp : HasDerivAt (fun s => 1 - Real.exp (-xFun γ s))
      (Real.exp (-xFun γ t) * ((γ ^ 2 * t ^ 2 - 2 * γ * t + γ) / (γ * t - 1) ^ 2)) t := by
    have := (hd_negx.exp).const_sub 1
    convert this using 1
    ring
  have hd_γt : HasDerivAt (fun s => γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  have hd_sec := hd_γt.fun_mul hd_1mexp
  have htot := hd_log.fun_add hd_sec
  have hfun_eq : (fun s => Real.log ((1 - s) / (s * (γ * s - 1))) +
      γ * s * (1 - Real.exp (-xFun γ s))) = HFun γ := rfl
  rw [hfun_eq] at htot
  convert htot using 1
  have h1mx : 1 - xFun γ t = γ * t * (1 - t) / (γ * t - 1) := by
    rw [xFun_eq_div hγtm1]; field_simp [hγtm1]; ring
  unfold HPrefactor PFun
  rw [h1mx]
  field_simp [ht_pos.ne', h1mt, hγtm1]
  ring

end BipartiteStep3

section BipartiteStep4

/-! ### Step 4: 1-Variable Reduction `HParam(u)`, Critical Threshold `γ_c`, and Three-Regime Phase Diagram -/

/-- Exact derivative formula for `HParam(u)`. -/
noncomputable def HParamDeriv (u : ℝ) : ℝ :=
  ((u - 4) * (u - 1) / ((u - 2) ^ 2 * (u ^ 2 - 3 * u + 1))) *
    ((u - 2) ^ 2 - (u ^ 2 - 3 * u + 1) * Real.exp (-((u - 3) / (u - 2))))

lemma quad_pos {u : ℝ} (hu : 3 ≤ u) : 0 < u ^ 2 - 3 * u + 1 := by
  nlinarith

lemma gammaParam_three : gammaParam 3 = 9 := by
  unfold gammaParam; norm_num

lemma gammaParam_four : gammaParam 4 = 32 / 5 := by
  unfold gammaParam; norm_num

lemma gammaParam_five : gammaParam 5 = 75 / 11 := by
  unfold gammaParam; norm_num

lemma gammaParam_ge_32_div_5 {u : ℝ} (hu : 3 ≤ u) : 32 / 5 ≤ gammaParam u := by
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu
  unfold gammaParam
  rw [div_le_div_iff₀ (by norm_num) hq]
  have hfac : 5 * (u ^ 2 * (u - 2)) - 32 * (u ^ 2 - 3 * u + 1) = (u - 4) ^ 2 * (5 * u - 2) := by
    ring
  have hnn : 0 ≤ (u - 4) ^ 2 * (5 * u - 2) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma gammaParam_gt_self {u : ℝ} (hu : 3 ≤ u) : u < gammaParam u := by
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu
  unfold gammaParam
  rw [lt_div_iff₀ hq]
  nlinarith

lemma hasDerivAt_gammaParam {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt gammaParam (u * (u - 4) * (u - 1) ^ 2 / (u ^ 2 - 3 * u + 1) ^ 2) u := by
  have hq : u ^ 2 - 3 * u + 1 ≠ 0 := (quad_pos hu).ne'
  have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have hnum : HasDerivAt (fun x => x ^ 2 * (x - 2)) (3 * u ^ 2 - 4 * u) u := by
    convert (hid.fun_pow 2).fun_mul (hid.sub_const 2) using 1
    ring
  have hden : HasDerivAt (fun x => x ^ 2 - 3 * x + 1) (2 * u - 3) u := by
    have h3 : HasDerivAt (fun x => 3 * x) 3 u := by simpa using hid.const_mul 3
    convert ((hid.fun_pow 2).fun_sub h3).add_const 1 using 1
    ring
  unfold gammaParam
  convert hnum.fun_div hden hq using 1
  ring

lemma gammaParam_strictAntiOn : StrictAntiOn gammaParam (Icc 3 4) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 3 4) ?_ ?_
  · intro u hu
    exact (hasDerivAt_gammaParam hu.1).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_gammaParam hu.1.le).deriv]
    have hq2 : 0 < (u ^ 2 - 3 * u + 1) ^ 2 := sq_pos_of_pos (quad_pos hu.1.le)
    have hnum : u * (u - 4) * (u - 1) ^ 2 < 0 := by
      have hu0 : 0 < u := by linarith [hu.1]
      have hu4 : u - 4 < 0 := by linarith [hu.2]
      have hu1 : 0 < (u - 1) ^ 2 := sq_pos_of_pos (by linarith [hu.1])
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu0 hu4) hu1
    exact div_neg_of_neg_of_pos hnum hq2

lemma gammaParam_strictMonoOn : StrictMonoOn gammaParam (Ici 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4) ?_ ?_
  · intro u hu
    rw [mem_Ici] at hu
    have hu3 : 3 ≤ u := by linarith
    exact (hasDerivAt_gammaParam hu3).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hu3 : 3 ≤ u := by linarith
    rw [(hasDerivAt_gammaParam hu3).deriv]
    have hq2 : 0 < (u ^ 2 - 3 * u + 1) ^ 2 := sq_pos_of_pos (quad_pos hu3)
    have hnum : 0 < u * (u - 4) * (u - 1) ^ 2 := by
      have hu0 : 0 < u := by linarith
      have hu4 : 0 < u - 4 := by linarith
      have hu1 : 0 < (u - 1) ^ 2 := sq_pos_of_pos (by linarith)
      positivity
    exact div_pos hnum hq2

lemma tParam_bounds {u : ℝ} (hu : 3 < u) :
    tGel (gammaParam u) < tParam u ∧ tParam u < 1 ∧ gammaParam u * tParam u = u := by
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu.le
  have hu0 : 0 < u := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hγ_pos : 0 < gammaParam u := by unfold gammaParam; positivity
  have ht_pos : 0 < tParam u := by unfold tParam; positivity
  have hprod : gammaParam u * tParam u = u := by
    unfold gammaParam tParam
    field_simp [hq.ne', hu0.ne', hu2.ne']
  have ht_lt1 : tParam u < 1 := by
    unfold tParam
    rw [div_lt_one (mul_pos hu0 hu2)]
    nlinarith
  have hgt_tgel : tGel (gammaParam u) < tParam u := by
    rw [gt_tGel_iff hγ_pos]
    refine ⟨ht_pos, ?_⟩
    have hsq : gammaParam u * tParam u ^ 2 = u * tParam u := by
      calc gammaParam u * tParam u ^ 2 = (gammaParam u * tParam u) * tParam u := by ring
        _ = u * tParam u := by rw [hprod]
    rw [hsq]
    unfold tParam
    have hsimpl : u * ((u ^ 2 - 3 * u + 1) / (u * (u - 2))) = (u ^ 2 - 3 * u + 1) / (u - 2) := by
      field_simp [hu0.ne', hu2.ne']
    rw [hsimpl, one_lt_div hu2]
    nlinarith
  exact ⟨hgt_tgel, ht_lt1, hprod⟩

lemma hasDerivAt_tParam {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt tParam ((u ^ 2 - 2 * u + 2) / (u ^ 2 * (u - 2) ^ 2)) u := by
  have hu0 : u ≠ 0 := by linarith
  have hu2 : u - 2 ≠ 0 := by linarith
  have hden_ne : u * (u - 2) ≠ 0 := mul_ne_zero hu0 hu2
  have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have hnum : HasDerivAt (fun x => x ^ 2 - 3 * x + 1) (2 * u - 3) u := by
    have h3 : HasDerivAt (fun x => 3 * x) 3 u := by simpa using hid.const_mul 3
    convert ((hid.pow 2).fun_sub h3).add_const 1 using 1
    ring
  have hden : HasDerivAt (fun x => x * (x - 2)) (2 * u - 2) u := by
    convert hid.fun_mul (hid.sub_const 2) using 1
    ring
  unfold tParam
  convert hnum.fun_div hden hden_ne using 1
  field_simp [hu0, hu2]
  ring

lemma tParam_strictMonoOn : StrictMonoOn tParam (Ici 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) ?_ ?_
  · intro u hu
    exact (hasDerivAt_tParam hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hasDerivAt_tParam hu.le).deriv]
    have hnum : 0 < u ^ 2 - 2 * u + 2 := by nlinarith
    have hden : 0 < u ^ 2 * (u - 2) ^ 2 := mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
    exact div_pos hnum hden

lemma PFun_at_param {u : ℝ} (hu : 3 ≤ u) :
    PFun (gammaParam u) (tParam u) = 0 := by
  have hq : u ^ 2 - 3 * u + 1 ≠ 0 := (quad_pos hu).ne'
  have hu0 : u ≠ 0 := by linarith
  have hu2 : u - 2 ≠ 0 := by linarith
  unfold PFun gammaParam tParam
  field_simp [hq, hu0, hu2]
  ring

lemma HFun_at_param {u : ℝ} (hu : 3 < u) :
    HFun (gammaParam u) (tParam u) = HParam u := by
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu.le
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hprod : gammaParam u * tParam u = u := (tParam_bounds hu).2.2
  have hlog_arg : (1 - tParam u) / (tParam u * (gammaParam u * tParam u - 1)) =
      (u ^ 2 - 3 * u + 1)⁻¹ := by
    rw [hprod]
    unfold tParam
    field_simp [hq.ne', hu0.ne', hu1.ne', hu2.ne']
    ring
  have hx_eq : xFun (gammaParam u) (tParam u) = (u - 3) / (u - 2) := by
    rw [xFun_eq_div (by rw [hprod]; linarith)]
    have hsq : gammaParam u * tParam u ^ 2 = u * tParam u := by
      calc gammaParam u * tParam u ^ 2 = (gammaParam u * tParam u) * tParam u := by ring
        _ = u * tParam u := by rw [hprod]
    rw [hsq, hprod]
    unfold tParam
    field_simp [hu0.ne', hu1.ne', hu2.ne']
    ring
  unfold HFun HParam
  rw [hlog_arg, Real.log_inv, hprod, hx_eq]
  ring

lemma HParam_three : HParam 3 = 0 := by
  unfold HParam
  norm_num

/-- Exact derivative formula for `HParam(u)` on `[3, ∞)`. -/
theorem hasDerivAt_HParam {u : ℝ} (hu : 3 ≤ u) :
    HasDerivAt HParam (HParamDeriv u) u := by
  have hq : u ^ 2 - 3 * u + 1 ≠ 0 := (quad_pos hu).ne'
  have hu2 : u - 2 ≠ 0 := by linarith
  have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have hd_w : HasDerivAt (fun x => (x - 3) / (x - 2)) (1 / (u - 2) ^ 2) u := by
    convert (hid.sub_const 3).fun_div (hid.sub_const 2) hu2 using 1
    ring
  have hd_exp : HasDerivAt (fun x => 1 - Real.exp (-((x - 3) / (x - 2))))
      (Real.exp (-((u - 3) / (u - 2))) * (1 / (u - 2) ^ 2)) u := by
    have := ((hd_w.fun_neg).exp).const_sub 1
    convert this using 1
    ring
  have hd_first : HasDerivAt (fun x => x * (1 - Real.exp (-((x - 3) / (x - 2)))))
      ((1 - Real.exp (-((u - 3) / (u - 2)))) +
        u * (Real.exp (-((u - 3) / (u - 2))) * (1 / (u - 2) ^ 2))) u := by
    convert hid.fun_mul hd_exp using 1
    ring
  have hd_quad : HasDerivAt (fun x => x ^ 2 - 3 * x + 1) (2 * u - 3) u := by
    have h3 : HasDerivAt (fun x => 3 * x) 3 u := by simpa using hid.const_mul 3
    convert ((hid.pow 2).fun_sub h3).add_const 1 using 1
    ring
  have hd_log : HasDerivAt (fun x => Real.log (x ^ 2 - 3 * x + 1))
      ((2 * u - 3) / (u ^ 2 - 3 * u + 1)) u :=
    hd_quad.log hq
  unfold HParam HParamDeriv
  convert hd_first.fun_sub hd_log using 1
  field_simp [hu2, hq]
  ring

lemma HParam_bracket_pos {u : ℝ} (hu : 3 < u) :
    0 < (u - 2) ^ 2 - (u ^ 2 - 3 * u + 1) * Real.exp (-((u - 3) / (u - 2))) := by
  have hu2 : 0 < u - 2 := by linarith
  set w : ℝ := (u - 3) / (u - 2)
  have hw_pos : 0 < w := div_pos (by linarith) hu2
  have hexp_gt : 1 + w < Real.exp w := by linarith [Real.add_one_lt_exp hw_pos.ne']
  have hexp_pos : 0 < Real.exp w := Real.exp_pos w
  have hstep1 : (u - 2) ^ 2 * (1 + w) = (u ^ 2 - 3 * u + 1) + (u - 3) ^ 2 := by
    dsimp [w]
    field_simp [hu2.ne']
    ring
  have hstep2 : u ^ 2 - 3 * u + 1 < (u - 2) ^ 2 * Real.exp w := by
    have hmul : (u - 2) ^ 2 * (1 + w) < (u - 2) ^ 2 * Real.exp w :=
      mul_lt_mul_of_pos_left hexp_gt (sq_pos_of_pos hu2)
    have hsq : 0 < (u - 3) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hmul_inv : (u ^ 2 - 3 * u + 1) * Real.exp (-w) < (u - 2) ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos]
    exact hstep2
  linarith

theorem HParamDeriv_neg {u : ℝ} (hu1 : 3 < u) (hu2 : u < 4) : HParamDeriv u < 0 := by
  unfold HParamDeriv
  have hbr := HParam_bracket_pos hu1
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu1.le
  have hden : 0 < (u - 2) ^ 2 * (u ^ 2 - 3 * u + 1) := mul_pos (sq_pos_of_pos (by linarith)) hq
  have hnum : (u - 4) * (u - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) hbr

theorem HParamDeriv_pos {u : ℝ} (hu : 4 < u) : 0 < HParamDeriv u := by
  unfold HParamDeriv
  have hu3 : 3 < u := by linarith
  have hbr := HParam_bracket_pos hu3
  have hq : 0 < u ^ 2 - 3 * u + 1 := quad_pos hu3.le
  have hden : 0 < (u - 2) ^ 2 * (u ^ 2 - 3 * u + 1) := mul_pos (sq_pos_of_pos (by linarith)) hq
  have hnum : 0 < (u - 4) * (u - 1) := mul_pos (by linarith) (by linarith)
  exact mul_pos (div_pos hnum hden) hbr

theorem HParam_strictAntiOn_3_4 : StrictAntiOn HParam (Icc 3 4) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 3 4) ?_ ?_
  · intro u hu
    exact (hasDerivAt_HParam hu.1).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_HParam hu.1.le).deriv]
    exact HParamDeriv_neg hu.1 hu.2

theorem HParam_strictMonoOn_4_inf : StrictMonoOn HParam (Ici 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4) ?_ ?_
  · intro u hu
    exact (hasDerivAt_HParam (le_trans (by norm_num) hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hasDerivAt_HParam (by linarith)).deriv]
    exact HParamDeriv_pos hu

theorem HParam_neg_on_Ioc_3_4 {u : ℝ} (hu1 : 3 < u) (hu2 : u ≤ 4) : HParam u < 0 := by
  rw [← HParam_three]
  exact HParam_strictAntiOn_3_4 (left_mem_Icc.mpr (by norm_num)) ⟨hu1.le, hu2⟩ hu1

theorem HParam_four_neg : HParam 4 < 0 :=
  HParam_neg_on_Ioc_3_4 (by norm_num) le_rfl

/-- Rigorous pure-kernel positivity proof `HParam 5 = 5 (1 - exp(-2/3)) - log 11 > 0`
via degree-4 Taylor lower bounds on `exp(2/3)` and `exp(2/5)^6 = exp(12/5)`. -/
theorem HParam_five_pos : 0 < HParam 5 := by
  have hexp_23 : (473 / 243 : ℝ) ≤ Real.exp (2 / 3 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (2 / 3 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    exact h
  have hexp_neg23 : Real.exp (-(2 / 3 : ℝ)) ≤ 243 / 473 := by
    rw [Real.exp_neg]
    have h1 : (Real.exp (2 / 3 : ℝ))⁻¹ ≤ (473 / 243 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_23
    norm_num at h1
    exact h1
  have hfirst : (12 / 5 : ℝ) < 5 * (1 - Real.exp (-(2 / 3 : ℝ))) := by linarith
  have hexp_25 : (2797 / 1875 : ℝ) ≤ Real.exp (2 / 5 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    exact h
  have hpow6 : (11 : ℝ) < Real.exp (12 / 5 : ℝ) := by
    have h1 : (2797 / 1875 : ℝ) ^ 6 ≤ (Real.exp (2 / 5 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hexp_25 6
    have h2 : (Real.exp (2 / 5 : ℝ)) ^ 6 = Real.exp (12 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : (11 : ℝ) < (2797 / 1875 : ℝ) ^ 6 := by norm_num
    linarith
  have hlog11 : Real.log 11 < 12 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hpow6
  have h5_eq : HParam 5 = 5 * (1 - Real.exp (-(2 / 3 : ℝ))) - Real.log 11 := by
    unfold HParam; norm_num
  linarith

/-- Existence and uniqueness of the critical root `u_c ∈ (4, 5)` of `HParam(u) = 0`. -/
theorem exists_unique_uCrit :
    ∃ u : ℝ, 4 < u ∧ u < 5 ∧ HParam u = 0 ∧ ∀ v, 4 ≤ v → HParam v = 0 → v = u := by
  have hcont : ContinuousOn HParam (Icc 4 5) := fun u hu =>
    (hasDerivAt_HParam (le_trans (by norm_num) hu.1)).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (HParam 4) (HParam 5) := ⟨HParam_four_neg.le, HParam_five_pos.le⟩
  rcases intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5) hcont hmem with ⟨u, ⟨hu4, hu5⟩, hu0⟩
  have hu_gt4 : 4 < u := lt_of_le_of_ne hu4 (by rintro rfl; linarith [HParam_four_neg])
  have hu_lt5 : u < 5 := lt_of_le_of_ne hu5 (by rintro rfl; linarith [HParam_five_pos])
  refine ⟨u, hu_gt4, hu_lt5, hu0, fun v hv4 hv0 => ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · linarith [HParam_strictMonoOn_4_inf hv4 hu4 hlt]
  · rfl
  · linarith [HParam_strictMonoOn_4_inf hu4 hv4 hgt]

theorem uCrit_spec :
    4 < uCrit ∧ uCrit < 5 ∧ HParam uCrit = 0 ∧ ∀ v, 4 ≤ v → HParam v = 0 → v = uCrit := by
  rcases exists_unique_uCrit with ⟨u₀, hu₀⟩
  have heps := Classical.epsilon_spec
    (p := fun u : ℝ => 4 < u ∧ u < 5 ∧ HParam u = 0) ⟨u₀, hu₀.1, hu₀.2.1, hu₀.2.2.1⟩
  have heq : uCrit = u₀ := hu₀.2.2.2 _ heps.1.le heps.2.2
  rw [heq]
  exact hu₀

/-- **Rigorous Critical Ratio Enclosure**: `32/5 < γ_c < 75/11 < 9`. -/
theorem gammaCrit_bounds :
    (32 / 5 : ℝ) < gammaCrit ∧ gammaCrit < 75 / 11 ∧ gammaCrit < 9 := by
  have ⟨h4, h5, _, _⟩ := uCrit_spec
  have hlow : (32 / 5 : ℝ) < gammaCrit := by
    rw [← gammaParam_four]
    exact gammaParam_strictMonoOn self_mem_Ici h4.le h4
  have hhigh : gammaCrit < 75 / 11 := by
    rw [← gammaParam_five]
    exact gammaParam_strictMonoOn h4.le (by norm_num) h5
  exact ⟨hlow, hhigh, by linarith⟩

theorem tCrit_bounds : tGel gammaCrit < tCrit ∧ tCrit < 1 :=
  let h := tParam_bounds (by linarith [uCrit_spec.1])
  ⟨h.1, h.2.1⟩

/-! ### Master Sign Identities for `P_γ(t)` and Monotonicity Glue Lemmas -/

/-- For any `γ > 1` and `t ∈ (1/√γ, 1)` with `γ t ≤ 3`, `P_γ(t) < 0` strictly. -/
lemma PFun_neg_of_gamma_t_le_three {γ t : ℝ} (hγ : 1 < γ) (ht1 : tGel γ < t) (ht2 : t < 1)
    (hu : γ * t ≤ 3) : PFun γ t < 0 := by
  have hγ_pos : 0 < γ := by linarith
  have ⟨ht_pos, hγt2⟩ := (gt_tGel_iff hγ_pos).mp ht1
  set u : ℝ := γ * t
  have hu1 : 1 < u := gamma_mul_t_gt_one hγ ht1
  have hP_lin : PFun γ t = t * (2 * u - u ^ 2) + (u ^ 2 - 3 * u + 1) := by
    unfold PFun; dsimp [u]; ring
  rw [hP_lin]
  rcases le_or_gt u 2 with hu2 | hu2
  · have hcoeff : 0 ≤ 2 * u - u ^ 2 := by nlinarith
    have hmul : t * (2 * u - u ^ 2) ≤ 1 * (2 * u - u ^ 2) :=
      mul_le_mul_of_nonneg_right ht2.le hcoeff
    linarith
  · have hcoeff : 2 * u - u ^ 2 < 0 := by nlinarith
    have hut : 1 < u * t := by dsimp [u]; linarith
    have ht_gt : 1 / u < t := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hmul : t * (2 * u - u ^ 2) < (1 / u) * (2 * u - u ^ 2) :=
      mul_lt_mul_of_neg_right ht_gt hcoeff
    have hval : (1 / u) * (2 * u - u ^ 2) + (u ^ 2 - 3 * u + 1) = (u - 1) * (u - 3) := by
      field_simp [(by linarith : u ≠ 0)]; ring
    have hnp : (u - 1) * (u - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- Master algebraic factorization: for `γ > 0` and `u = γ t > 3`,
`P_γ(t) = ((u^2 - 3 u + 1) / γ) * (γ - γ(u))`. -/
lemma PFun_eq_factor {γ t : ℝ} (hγ : 0 < γ) (hu : 3 < γ * t) :
    PFun γ t = ((γ * t) ^ 2 - 3 * (γ * t) + 1) / γ * (γ - gammaParam (γ * t)) := by
  have hq : (γ * t) ^ 2 - 3 * (γ * t) + 1 ≠ 0 := (quad_pos hu.le).ne'
  unfold PFun gammaParam
  field_simp [hγ.ne', hq]
  ring

lemma strictAntiOn_lt_of_tendsto_right {f : ℝ → ℝ} {a b L : ℝ}
    (hanti : StrictAntiOn f (Ioc a b)) (htend : Tendsto f (𝓝[>] a) (𝓝 L)) :
    ∀ x ∈ Ioc a b, f x < L := by
  intro x hx
  let m : ℝ := (a + x) / 2
  have hm_gt : a < m := by dsimp [m]; linarith [hx.1]
  have hm_lt : m < x := by dsimp [m]; linarith [hx.1]
  have hm_mem : m ∈ Ioc a b := ⟨hm_gt, le_trans hm_lt.le hx.2⟩
  have hfm_le : f m ≤ L := by
    refine ge_of_tendsto htend ?_
    have hmem : Ioo a m ∈ 𝓝[>] a := Ioo_mem_nhdsGT hm_gt
    filter_upwards [hmem] with z hz
    exact (hanti ⟨hz.1, le_trans hz.2.le hm_mem.2⟩ hm_mem hz.2).le
  exact lt_of_lt_of_le (hanti hm_mem hx hm_lt) hfm_le

lemma strictMonoOn_gt_of_tendsto_right {f : ℝ → ℝ} {a b L : ℝ}
    (hmono : StrictMonoOn f (Ioc a b)) (htend : Tendsto f (𝓝[>] a) (𝓝 L)) :
    ∀ x ∈ Ioc a b, L < f x := by
  intro x hx
  let m : ℝ := (a + x) / 2
  have hm_gt : a < m := by dsimp [m]; linarith [hx.1]
  have hm_lt : m < x := by dsimp [m]; linarith [hx.1]
  have hm_mem : m ∈ Ioc a b := ⟨hm_gt, le_trans hm_lt.le hx.2⟩
  have hL_le : L ≤ f m := by
    refine le_of_tendsto htend ?_
    have hmem : Ioo a m ∈ 𝓝[>] a := Ioo_mem_nhdsGT hm_gt
    filter_upwards [hmem] with z hz
    exact (hmono ⟨hz.1, le_trans hz.2.le hm_mem.2⟩ hm_mem hz.2).le
  exact lt_of_le_of_lt hL_le (hmono hm_mem hx hm_lt)

lemma strictAntiOn_Ioi_of_split {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (h1 : StrictAntiOn f (Ioc a c)) (h2 : StrictAntiOn f (Ici c)) :
    StrictAntiOn f (Ioi a) := by
  intro x hx y hy hxy
  rcases le_or_gt y c with hyc | hcy
  · exact h1 ⟨hx, le_trans hxy.le hyc⟩ ⟨hy, hyc⟩ hxy
  · rcases le_or_gt c x with hcx | hxc
    · exact h2 hcx (le_trans hcx hxy.le) hxy
    · exact lt_trans (h2 self_mem_Ici hcy.le hcy) (h1 ⟨hx, hxc.le⟩ ⟨hac, le_rfl⟩ hxc)

lemma strictAntiOn_Ioo_of_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h1 : StrictAntiOn f (Ioc a c)) (h2 : StrictAntiOn f (Ico c b)) :
    StrictAntiOn f (Ioo a b) := by
  intro x hx y hy hxy
  rcases le_or_gt y c with hyc | hcy
  · exact h1 ⟨hx.1, le_trans hxy.le hyc⟩ ⟨hy.1, hyc⟩ hxy
  · rcases le_or_gt c x with hcx | hxc
    · exact h2 ⟨hcx, hx.2⟩ ⟨le_trans hcx hxy.le, hy.2⟩ hxy
    · exact lt_trans (h2 ⟨le_rfl, hcb⟩ ⟨hcy.le, hy.2⟩ hcy) (h1 ⟨hx.1, hxc.le⟩ ⟨hac, le_rfl⟩ hxc)

lemma exists_lt_zero_of_tendsto_atBot {f : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (htend : Tendsto f (𝓝[<] (1 : ℝ)) atBot) :
    ∃ b : ℝ, a < b ∧ b < 1 ∧ f b < 0 := by
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), f t < 0 := htend.eventually (eventually_lt_atBot 0)
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo a 1 := Ioo_mem_nhdsLT ha
  rcases (h1.and h2).exists with ⟨b, hfb, hba, hb1⟩
  exact ⟨b, hba, hb1, hfb⟩

lemma exists_uPlus {γ : ℝ} (hγ : 32 / 5 < γ) :
    ∃ u : ℝ, 4 < u ∧ gammaParam u = γ ∧ ∀ v, 4 ≤ v → gammaParam v = γ → v = u := by
  set M : ℝ := max 5 γ
  have hM4 : (4 : ℝ) ≤ M := le_trans (by norm_num) (le_max_left 5 γ)
  have hγ_le_M : γ ≤ M := le_max_right 5 γ
  have hγM : γ < gammaParam M := lt_of_le_of_lt hγ_le_M (gammaParam_gt_self (by linarith))
  have hcont : ContinuousOn gammaParam (Icc 4 M) := fun u hu =>
    (hasDerivAt_gammaParam (le_trans (by norm_num) hu.1)).continuousAt.continuousWithinAt
  have hmem : γ ∈ Icc (gammaParam 4) (gammaParam M) := ⟨by rw [gammaParam_four]; exact hγ.le, hγM.le⟩
  rcases intermediate_value_Icc hM4 hcont hmem with ⟨u, ⟨hu4, _⟩, huγ⟩
  have hu_gt4 : 4 < u := lt_of_le_of_ne hu4 (by rintro rfl; rw [gammaParam_four] at huγ; linarith)
  refine ⟨u, hu_gt4, huγ, fun v hv4 hvγ => ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · linarith [gammaParam_strictMonoOn hv4 hu4 hlt]
  · rfl
  · linarith [gammaParam_strictMonoOn hu4 hv4 hgt]

lemma exists_uMinus {γ : ℝ} (hγ1 : 32 / 5 < γ) (hγ2 : γ < 9) :
    ∃ u : ℝ, 3 < u ∧ u < 4 ∧ gammaParam u = γ ∧ ∀ v, 3 ≤ v → v ≤ 4 → gammaParam v = γ → v = u := by
  have hcont : ContinuousOn gammaParam (Icc 3 4) := fun u hu =>
    (hasDerivAt_gammaParam hu.1).continuousAt.continuousWithinAt
  have hmem : γ ∈ Icc (gammaParam 4) (gammaParam 3) :=
    ⟨by rw [gammaParam_four]; exact hγ1.le, by rw [gammaParam_three]; exact hγ2.le⟩
  rcases intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4) hcont hmem with ⟨u, ⟨hu3, hu4⟩, huγ⟩
  have hu_gt3 : 3 < u := lt_of_le_of_ne hu3 (by rintro rfl; rw [gammaParam_three] at huγ; linarith)
  have hu_lt4 : u < 4 := lt_of_le_of_ne hu4 (by rintro rfl; rw [gammaParam_four] at huγ; linarith)
  refine ⟨u, hu_gt3, hu_lt4, huγ, fun v hv3 hv4 hvγ => ?_⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · linarith [gammaParam_strictAntiOn ⟨hv3, hv4⟩ ⟨hu3, hu4⟩ hlt]
  · rfl
  · linarith [gammaParam_strictAntiOn ⟨hu3, hu4⟩ ⟨hv3, hv4⟩ hgt]

/-- Helper: `H_γ(t) < 0` on `(1/√γ, 1)` whenever `1 < γ ≤ 32/5` (Case A). -/
lemma HFun_neg_caseA {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 32 / 5) :
    ∀ t, tGel γ < t → t < 1 → HFun γ t < 0 := by
  have hγ_pos : 0 < γ := by linarith
  have hP_le : ∀ t, tGel γ < t → t < 1 → PFun γ t ≤ 0 := by
    intro t ht1 ht2
    rcases le_or_gt (γ * t) 3 with hu | hu
    · exact (PFun_neg_of_gamma_t_le_three hγ1 ht1 ht2 hu).le
    · rw [PFun_eq_factor hγ_pos hu]
      have hq : 0 < (γ * t) ^ 2 - 3 * (γ * t) + 1 := quad_pos hu.le
      have hsub : γ - gammaParam (γ * t) ≤ 0 := by linarith [gammaParam_ge_32_div_5 hu.le]
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos hq hγ_pos).le hsub
  have hP_lt_ne : ∀ t, tGel γ < t → t < 1 → γ * t ≠ 4 → PFun γ t < 0 := by
    intro t ht1 ht2 hne4
    rcases le_or_gt (γ * t) 3 with hu | hu
    · exact PFun_neg_of_gamma_t_le_three hγ1 ht1 ht2 hu
    · rw [PFun_eq_factor hγ_pos hu]
      have hq : 0 < (γ * t) ^ 2 - 3 * (γ * t) + 1 := quad_pos hu.le
      have hgt : 32 / 5 < gammaParam (γ * t) := by
        rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
        · rw [← gammaParam_four]; exact gammaParam_strictAntiOn ⟨hu.le, hlt4.le⟩ (right_mem_Icc.mpr (by norm_num)) hlt4
        · rw [← gammaParam_four]; exact gammaParam_strictMonoOn self_mem_Ici hgt4.le hgt4
      exact mul_neg_of_pos_of_neg (div_pos hq hγ_pos) (by linarith)
  have hH_anti : StrictAntiOn (HFun γ) (Ioo (tGel γ) 1) := by
    rcases lt_or_eq_of_le hγ2 with hlt | rfl
    · refine strictAntiOn_of_deriv_neg (convex_Ioo (tGel γ) 1) ?_ ?_
      · intro t ht; exact (hasDerivAt_HFun hγ1 ht.1 ht.2).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        rw [(hasDerivAt_HFun hγ1 ht.1 ht.2).deriv]
        have hP_neg : PFun γ t < 0 := by
          rcases le_or_gt (γ * t) 3 with hu | hu
          · exact PFun_neg_of_gamma_t_le_three hγ1 ht.1 ht.2 hu
          · rw [PFun_eq_factor hγ_pos hu]
            exact mul_neg_of_pos_of_neg (div_pos (quad_pos hu.le) hγ_pos)
              (by linarith [gammaParam_ge_32_div_5 hu.le])
        exact mul_neg_of_pos_of_neg (HPrefactor_pos hγ1 ht.1 ht.2) hP_neg
    · -- At γ = 32/5, split at the single point t = 5/8 (where γ * t = 4).
      have h58_gt : tGel (32 / 5) < (5 / 8 : ℝ) := by
        rw [gt_tGel_iff (by norm_num)]; norm_num
      have h58_lt : (5 / 8 : ℝ) < 1 := by norm_num
      have hleft : StrictAntiOn (HFun (32 / 5)) (Ioc (tGel (32 / 5)) (5 / 8)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
        · intro t ht
          exact (hasDerivAt_HFun (by norm_num) ht.1 (lt_of_le_of_lt ht.2 h58_lt)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          have ht2 : t < 1 := lt_trans ht.2 h58_lt
          rw [(hasDerivAt_HFun (by norm_num) ht.1 ht2).deriv]
          exact mul_neg_of_pos_of_neg (HPrefactor_pos (by norm_num) ht.1 ht2)
            (hP_lt_ne t ht.1 ht2 (by linarith [ht.2]))
      have hright : StrictAntiOn (HFun (32 / 5)) (Ico (5 / 8) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
        · intro t ht
          exact (hasDerivAt_HFun (by norm_num) (lt_of_lt_of_le h58_gt ht.1) ht.2).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          have ht1 : tGel (32 / 5) < t := lt_trans h58_gt ht.1
          rw [(hasDerivAt_HFun (by norm_num) ht1 ht.2).deriv]
          exact mul_neg_of_pos_of_neg (HPrefactor_pos (by norm_num) ht1 ht.2)
            (hP_lt_ne t ht1 ht.2 (by linarith [ht.1]))
      exact strictAntiOn_Ioo_of_split h58_gt h58_lt hleft hright
  intro t ht1 ht2
  have hanti_ioc : StrictAntiOn (HFun γ) (Ioc (tGel γ) t) :=
    hH_anti.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht2⟩
  exact strictAntiOn_lt_of_tendsto_right hanti_ioc (tendsto_HFun_tGel hγ1) t ⟨ht1, le_rfl⟩

/-- Case B structural characterization (`32/5 < γ < 9`): exact two critical points `tMinus < tPlus`
of `H_γ` in `(1/√γ, 1)` corresponding to `uMinus ∈ (3, 4)` and `uPlus ∈ (4, ∞)`, with
`H_γ` strictly decreasing on `(1/√γ, tMinus]`, strictly increasing on `[tMinus, tPlus]`,
and strictly decreasing on `[tPlus, 1)`, and `H_γ(tMinus) < 0`, `H_γ(tPlus) = HParam(uPlus)`. -/
lemma HFun_caseB_structure {γ : ℝ} (hγ1 : 32 / 5 < γ) (hγ2 : γ < 9) :
    ∃ uMinus uPlus tMinus tPlus : ℝ,
      3 < uMinus ∧ uMinus < 4 ∧ 4 < uPlus ∧
      gammaParam uMinus = γ ∧ gammaParam uPlus = γ ∧
      tMinus = tParam uMinus ∧ tPlus = tParam uPlus ∧
      tGel γ < tMinus ∧ tMinus < tPlus ∧ tPlus < 1 ∧
      HFun γ tMinus < 0 ∧ HFun γ tPlus = HParam uPlus ∧
      StrictAntiOn (HFun γ) (Ioc (tGel γ) tMinus) ∧
      StrictMonoOn (HFun γ) (Icc tMinus tPlus) ∧
      StrictAntiOn (HFun γ) (Ico tPlus 1) := by
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  rcases exists_uMinus hγ1 hγ2 with ⟨uM, huM3, huM4, hγM, _⟩
  rcases exists_uPlus hγ1 with ⟨uP, huP4, hγP, _⟩
  set tM : ℝ := tParam uM
  set tP : ℝ := tParam uP
  have htM_b := tParam_bounds huM3
  have htP_b := tParam_bounds (by linarith : 3 < uP)
  rw [hγM] at htM_b
  rw [hγP] at htP_b
  have htM_lt_tP : tM < tP := tParam_strictMonoOn huM3.le (show 3 ≤ uP by linarith) (lt_trans huM4 huP4)
  have hHM_eq : HFun γ tM = HParam uM := by rw [← hγM]; exact HFun_at_param huM3
  have hHP_eq : HFun γ tP = HParam uP := by rw [← hγP]; exact HFun_at_param (by linarith)
  have hHM_neg : HFun γ tM < 0 := by rw [hHM_eq]; exact HParam_neg_on_Ioc_3_4 huM3 huM4.le
  -- Sign of PFun on each of the three intervals.
  have hP_left : ∀ t, tGel γ < t → t < tM → PFun γ t < 0 := by
    intro t ht1 ht2
    have hu_lt : γ * t < uM := by
      have := mul_lt_mul_of_pos_left ht2 hγ_pos
      linarith [htM_b.2.2]
    rcases le_or_gt (γ * t) 3 with hu3 | hu3
    · exact PFun_neg_of_gamma_t_le_three hγ_gt1 ht1 (lt_trans ht2 (lt_trans htM_lt_tP htP_b.2.1)) hu3
    · rw [PFun_eq_factor hγ_pos hu3]
      have hgt : γ < gammaParam (γ * t) :=
        lt_of_eq_of_lt hγM.symm
          (gammaParam_strictAntiOn ⟨hu3.le, le_trans hu_lt.le huM4.le⟩ ⟨huM3.le, huM4.le⟩ hu_lt)
      exact mul_neg_of_pos_of_neg (div_pos (quad_pos hu3.le) hγ_pos) (by linarith)
  have hP_mid : ∀ t, tM < t → t < tP → 0 < PFun γ t := by
    intro t ht1 ht2
    have hu_gt : uM < γ * t := by
      have := mul_lt_mul_of_pos_left ht1 hγ_pos
      linarith [htM_b.2.2]
    have hu_lt : γ * t < uP := by
      have := mul_lt_mul_of_pos_left ht2 hγ_pos
      linarith [htP_b.2.2]
    have hu3 : 3 < γ * t := lt_trans huM3 hu_gt
    rw [PFun_eq_factor hγ_pos hu3]
    have hlt : gammaParam (γ * t) < γ := by
      rcases le_or_gt (γ * t) 4 with hle4 | hgt4
      · exact lt_of_lt_of_eq
          (gammaParam_strictAntiOn ⟨huM3.le, huM4.le⟩ ⟨hu3.le, hle4⟩ hu_gt) hγM
      · exact lt_of_lt_of_eq
          (gammaParam_strictMonoOn hgt4.le huP4.le hu_lt) hγP
    exact mul_pos (div_pos (quad_pos hu3.le) hγ_pos) (by linarith)
  have hP_right : ∀ t, tP < t → t < 1 → PFun γ t < 0 := by
    intro t ht1 _
    have hu_gt : uP < γ * t := by
      have := mul_lt_mul_of_pos_left ht1 hγ_pos
      linarith [htP_b.2.2]
    have hu3 : 3 < γ * t := by linarith
    rw [PFun_eq_factor hγ_pos hu3]
    have hgt : γ < gammaParam (γ * t) :=
      lt_of_eq_of_lt hγP.symm
        (gammaParam_strictMonoOn huP4.le (show 4 ≤ γ * t by linarith) hu_gt)
    exact mul_neg_of_pos_of_neg (div_pos (quad_pos hu3.le) hγ_pos) (by linarith)
  have hanti1 : StrictAntiOn (HFun γ) (Ioc (tGel γ) tM) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_HFun hγ_gt1 ht.1 (lt_of_le_of_lt ht.2 (lt_trans htM_lt_tP htP_b.2.1))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have ht2 : t < 1 := lt_trans ht.2 (lt_trans htM_lt_tP htP_b.2.1)
      rw [(hasDerivAt_HFun hγ_gt1 ht.1 ht2).deriv]
      exact mul_neg_of_pos_of_neg (HPrefactor_pos hγ_gt1 ht.1 ht2) (hP_left t ht.1 ht.2)
  have hmono : StrictMonoOn (HFun γ) (Icc tM tP) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le htM_b.1 ht.1)
        (lt_of_le_of_lt ht.2 htP_b.2.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : tGel γ < t := lt_trans htM_b.1 ht.1
      have ht2 : t < 1 := lt_trans ht.2 htP_b.2.1
      rw [(hasDerivAt_HFun hγ_gt1 ht1 ht2).deriv]
      exact mul_pos (HPrefactor_pos hγ_gt1 ht1 ht2) (hP_mid t ht.1 ht.2)
  have hanti2 : StrictAntiOn (HFun γ) (Ico tP 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le htP_b.1 ht.1) ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : tGel γ < t := lt_trans htP_b.1 ht.1
      rw [(hasDerivAt_HFun hγ_gt1 ht1 ht.2).deriv]
      exact mul_neg_of_pos_of_neg (HPrefactor_pos hγ_gt1 ht1 ht.2) (hP_right t ht.1 ht.2)
  exact ⟨uM, uP, tM, tP, huM3, huM4, huP4, hγM, hγP, rfl, rfl,
    htM_b.1, htM_lt_tP, htP_b.2.1, hHM_neg, hHP_eq, hanti1, hmono, hanti2⟩

/-! ### Complete Three-Regime Monotonicity Dichotomy on `(1/√γ, ∞)` -/

/-- **Regime I (strict interior `1 ≤ γ < γ_c`)**: `y₁'(t) < 0` everywhere on `(1/√γ, ∞)`,
so `y₁` is strictly decreasing on `(1/√γ, ∞)`. -/
theorem theorem2_regime1_strict_lt {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ < gammaCrit) :
    (∀ t, tGel γ < t → y1Deriv γ t < 0) ∧
    StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  have hγ_pos : 0 < γ := by linarith
  have hderiv_neg : ∀ t, tGel γ < t → y1Deriv γ t < 0 := by
    intro t ht
    rcases le_or_gt 1 t with ht1 | ht1
    · exact y1Deriv_neg_of_one_le hγ1 ht ht1
    · have hγ_gt1 : 1 < γ := by
        by_contra hle
        have hγ_eq1 : γ = 1 := le_antisymm (le_of_not_gt hle) hγ1
        rw [hγ_eq1] at ht
        have : (1 : ℝ) < t := by simpa [tGel] using ht
        linarith
      rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht ht1).2.2]
      rcases le_or_gt γ (32 / 5) with hleA | hgtA
      · exact HFun_neg_caseA hγ_gt1 hleA t ht ht1
      · have hγ_lt9 : γ < 9 := lt_trans hγ2 gammaCrit_bounds.2.2
        rcases HFun_caseB_structure hgtA hγ_lt9 with
          ⟨_, uP, tM, tP, _, _, huP4, _, hγP, _, _, htM_gt, htM_lt_tP, htP_lt1,
            _, hHP_eq, hanti1, hmono, hanti2⟩
        have huP_lt : uP < uCrit := by
          by_contra hge
          have hle : uCrit ≤ uP := le_of_not_gt hge
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : γ = gammaCrit := by rw [← hγP, ← heq]; rfl
            linarith
          · have : gammaCrit < γ := by
              rw [← hγP]
              exact gammaParam_strictMonoOn uCrit_spec.1.le huP4.le hlt
            linarith
        have hHP_neg : HFun γ tP < 0 := by
          rw [hHP_eq, ← uCrit_spec.2.2.1]
          exact HParam_strictMonoOn_4_inf huP4.le uCrit_spec.1.le huP_lt
        rcases le_or_gt t tM with hleM | hgtM
        · exact strictAntiOn_lt_of_tendsto_right hanti1 (tendsto_HFun_tGel hγ_gt1) t ⟨ht, hleM⟩
        · rcases le_or_gt t tP with hleP | hgtP
          · exact lt_of_le_of_lt (hmono.monotoneOn ⟨hgtM.le, hleP⟩ ⟨htM_lt_tP.le, le_rfl⟩ hleP) hHP_neg
          · exact lt_trans (hanti2 ⟨le_rfl, htP_lt1⟩ ⟨hgtP.le, ht1⟩ hgtP) hHP_neg
  refine ⟨hderiv_neg, ?_⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioi (tGel γ)) ?_ ?_
  · intro t ht
    exact (hasDerivAt_y1 hγ_pos ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_y1 hγ_pos ht).deriv]
    exact hderiv_neg t ht

/-- **Regime I (critical boundary `γ = γ_c`)**: `y₁'(t_c) = 0`, `y₁'(t) < 0` for every
`t ∈ (1/√γ_c, ∞) \ {t_c}`, and `y₁` is strictly decreasing on `(1/√γ_c, ∞)`. -/
theorem theorem2_regime1_critical :
    y1Deriv gammaCrit tCrit = 0 ∧
    (∀ t, tGel gammaCrit < t → t ≠ tCrit → y1Deriv gammaCrit t < 0) ∧
    StrictAntiOn (fun t => y1 gammaCrit t) (Ioi (tGel gammaCrit)) := by
  have hγ_bounds := gammaCrit_bounds
  have hγ_gt1 : 1 < gammaCrit := by linarith [hγ_bounds.1]
  have hγ_pos : 0 < gammaCrit := by linarith
  have htCrit_b := tCrit_bounds
  rcases HFun_caseB_structure hγ_bounds.1 hγ_bounds.2.2 with
    ⟨_, uP, tM, tP, _, _, huP4, _, hγP, _, htP_eq, htM_gt, htM_lt_tP, htP_lt1,
      _, hHP_eq, hanti1, hmono, hanti2⟩
  have huP_eq : uP = uCrit := by
    rcases lt_trichotomy uP uCrit with hlt | heq | hgt
    · have : gammaCrit < gammaCrit := by
        conv_lhs => rw [← hγP]
        exact gammaParam_strictMonoOn huP4.le uCrit_spec.1.le hlt
      linarith
    · exact heq
    · have : gammaCrit < gammaCrit := by
        conv_rhs => rw [← hγP]
        exact gammaParam_strictMonoOn uCrit_spec.1.le huP4.le hgt
      linarith
  have htP_eq_crit : tP = tCrit := by rw [htP_eq, huP_eq]; rfl
  have hHP_zero : HFun gammaCrit tCrit = 0 := by
    rw [← htP_eq_crit, hHP_eq, huP_eq]; exact uCrit_spec.2.2.1
  have hy1d_zero : y1Deriv gammaCrit tCrit = 0 :=
    (y1Deriv_sign_iff_HFun hγ_gt1 htCrit_b.1 htCrit_b.2).2.1.mpr hHP_zero
  have hy1d_neg : ∀ t, tGel gammaCrit < t → t ≠ tCrit → y1Deriv gammaCrit t < 0 := by
    intro t ht hne
    rcases le_or_gt 1 t with ht1 | ht1
    · exact y1Deriv_neg_of_one_le (by linarith) ht ht1
    · rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht ht1).2.2]
      rcases le_or_gt t tM with hleM | hgtM
      · exact strictAntiOn_lt_of_tendsto_right hanti1 (tendsto_HFun_tGel hγ_gt1) t ⟨ht, hleM⟩
      · rcases lt_or_gt_of_ne hne with hltC | hgtC
        · rw [← hHP_zero, ← htP_eq_crit]
          exact hmono ⟨hgtM.le, by rw [htP_eq_crit]; exact hltC.le⟩ ⟨htM_lt_tP.le, le_rfl⟩
            (by rw [htP_eq_crit]; exact hltC)
        · rw [← hHP_zero, ← htP_eq_crit]
          exact hanti2 ⟨le_rfl, htP_lt1⟩ ⟨by rw [htP_eq_crit]; exact hgtC.le, ht1⟩
            (by rw [htP_eq_crit]; exact hgtC)
  have hleft : StrictAntiOn (fun t => y1 gammaCrit t) (Ioc (tGel gammaCrit) tCrit) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_y1 hγ_pos ht.1).deriv]
      exact hy1d_neg t ht.1 (ne_of_lt ht.2)
  have hright : StrictAntiOn (fun t => y1 gammaCrit t) (Ici tCrit) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos (lt_of_lt_of_le htCrit_b.1 ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_y1 hγ_pos (lt_trans htCrit_b.1 ht)).deriv]
      exact hy1d_neg t (lt_trans htCrit_b.1 ht) (ne_of_gt ht)
  exact ⟨hy1d_zero, hy1d_neg, strictAntiOn_Ioi_of_split htCrit_b.1 hleft hright⟩

/-- **Regime I (complete `1 ≤ γ ≤ γ_c`)**: `y₁(t)` is strictly decreasing on `(1/√γ, ∞)`. -/
theorem theorem2_regime1 {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ gammaCrit) :
    StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  rcases lt_or_eq_of_le hγ2 with hlt | rfl
  · exact (theorem2_regime1_strict_lt hγ1 hlt).2
  · exact theorem2_regime1_critical.2.2

/-- **Regime II (`γ_c < γ < 9`)**: `y₁'(t)` has exact signs `-, +, -` with exactly two zeros
`1/√γ < tMin < tMax < 1`; `y₁` is strictly decreasing on `(1/√γ, tMin]`, strictly increasing
on `[tMin, tMax]`, strictly decreasing on `[tMax, ∞)`, and hence NOT decreasing on `(1/√γ, ∞)`. -/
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
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  have hγ_32 : 32 / 5 < γ := lt_trans gammaCrit_bounds.1 hγ1
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  rcases HFun_caseB_structure hγ_32 hγ2 with
    ⟨_, uP, tM, tP, _, _, huP4, _, hγP, _, _, htM_gt, htM_lt_tP, htP_lt1,
      hHM_neg, hHP_eq, hanti1, hmono, hanti2⟩
  have huP_gt : uCrit < uP := by
    by_contra hle
    have hle' : uP ≤ uCrit := le_of_not_gt hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · have : γ = gammaCrit := by rw [← hγP, heq]; rfl
      linarith
    · have : γ < gammaCrit := by
        rw [← hγP]
        exact gammaParam_strictMonoOn huP4.le uCrit_spec.1.le hlt
      linarith
  have hHP_pos : 0 < HFun γ tP := by
    rw [hHP_eq, ← uCrit_spec.2.2.1]
    exact HParam_strictMonoOn_4_inf uCrit_spec.1.le huP4.le huP_gt
  -- Find tMin ∈ (tM, tP) via IVT on [tM, tP].
  have hcont_mid : ContinuousOn (HFun γ) (Icc tM tP) := fun t ht =>
    (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le htM_gt ht.1)
      (lt_of_le_of_lt ht.2 htP_lt1)).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc htM_lt_tP.le hcont_mid ⟨hHM_neg.le, hHP_pos.le⟩ with
    ⟨tMin, ⟨htMin_ge, htMin_le⟩, hH_tMin⟩
  have htMin_gt_M : tM < tMin := lt_of_le_of_ne htMin_ge (by rintro rfl; linarith)
  have htMin_lt_P : tMin < tP := lt_of_le_of_ne htMin_le (by rintro rfl; linarith)
  -- Find tMax ∈ (tP, 1) via IVT on [tP, b] where H_γ(b) < 0.
  rcases exists_lt_zero_of_tendsto_atBot htP_lt1 (tendsto_HFun_one hγ_gt1) with
    ⟨b, htP_lt_b, hb_lt1, hHb_neg⟩
  have hcont_right : ContinuousOn (HFun γ) (Icc tP b) := fun t ht =>
    (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le (lt_trans htM_gt htM_lt_tP) ht.1)
      (lt_of_le_of_lt ht.2 hb_lt1)).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc' htP_lt_b.le hcont_right ⟨hHb_neg.le, hHP_pos.le⟩ with
    ⟨tMax, ⟨htMax_ge, htMax_le⟩, hH_tMax⟩
  have htMax_gt_P : tP < tMax := lt_of_le_of_ne htMax_ge (by rintro rfl; linarith)
  have htMax_lt1 : tMax < 1 := lt_of_le_of_lt htMax_le hb_lt1
  have htMin_gt_gel : tGel γ < tMin := lt_trans htM_gt htMin_gt_M
  have htMin_lt_tMax : tMin < tMax := lt_trans htMin_lt_P htMax_gt_P
  -- Exact sign pattern of y1Deriv γ on (tGel γ, ∞).
  have hneg1 : ∀ t, tGel γ < t → t < tMin → y1Deriv γ t < 0 := by
    intro t ht1 ht2
    have ht_lt1 : t < 1 := lt_trans ht2 (lt_trans htMin_lt_tMax htMax_lt1)
    rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht1 ht_lt1).2.2]
    rcases le_or_gt t tM with hleM | hgtM
    · exact strictAntiOn_lt_of_tendsto_right hanti1 (tendsto_HFun_tGel hγ_gt1) t ⟨ht1, hleM⟩
    · rw [← hH_tMin]
      exact hmono ⟨hgtM.le, le_trans ht2.le htMin_lt_P.le⟩ ⟨htMin_gt_M.le, htMin_lt_P.le⟩ ht2
  have hzMin : y1Deriv γ tMin = 0 :=
    (y1Deriv_sign_iff_HFun hγ_gt1 htMin_gt_gel (lt_trans htMin_lt_tMax htMax_lt1)).2.1.mpr hH_tMin
  have hpos : ∀ t, tMin < t → t < tMax → 0 < y1Deriv γ t := by
    intro t ht1 ht2
    have ht_gt : tGel γ < t := lt_trans htMin_gt_gel ht1
    have ht_lt1 : t < 1 := lt_trans ht2 htMax_lt1
    rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht_gt ht_lt1).1]
    rcases le_or_gt t tP with hleP | hgtP
    · rw [← hH_tMin]
      exact hmono ⟨htMin_gt_M.le, htMin_lt_P.le⟩ ⟨le_trans htMin_gt_M.le ht1.le, hleP⟩ ht1
    · rw [← hH_tMax]
      exact hanti2 ⟨hgtP.le, ht_lt1⟩ ⟨htMax_gt_P.le, htMax_lt1⟩ ht2
  have hzMax : y1Deriv γ tMax = 0 :=
    (y1Deriv_sign_iff_HFun hγ_gt1 (lt_trans htMin_gt_gel htMin_lt_tMax) htMax_lt1).2.1.mpr hH_tMax
  have hneg2 : ∀ t, tMax < t → y1Deriv γ t < 0 := by
    intro t ht1
    have ht_gt : tGel γ < t := lt_trans (lt_trans htMin_gt_gel htMin_lt_tMax) ht1
    rcases le_or_gt 1 t with hge1 | hlt1
    · exact y1Deriv_neg_of_one_le (by linarith) ht_gt hge1
    · rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht_gt hlt1).2.2, ← hH_tMax]
      exact hanti2 ⟨htMax_gt_P.le, htMax_lt1⟩ ⟨le_trans htMax_gt_P.le ht1.le, hlt1⟩ ht1
  -- Monotonicity on each of the three pieces.
  have hpiece1 : StrictAntiOn (fun t => y1 γ t) (Ioc (tGel γ) tMin) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_y1 hγ_pos ht.1).deriv]
      exact hneg1 t ht.1 ht.2
  have hpiece2 : StrictMonoOn (fun t => y1 γ t) (Icc tMin tMax) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos (lt_of_lt_of_le htMin_gt_gel ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_y1 hγ_pos (lt_trans htMin_gt_gel ht.1)).deriv]
      exact hpos t ht.1 ht.2
  have hpiece3 : StrictAntiOn (fun t => y1 γ t) (Ici tMax) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_y1 hγ_pos (lt_of_lt_of_le (lt_trans htMin_gt_gel htMin_lt_tMax) ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_y1 hγ_pos (lt_trans (lt_trans htMin_gt_gel htMin_lt_tMax) ht)).deriv]
      exact hneg2 t ht
  have hnot_anti : ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
    intro hanti
    have hle : y1 γ tMax ≤ y1 γ tMin :=
      hanti htMin_gt_gel (lt_trans htMin_gt_gel htMin_lt_tMax) htMin_lt_tMax.le
    have hlt : y1 γ tMin < y1 γ tMax :=
      hpiece2 (left_mem_Icc.mpr htMin_lt_tMax.le) (right_mem_Icc.mpr htMin_lt_tMax.le) htMin_lt_tMax
    linarith
  exact ⟨tMin, tMax, htMin_gt_gel, htMin_lt_tMax, htMax_lt1,
    hneg1, hzMin, hpos, hzMax, hneg2, hpiece1, hpiece2, hpiece3, hnot_anti⟩

/-- **Regime III (`γ ≥ 9`)**: `y₁'(t)` has exact signs `+, -` with a unique zero `tMax ∈ (1/√γ, 1)`;
`y₁` is strictly increasing on `(1/√γ, tMax]`, strictly decreasing on `[tMax, ∞)` (so `tMax` is
the unique strict global maximum on `(1/√γ, ∞)`), and hence NOT decreasing on `(1/√γ, ∞)`. -/
theorem theorem2_regime3 {γ : ℝ} (hγ : 9 ≤ γ) :
    ∃ tMax : ℝ,
      tGel γ < tMax ∧ tMax < 1 ∧
      (∀ t, tGel γ < t → t < tMax → 0 < y1Deriv γ t) ∧
      y1Deriv γ tMax = 0 ∧
      (∀ t, tMax < t → y1Deriv γ t < 0) ∧
      StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) ∧
      StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  have hγ_32 : 32 / 5 < γ := by linarith
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  rcases exists_uPlus hγ_32 with ⟨uP, huP4, hγP, _⟩
  have huP_gt5 : 5 < uP := by
    by_contra hle
    have hle' : uP ≤ 5 := le_of_not_gt hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · rw [heq, gammaParam_five] at hγP; linarith
    · have : γ < 75 / 11 := by
        rw [← hγP, ← gammaParam_five]
        exact gammaParam_strictMonoOn huP4.le (by norm_num) hlt
      linarith
  set tP : ℝ := tParam uP
  have htP_b := tParam_bounds (by linarith : 3 < uP)
  rw [hγP] at htP_b
  have hHP_pos : 0 < HFun γ tP := by
    have h1 : HFun γ tP = HParam uP := by rw [← hγP]; exact HFun_at_param (by linarith)
    rw [h1]
    exact lt_trans HParam_five_pos (HParam_strictMonoOn_4_inf (by norm_num) huP4.le huP_gt5)
  -- For every t > tGel γ, γ * t > √γ ≥ 3!
  have hγt_gt3 : ∀ t, tGel γ < t → 3 < γ * t := by
    intro t ht
    have hsq : 3 ≤ Real.sqrt γ := by
      have : Real.sqrt (3 ^ 2) ≤ Real.sqrt γ := Real.sqrt_le_sqrt (by linarith)
      simpa using this
    have hmul : γ * tGel γ < γ * t := mul_lt_mul_of_pos_left ht hγ_pos
    have hsimp : γ * tGel γ = Real.sqrt γ := by
      unfold tGel
      rw [mul_one_div, div_eq_iff (by linarith : Real.sqrt γ ≠ 0), Real.mul_self_sqrt hγ_pos.le]
    linarith
  -- Sign of PFun on (tGel γ, tP) is + and on (tP, 1) is -.
  have hP_left : ∀ t, tGel γ < t → t < tP → 0 < PFun γ t := by
    intro t ht1 ht2
    have hu3 : 3 < γ * t := hγt_gt3 t ht1
    have hu_lt : γ * t < uP := by
      have := mul_lt_mul_of_pos_left ht2 hγ_pos
      linarith [htP_b.2.2]
    rw [PFun_eq_factor hγ_pos hu3]
    have hlt : gammaParam (γ * t) < γ := by
      rcases le_or_gt (γ * t) 4 with hle4 | hgt4
      · have : gammaParam (γ * t) < gammaParam 3 :=
          gammaParam_strictAntiOn (left_mem_Icc.mpr (by norm_num)) ⟨hu3.le, hle4⟩ hu3
        rw [gammaParam_three] at this
        linarith
      · exact lt_of_lt_of_eq (gammaParam_strictMonoOn hgt4.le huP4.le hu_lt) hγP
    exact mul_pos (div_pos (quad_pos hu3.le) hγ_pos) (by linarith)
  have hP_right : ∀ t, tP < t → t < 1 → PFun γ t < 0 := by
    intro t ht1 _
    have hu_gt : uP < γ * t := by
      have := mul_lt_mul_of_pos_left ht1 hγ_pos
      linarith [htP_b.2.2]
    have hu3 : 3 < γ * t := by linarith
    rw [PFun_eq_factor hγ_pos hu3]
    have hgt : γ < gammaParam (γ * t) :=
      lt_of_eq_of_lt hγP.symm (gammaParam_strictMonoOn huP4.le (show 4 ≤ γ * t by linarith) hu_gt)
    exact mul_neg_of_pos_of_neg (div_pos (quad_pos hu3.le) hγ_pos) (by linarith)
  have hmono : StrictMonoOn (HFun γ) (Ioc (tGel γ) tP) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_HFun hγ_gt1 ht.1 (lt_of_le_of_lt ht.2 htP_b.2.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have ht2 : t < 1 := lt_trans ht.2 htP_b.2.1
      rw [(hasDerivAt_HFun hγ_gt1 ht.1 ht2).deriv]
      exact mul_pos (HPrefactor_pos hγ_gt1 ht.1 ht2) (hP_left t ht.1 ht.2)
  have hanti : StrictAntiOn (HFun γ) (Ico tP 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le htP_b.1 ht.1) ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : tGel γ < t := lt_trans htP_b.1 ht.1
      rw [(hasDerivAt_HFun hγ_gt1 ht1 ht.2).deriv]
      exact mul_neg_of_pos_of_neg (HPrefactor_pos hγ_gt1 ht1 ht.2) (hP_right t ht.1 ht.2)
  -- Find unique tMax ∈ (tP, 1) with HFun γ tMax = 0.
  rcases exists_lt_zero_of_tendsto_atBot htP_b.2.1 (tendsto_HFun_one hγ_gt1) with
    ⟨b, htP_lt_b, hb_lt1, hHb_neg⟩
  have hcont_right : ContinuousOn (HFun γ) (Icc tP b) := fun t ht =>
    (hasDerivAt_HFun hγ_gt1 (lt_of_lt_of_le htP_b.1 ht.1)
      (lt_of_le_of_lt ht.2 hb_lt1)).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc' htP_lt_b.le hcont_right ⟨hHb_neg.le, hHP_pos.le⟩ with
    ⟨tMax, ⟨htMax_ge, htMax_le⟩, hH_tMax⟩
  have htMax_gt_P : tP < tMax := lt_of_le_of_ne htMax_ge (by rintro rfl; linarith)
  have htMax_gt_gel : tGel γ < tMax := lt_trans htP_b.1 htMax_gt_P
  have htMax_lt1 : tMax < 1 := lt_of_le_of_lt htMax_le hb_lt1
  have hpos : ∀ t, tGel γ < t → t < tMax → 0 < y1Deriv γ t := by
    intro t ht1 ht2
    have ht_lt1 : t < 1 := lt_trans ht2 htMax_lt1
    rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht1 ht_lt1).1]
    rcases le_or_gt t tP with hleP | hgtP
    · exact strictMonoOn_gt_of_tendsto_right hmono (tendsto_HFun_tGel hγ_gt1) t ⟨ht1, hleP⟩
    · rw [← hH_tMax]
      exact hanti ⟨hgtP.le, ht_lt1⟩ ⟨htMax_gt_P.le, htMax_lt1⟩ ht2
  have hzMax : y1Deriv γ tMax = 0 :=
    (y1Deriv_sign_iff_HFun hγ_gt1 htMax_gt_gel htMax_lt1).2.1.mpr hH_tMax
  have hneg : ∀ t, tMax < t → y1Deriv γ t < 0 := by
    intro t ht1
    have ht_gt : tGel γ < t := lt_trans htMax_gt_gel ht1
    rcases le_or_gt 1 t with hge1 | hlt1
    · exact y1Deriv_neg_of_one_le (by linarith) ht_gt hge1
    · rw [(y1Deriv_sign_iff_HFun hγ_gt1 ht_gt hlt1).2.2, ← hH_tMax]
      exact hanti ⟨htMax_gt_P.le, htMax_lt1⟩ ⟨le_trans htMax_gt_P.le ht1.le, hlt1⟩ ht1
  have hpiece1 : StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_y1 hγ_pos ht.1).deriv]
      exact hpos t ht.1 ht.2
  have hpiece2 : StrictAntiOn (fun t => y1 γ t) (Ici tMax) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
    · intro t ht; exact (hasDerivAt_y1 hγ_pos (lt_of_lt_of_le htMax_gt_gel ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_y1 hγ_pos (lt_trans htMax_gt_gel ht)).deriv]
      exact hneg t ht
  have hnot_anti : ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
    intro hanti_y
    let m : ℝ := (tGel γ + tMax) / 2
    have hm_gt : tGel γ < m := by dsimp [m]; linarith
    have hm_lt : m < tMax := by dsimp [m]; linarith
    have hle : y1 γ tMax ≤ y1 γ m := hanti_y hm_gt htMax_gt_gel hm_lt.le
    have hlt : y1 γ m < y1 γ tMax := hpiece1 ⟨hm_gt, hm_lt.le⟩ ⟨htMax_gt_gel, le_rfl⟩ hm_lt
    linarith
  exact ⟨tMax, htMax_gt_gel, htMax_lt1, hpos, hzMax, hneg, hpiece1, hpiece2, hnot_anti⟩

/-- **Theorem 2 (Complete Bipartite Three-Regime Post-Gelation Phase Diagram)**:
Bundles all main conclusions of Theorem 2 in `stage3/THEOREM_AND_PROOF.md`:
1. Strict spectral bound `y₁(t) y₂(t) < 1` and strict decrease of `y₂(t)` on `(1/√γ, ∞)` for all `γ ≥ 1`.
2. Exact right-derivative limits at gelation `t ↓ 1/√γ`.
3. Critical threshold `γ_c ∈ (32/5, 75/11) ⊂ (6.4, 9)` via the unique root `u_c ∈ (4, 5)` of `HParam`.
4. Exact three-regime monotonicity dichotomy for `y₁(t)` on `(1/√γ, ∞)`:
   - Regime I (`1 ≤ γ ≤ γ_c`): strictly decreasing on `(1/√γ, ∞)`;
   - Regime II (`γ_c < γ < 9`): strictly decreasing–increasing–decreasing with two critical points;
   - Regime III (`γ ≥ 9`): strictly increasing–decreasing with a unique global maximum. -/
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
        ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) := by
  refine ⟨fun γ hγ t ht => y1_mul_y2_lt_one (by linarith) ht,
    fun γ hγ => y2_strictAntiOn hγ,
    fun γ hγ => tendsto_y1Deriv_y2Deriv_tGel hγ,
    gammaCrit_bounds,
    fun γ h1 h2 => theorem2_regime1 h1 h2,
    fun γ h1 h2 => ?_,
    fun γ h => ?_⟩
  · rcases theorem2_regime2 h1 h2 with
      ⟨tMin, tMax, h1', h2', h3', _, _, _, _, _, hp1, hp2, hp3, hnot⟩
    exact ⟨tMin, tMax, h1', h2', h3', hp1, hp2, hp3, hnot⟩
  · rcases theorem2_regime3 h with ⟨tMax, h1', h2', _, _, _, hp1, hp2, hnot⟩
    exact ⟨tMax, h1', h2', hp1, hp2, hnot⟩

end BipartiteStep4

end LambertEulerProof
