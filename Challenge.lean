-- CLAIM_SCOPE: PARTIAL_LEAF
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder

namespace RechtReAMGM

/-- Ordered distinct-index sum `∑_{σ : Fin m ↪ Fin n} ∏_{k < m} A_{σ(k)}`. -/
noncomputable def distinctWordSum (m : ℕ) {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ σ : Fin m ↪ Fin n, (List.ofFn fun k => A (σ k)).prod

/-- Real part of the Hermitian quadratic form `vᴴ M v` (equals `vᵀ M v` when `𝕜 = ℝ`). -/
noncomputable def qForm {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (M *ᵥ v))

/-- Theorem 1 (Complete Degree m = 4 for ALL n ≥ 4, real symmetric & complex Hermitian). -/
theorem recht_re_deg4_all_n {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 4 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      -(Nat.descFactorial n 4 : ℝ) * qForm 1 v ≤ qForm (distinctWordSum 4 A) v ∧
      qForm (distinctWordSum 4 A) v ≤ (Nat.descFactorial n 4 : ℝ) * qForm 1 v := by
  sorry

/-- Theorem 2a (Complete Two-Sided Degree m = 5 Bound for ALL n ≥ 6, real & complex). -/
theorem recht_re_deg5_all_n_ge_6 {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 6 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      -(Nat.descFactorial n 5 : ℝ) * qForm 1 v ≤ qForm (distinctWordSum 5 A) v ∧
      qForm (distinctWordSum 5 A) v ≤ (Nat.descFactorial n 5 : ℝ) * qForm 1 v := by
  sorry

/-- Theorem 2b (Complete Upper Degree m = 5 Bound for ALL n ≥ 5, including (5, 5)). -/
theorem recht_re_deg5_all_n_upper {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 5 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 5 A) v ≤ (Nat.descFactorial n 5 : ℝ) * qForm 1 v := by
  sorry

/-- Theorem 2c (Sharp Phase Transition n*(5) = 6: Real Symmetric 3×3 (5, 5) Counterexample). -/
theorem recht_re_deg5_n5_counterexample :
    ∃ (A : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm (distinctWordSum 5 A) v < -(Nat.descFactorial 5 5 : ℝ) * qForm 1 v := by
  sorry

/-- Theorem 3a (Degree m = 6 Lower Bound n*(6) ≥ 8: Real Symmetric 6×6 (7, 6) Counterexample). -/
theorem recht_re_deg6_n7_counterexample :
    ∃ (A : Fin 7 → Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((7 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm (distinctWordSum 6 A) v < -(Nat.descFactorial 7 6 : ℝ) * qForm 1 v := by
  sorry

/-- Theorem 3b (Degree m = 6 Upper Failure: Real Symmetric 6×6 (6, 6) Upper CE). -/
theorem recht_re_deg6_n6_upper_counterexample :
    ∃ (A : Fin 6 → Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - ∑ i, A i).PosSemidef ∧
      (Nat.descFactorial 6 6 : ℝ) * qForm 1 v < qForm (distinctWordSum 6 A) v := by
  sorry

/-- Upper inequality for ordered products of length six when `n ≥ 7`. -/
theorem recht_re_m6_upper {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 7 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 6 A) v ≤ (Nat.descFactorial n 6 : ℝ) * qForm 1 v := by
  sorry

/-- Degree-six lower bound for every family of size at least eight. -/
theorem recht_re_m6_lower {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 8 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      -(Nat.descFactorial n 6 : ℝ) * qForm 1 v ≤ qForm (distinctWordSum 6 A) v := by
  sorry

end RechtReAMGM
