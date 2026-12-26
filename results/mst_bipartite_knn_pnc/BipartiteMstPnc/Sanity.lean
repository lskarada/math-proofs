module

import BipartiteMstPnc.Defs
import BipartiteMstPnc.Proof
import Solution

@[expose] public section

/-!
# Sanity, Non-Vacuity, Concrete Instantiation, and Anti-Tautology Checks for `Challenge.lean`

Instantiates Theorems 1–4 of `Challenge.lean` (`namespace BipartiteMST`) on concrete parameter
regimes (`(m, n) = (2, 3), (3, 4)` and `n = 2, 3, 17, 100`) and verifies non-vacuity and
sharpness / anti-tautology thresholds:
- Non-emptiness of `BipState m n` for all `m, n ≥ 1`;
- Concrete instantiations of `theorem1`, `theorem1_balanced`, `theorem2`,
  `theorem3_percSum_bounds`, `theorem3_integral_and_bound`, `theorem4_adjacent_pnc`,
  `theorem4_disjoint_pnc_n2`, `theorem4_disjoint_pnc_ge17`, and `theorem4_pnc_ge17`;
- Anti-tautology check 1 (`V_pot_init_lt` tightness): at `n = 15`,
  `V_pot (initState 15 15) > 2 - 3 / 15 + 1 / 15^2` (`+23 / 4500`), confirming `n ≥ 16` is sharp;
- Anti-tautology check 2 (`lemma3_B_term_nonneg` tightness): at `(a, b) = (2, 1)` (`s = 3, d = 1`),
  the `B_term` summand equals `-17 / 7700 < 0` at `n = 7` and `139 / 61600 > 0` at `n = 8`,
  and an explicit valid state `witnessB7 : BipState 7 7` realizes `B_term witnessB7 = -17 / 7700 < 0`.
-/

open BipartiteMST BipartiteMSTProof
open scoped BigOperators

namespace BipartiteMSTSanity

/-! ## 1. Non-Vacuity of `BipState m n` -/

theorem sanity_bipState_nonempty (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty (BipState m n) :=
  ⟨initState m n hm hn⟩

/-! ## 2. Concrete Instantiations of Theorem 1 -/

theorem sanity_theorem1_2_3 :
    let S0 := initState 2 3 (by omega) (by omega)
    (2 : ℝ) ^ 2 * expectedPhiL S0 + (3 : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((2 : ℝ) + 3) ^ 2 * ((2 : ℝ) + 3 - 1) -
        2 * (2 : ℝ) * 3 * ((2 : ℝ) + 3) * expectedLength S0 -
        2 * expectedSkewedImb S0 := by
  simpa using theorem1 2 3 (by omega) (by omega)

theorem sanity_theorem1_3_4 :
    let S0 := initState 3 4 (by omega) (by omega)
    (3 : ℝ) ^ 2 * expectedPhiL S0 + (4 : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((3 : ℝ) + 4) ^ 2 * ((3 : ℝ) + 4 - 1) -
        2 * (3 : ℝ) * 4 * ((3 : ℝ) + 4) * expectedLength S0 -
        2 * expectedSkewedImb S0 := by
  simpa using theorem1 3 4 (by omega) (by omega)

theorem sanity_theorem1_balanced_concrete :
    (let S2 := initState 2 2 (by omega) (by omega)
     expectedPhi S2 = 8 * (2 * (2 : ℝ) - 1) - 4 * (2 : ℝ) * expectedLength S2 -
       2 * expectedBalImb S2) ∧
    (let S3 := initState 3 3 (by omega) (by omega)
     expectedPhi S3 = 8 * (2 * (3 : ℝ) - 1) - 4 * (3 : ℝ) * expectedLength S3 -
       2 * expectedBalImb S3) ∧
    (let S17 := initState 17 17 (by omega) (by omega)
     expectedPhi S17 = 8 * (2 * (17 : ℝ) - 1) - 4 * (17 : ℝ) * expectedLength S17 -
       2 * expectedBalImb S17) ∧
    (let S100 := initState 100 100 (by omega) (by omega)
     expectedPhi S100 = 8 * (2 * (100 : ℝ) - 1) - 4 * (100 : ℝ) * expectedLength S100 -
       2 * expectedBalImb S100) := by
  exact ⟨(theorem1_balanced 2 (by omega)).1,
    (theorem1_balanced 3 (by omega)).1,
    (theorem1_balanced 17 (by omega)).1,
    (theorem1_balanced 100 (by omega)).1⟩

/-! ## 3. Concrete Instantiations of Theorem 2 (`K_{2,n}` Strict p-NC) -/

theorem sanity_theorem2_n2 :
    let j0 : Fin 2 := ⟨0, by omega⟩
    let j1 : Fin 2 := ⟨1, by omega⟩
    let p0K := probK2n (fun ω : OmegaK2n 2 => inK2nMST ω true j0)
    let pRK := probK2n (fun ω : OmegaK2n 2 => inK2nMST ω true j0 ∧ inK2nMST ω false j0)
    let pLK := probK2n (fun ω : OmegaK2n 2 => inK2nMST ω true j0 ∧ inK2nMST ω true j1)
    let pDK := probK2n (fun ω : OmegaK2n 2 => inK2nMST ω true j0 ∧ inK2nMST ω false j1)
    p0K = 3 / 4 ∧ pRK = 1 / 2 ∧ pRK < p0K ^ 2 ∧
    pLK = 1 / 2 ∧ pLK < p0K ^ 2 ∧ pDK = 1 / 2 ∧ pDK < p0K ^ 2 := by
  have h := theorem2 2 (by omega)
  dsimp only at h ⊢
  refine ⟨?_, ?_, h.2.2.2.1, ?_, h.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.2⟩
  · rw [h.1]; norm_num
  · rw [h.2.1]; norm_num
  · rw [h.2.2.2.2.1]; norm_num
  · rw [h.2.2.2.2.2.2.2.1]; norm_num

theorem sanity_theorem2_n3_n17_n100 :
    (let j0 : Fin 3 := ⟨0, by omega⟩
     let j1 : Fin 3 := ⟨1, by omega⟩
     let p0K := probK2n (fun ω : OmegaK2n 3 => inK2nMST ω true j0)
     probK2n (fun ω : OmegaK2n 3 => inK2nMST ω true j0 ∧ inK2nMST ω false j0) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 3 => inK2nMST ω true j0 ∧ inK2nMST ω true j1) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 3 => inK2nMST ω true j0 ∧ inK2nMST ω false j1) < p0K ^ 2) ∧
    (let j0 : Fin 17 := ⟨0, by omega⟩
     let j1 : Fin 17 := ⟨1, by omega⟩
     let p0K := probK2n (fun ω : OmegaK2n 17 => inK2nMST ω true j0)
     probK2n (fun ω : OmegaK2n 17 => inK2nMST ω true j0 ∧ inK2nMST ω false j0) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 17 => inK2nMST ω true j0 ∧ inK2nMST ω true j1) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 17 => inK2nMST ω true j0 ∧ inK2nMST ω false j1) < p0K ^ 2) ∧
    (let j0 : Fin 100 := ⟨0, by omega⟩
     let j1 : Fin 100 := ⟨1, by omega⟩
     let p0K := probK2n (fun ω : OmegaK2n 100 => inK2nMST ω true j0)
     probK2n (fun ω : OmegaK2n 100 => inK2nMST ω true j0 ∧ inK2nMST ω false j0) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 100 => inK2nMST ω true j0 ∧ inK2nMST ω true j1) < p0K ^ 2 ∧
     probK2n (fun ω : OmegaK2n 100 => inK2nMST ω true j0 ∧ inK2nMST ω false j1) < p0K ^ 2) := by
  have h3 := theorem2 3 (by omega)
  have h17 := theorem2 17 (by omega)
  have h100 := theorem2 100 (by omega)
  dsimp only at h3 h17 h100 ⊢
  exact ⟨⟨h3.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩,
    ⟨h17.2.2.2.1, h17.2.2.2.2.2.2.1, h17.2.2.2.2.2.2.2.2.2⟩,
    ⟨h100.2.2.2.1, h100.2.2.2.2.2.2.1, h100.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## 4. Concrete Instantiations of Theorem 3 -/

theorem sanity_theorem3_concrete :
    (4 - 2 / (2 : ℝ) -
      2 * (2 : ℝ) * ((2 : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (2 : ℝ) - 2) * t)) = 7 / 3) ∧
    expectedBalImb (initState 2 2 (by omega) (by omega)) = 7 / 3 ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (3 : ℝ) - 2) * t)) = 1 / 20 ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (17 : ℝ) - 2) * t)) = 1 / 1056 ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (100 : ℝ) - 2) * t)) = 1 / 39402 := by
  have h2 := (theorem3_integral_and_bound 2 (by omega)).2
  have h3 := (theorem3_integral_and_bound 3 (by omega)).1
  have h17 := (theorem3_integral_and_bound 17 (by omega)).1
  have h100 := (theorem3_integral_and_bound 100 (by omega)).1
  refine ⟨?_, n2_exact_coalescent.2, ?_, ?_, ?_⟩
  · simpa using h2.trans theorem3_bound_n2
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]; rw [h3]; norm_num
  · rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num]; rw [h17]; norm_num
  · rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num]; rw [h100]; norm_num

theorem sanity_theorem3_percSum_n2 :
    0 < percSum (1 / 2 : ℝ) (initState 2 2 (by omega) (by omega)) := by
  have h := (theorem3_percSum_bounds (m := 2) (by omega) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (initState 2 2 (by omega) (by omega))).2.1
  exact h ⟨⟨0, by decide⟩, by decide⟩

/-! ## 5. Concrete Instantiations of Theorem 4 (`K_{n,n}` Strict p-NC) -/

theorem sanity_theorem4_adjacent_concrete :
    pAdj 2 < (p0 2 2) ^ 2 ∧
    pAdj 3 < (p0 3 3) ^ 2 ∧
    pAdj 17 < (p0 17 17) ^ 2 ∧
    pAdj 100 < (p0 100 100) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact theorem4_adjacent_pnc 2 (by omega)
  · generalize hn : (3 : ℕ) = m; exact theorem4_adjacent_pnc m (by omega)
  · generalize hn : (17 : ℕ) = m; exact theorem4_adjacent_pnc m (by omega)
  · generalize hn : (100 : ℕ) = m; exact theorem4_adjacent_pnc m (by omega)

theorem sanity_theorem4_disjoint_and_full_concrete :
    pDisj 2 < (p0 2 2) ^ 2 ∧
    pDisj 17 < (p0 17 17) ^ 2 ∧
    pDisj 100 < (p0 100 100) ^ 2 ∧
    (pAdj 17 < (p0 17 17) ^ 2 ∧ pDisj 17 < (p0 17 17) ^ 2) ∧
    (pAdj 100 < (p0 100 100) ^ 2 ∧ pDisj 100 < (p0 100 100) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact theorem4_disjoint_pnc_n2
  · generalize hn : (17 : ℕ) = m; exact theorem4_disjoint_pnc_ge17 m (by omega)
  · generalize hn : (100 : ℕ) = m; exact theorem4_disjoint_pnc_ge17 m (by omega)
  · exact theorem4_pnc_ge17 17 (by omega)
  · exact theorem4_pnc_ge17 100 (by omega)

/-! ## 6. Anti-Tautology & Tightness Checks -/

/-- Anti-tautology 1: `V_pot_init_lt` requires `n ≥ 16`; at `n = 15`,
`V_pot(initState 15 15) = 8143 / 4500 > 8120 / 4500 = 2 - 3 / 15 + 1 / 15^2`. -/
theorem sanity_V_pot_init_tight_n15 :
    V_pot (initState 15 15 (by omega) (by omega)) >
      2 - 3 / (15 : ℝ) + 1 / (15 : ℝ) ^ 2 := by
  rw [V_pot_init 15 (by omega)]
  norm_num

/-- Anti-tautology 2a: At `(a, b) = (2, 1)` (`s = 3, d = 1`), the `B_term` summand is
strictly negative at `n = 7` (`-17 / 7700 < 0`) and strictly positive at `n = 8` (`139 / 61600 > 0`),
showing the hypothesis `8 ≤ n` in `lemma3_B_term_nonneg` is sharp. -/
theorem sanity_B_term_summand_tight_n7_n8 :
    ((3 : ℝ) * (fFun 2 1 - fFun 3 2) +
      (1 / 2 : ℝ) * ((3 : ℝ) - 2) ^ 2 * (1 / ((3 : ℝ) + 2) - 1 / (2 * (7 : ℝ))) < 0) ∧
    (0 < (3 : ℝ) * (fFun 2 1 - fFun 3 2) +
      (1 / 2 : ℝ) * ((3 : ℝ) - 2) ^ 2 * (1 / ((3 : ℝ) + 2) - 1 / (2 * (8 : ℝ)))) := by
  unfold fFun gFun
  constructor <;> norm_num

/-- Explicit bipartite-valid `BipState 7 7` consisting of one `(2, 1)` component, one `(1, 1)`
component, four `(1, 0)` singletons, and five `(0, 1)` singletons. -/
private def witnessB7 : BipState 7 7 :=
  ⟨11, fun i => if i.1 = 0 then 2 else if i.1 < 6 then 1 else 0,
   ⟨fun i => if i.1 < 2 then 1 else if i.1 < 6 then 0 else 1,
    by omega,
    by decide,
    by decide,
    fun i => by have := i.2; dsimp only; split_ifs <;> omega,
    fun i h => by have := i.2; dsimp only at h ⊢; split_ifs at h ⊢ <;> omega⟩⟩

/-- Anti-tautology 2b: On the explicit valid state `witnessB7 : BipState 7 7`,
`B_term witnessB7 = -17 / 7700 < 0`, proving `lemma3_B_term_nonneg` genuinely fails for `n = 7`. -/
theorem sanity_B_term_state_negative_n7 : B_term witnessB7 < 0 := by
  let i0 : Fin witnessB7.k := ⟨0, show 0 < 11 by omega⟩
  let i1 : Fin witnessB7.k := ⟨1, show 1 < 11 by omega⟩
  have hS2 : S2 witnessB7 = {i1} := by
    apply Finset.ext; intro i
    rw [Finset.mem_singleton]
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; apply Fin.ext; dsimp [i1]; simp only [s, witnessB7, BipState.a_mk, BipState.b_mk] at h
      have := i.2; split_ifs at h <;> omega
    · rintro rfl; simp [s, witnessB7, i1]
  have hS3 : S3 witnessB7 = {i0} := by
    apply Finset.ext; intro i
    rw [Finset.mem_singleton]
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; apply Fin.ext; dsimp [i0]; simp only [s, witnessB7, BipState.a_mk, BipState.b_mk] at h
      have := i.2; split_ifs at h <;> omega
    · rintro rfl; simp [s, witnessB7, i0]
  have hN2 : N2 witnessB7 = 1 := by unfold N2; rw [hS2, Finset.card_singleton]
  unfold B_term
  rw [hN2, hS3, Finset.sum_singleton]
  have hs0 : s witnessB7 i0 = 3 := rfl
  have ha0 : witnessB7.a i0 = 2 := rfl
  have hb0 : witnessB7.b i0 = 1 := rfl
  rw [hs0, ha0, hb0]
  unfold fFun gFun
  norm_num

end BipartiteMSTSanity
