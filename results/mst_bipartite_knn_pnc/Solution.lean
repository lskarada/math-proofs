module

public import BipartiteMstPnc.Defs
import BipartiteMstPnc.Proof

@[expose] public section

open Real MeasureTheory Set
open scoped BigOperators

namespace BipartiteMST

theorem theorem1 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let hm1 : 1 ≤ m := Nat.le_of_succ_le hm
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState m n hm1 hn1
    (m : ℝ) ^ 2 * expectedPhiL S0 + (n : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((m : ℝ) + n) ^ 2 * ((m : ℝ) + n - 1) -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * expectedLength S0 -
        2 * expectedSkewedImb S0 :=
  BipartiteMSTProof.theorem1 m n hm hn

theorem theorem1_balanced (n : ℕ) (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState n n hn1 hn1
    expectedPhi S0 =
      8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 - 2 * expectedBalImb S0 ∧
    (expectedPhi S0 + 2 * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ)) =
      10 * (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) - 2 * expectedLength S0 -
        expectedBalImb S0 / (n : ℝ) :=
  BipartiteMSTProof.theorem1_balanced n hn

theorem theorem2 (n : ℕ) (hn : 2 ≤ n) :
    let j0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩
    let j1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn⟩
    let p0K := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0)
    let pRK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j0)
    let pLK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω true j1)
    let pDK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j1)
    p0K = ((n : ℝ) + 1) / (2 * n) ∧
    pRK = 1 / (n : ℝ) ∧ pRK = p0K ^ 2 - ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) ∧ pRK < p0K ^ 2 ∧
    pLK = ((n : ℝ) + 2) / (4 * n) ∧ pLK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧ pLK < p0K ^ 2 ∧
    pDK = ((n : ℝ) + 2) / (4 * n) ∧ pDK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧
      pDK < p0K ^ 2 :=
  BipartiteMSTProof.theorem2 n hn

theorem theorem3_percSum_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : BipState m m) :
    (∀ i : Fin S.k,
      0 ≤ ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j)) ∧
    ((∃ i : Fin S.k, S.a i ≠ S.b i) → 0 < percSum q S) ∧
    (N1 S : ℝ) * (1 - q) * q ^ (m - 1) ≤ percSum q S :=
  BipartiteMSTProof.theorem3_percSum_bounds hm hq0 hq1 S

theorem theorem3_integral_and_bound (n : ℕ) (hn : 2 ≤ n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) ∧
    4 - 2 / (n : ℝ) -
      2 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      4 - 2 / (n : ℝ) - (n : ℝ) / (2 * (n : ℝ) - 1) :=
  BipartiteMSTProof.theorem3_integral_and_bound n hn

theorem theorem4_disjoint_pnc_n2 : pDisj 2 < (p0 2 2) ^ 2 :=
  BipartiteMSTProof.theorem4_disjoint_pnc_n2

theorem theorem4_adjacent_pnc (n : ℕ) (hn : 2 ≤ n) :
    pAdj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_adjacent_pnc n hn

theorem theorem4_disjoint_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pDisj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_disjoint_pnc_ge17 n hn

theorem theorem4_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pAdj n < (p0 n n) ^ 2 ∧ pDisj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_pnc_ge17 n hn

end BipartiteMST
