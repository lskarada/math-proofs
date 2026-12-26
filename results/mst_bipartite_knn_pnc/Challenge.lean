-- CLAIM_SCOPE: PARTIAL_LEAF
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Real MeasureTheory Set
open scoped BigOperators

namespace BipartiteMST

/-- A bipartite-valid component partition of `K_{m,n}` with `k ≥ 1` connected components. -/
def BipState (m n : ℕ) : Type :=
  Σ k : ℕ, Σ a : Fin k → ℕ, { b : Fin k → ℕ //
      1 ≤ k ∧
      (∑ i : Fin k, a i = m) ∧
      (∑ i : Fin k, b i = n) ∧
      (∀ i : Fin k, 1 ≤ a i + b i) ∧
      (∀ i : Fin k, 2 ≤ a i + b i → 1 ≤ a i ∧ 1 ≤ b i) }

namespace BipState

/-- Number of connected components in `S`. -/
abbrev k {m n : ℕ} (S : BipState m n) : ℕ := Sigma.fst S

/-- Left-part vertex count of each component in `S`. -/
abbrev a {m n : ℕ} (S : BipState m n) : Fin S.k → ℕ := Sigma.fst (Sigma.snd S)

/-- Right-part vertex count of each component in `S`. -/
abbrev b {m n : ℕ} (S : BipState m n) : Fin S.k → ℕ := Subtype.val (Sigma.snd (Sigma.snd S))

end BipState

/-- Component total size `s_i = a_i + b_i`. -/
def s {m n : ℕ} (S : BipState m n) (i : Fin S.k) : ℕ := S.a i + S.b i

/-- Component imbalance `d_i = a_i - b_i` as a real number. -/
def d {m n : ℕ} (S : BipState m n) (i : Fin S.k) : ℝ := (S.a i : ℝ) - (S.b i : ℝ)

/-- Number of cross-edges `w_{ij} = a_i b_j + b_i a_j` between components `i` and `j`. -/
def wNat {m n : ℕ} (S : BipState m n) (i j : Fin S.k) : ℕ :=
  S.a i * S.b j + S.b i * S.a j

/-- Cross-edge weight `w_{ij}` cast to `ℝ`. -/
def w {m n : ℕ} (S : BipState m n) (i j : Fin S.k) : ℝ := (wNat S i j : ℝ)

/-- Ordered pairs `(i, j)` with `i < j` in `Fin k`. -/
def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)

/-- Total number of cross-edges `Z(S) = ∑_{i < j} w_{ij}`. -/
def Z {m n : ℕ} (S : BipState m n) : ℝ :=
  ∑ p ∈ pairs S.k, w S p.1 p.2

/-- Initial isolated-vertex partition of `K_{m,n}` (`m` left vertices, `n` right vertices). -/
def initState (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : BipState m n :=
  ⟨m + n, fun i => if i.1 < m then 1 else 0, ⟨fun i => if i.1 < m then 0 else 1,
   by omega,
   by
     rw [Fin.sum_univ_add]
     have h1 : ∑ i : Fin m, (if (Fin.castAdd n i).1 < m then 1 else 0) = m := by simp
     have h2 : ∑ i : Fin n, (if (Fin.natAdd m i).1 < m then 1 else 0) = 0 := by
       simp [Nat.not_lt.mpr (Nat.le_add_right m _)]
     omega,
   by
     rw [Fin.sum_univ_add]
     have h1 : ∑ i : Fin m, (if (Fin.castAdd n i).1 < m then 0 else 1) = 0 := by simp
     have h2 : ∑ i : Fin n, (if (Fin.natAdd m i).1 < m then 0 else 1) = n := by
       simp [Nat.not_lt.mpr (Nat.le_add_right m _)]
     omega,
   fun i => by dsimp only; split_ifs <;> omega,
   fun i h => by dsimp only at h ⊢; split_ifs at h ⊢ <;> omega⟩⟩

/-- Index embedding `Fin (k - 1) → Fin k` skipping index `j`. -/
def skipIdx {k : ℕ} (j : Fin k) (r : Fin (k - 1)) : Fin k :=
  if h : r.1 < j.1 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩

/-- Vector obtained by merging coordinates `i < j` into `i` and dropping `j`. -/
def mergeVec {k : ℕ} (i j : Fin k) (v : Fin k → ℕ) (r : Fin (k - 1)) : ℕ :=
  if skipIdx j r = i then v i + v j else v (skipIdx j r)

/-- Merge components `i < j` with positive cross-edge weight `wNat S i j > 0`. -/
def mergeState {m n : ℕ} (S : BipState m n) (i j : Fin S.k) (hij : i < j)
    (hw : 0 < wNat S i j) : BipState m n :=
  have hsum_merge : ∀ v : Fin S.k → ℕ,
      ∑ r : Fin (S.k - 1), mergeVec i j v r = ∑ x : Fin S.k, v x := by
    intro v
    have hinj : Function.Injective (skipIdx j) := by
      intro r₁ r₂ h
      unfold skipIdx at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · have := congrArg Fin.val h; dsimp at this; omega
      · have := congrArg Fin.val h; dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hne_j : ∀ r : Fin (S.k - 1), skipIdx j r ≠ j := by
      intro r; unfold skipIdx; split_ifs with h
      · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hall : (∑ r : Fin (S.k - 1), v (skipIdx j r)) + v j = ∑ x : Fin S.k, v x := by
      have h1 : ∑ r : Fin (S.k - 1), v (skipIdx j r) = ∑ x ∈ Finset.univ.erase j, v x := by
        refine Finset.sum_bij (fun r _ => skipIdx j r) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_erase.mpr ⟨hne_j r, Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h; exact hinj h
        · intro x hx
          have hne : x ≠ j := Finset.ne_of_mem_erase hx
          by_cases hlt : x.1 < j.1
          · refine ⟨⟨x.1, by omega⟩, Finset.mem_univ _, ?_⟩; ext; simp [skipIdx, hlt]
          · have hgt : j.1 < x.1 := by
              have : x.1 ≠ j.1 := fun heq => hne (Fin.ext heq); omega
            refine ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; have hnot : ¬ (x.1 - 1 < j.1) := (by omega); simp [skipIdx, hnot]; omega
        · intro _ _; rfl
      rw [h1, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    let i0 : Fin (S.k - 1) := ⟨i.1, by have := hij; have := j.2; omega⟩
    have hi0 : skipIdx j i0 = i := by
      ext; have hlt : i0.1 < j.1 := hij; simp [skipIdx, hlt, i0]
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun r : Fin (S.k - 1) => mergeVec i j v r) (Finset.mem_univ i0)).symm
    have hterm : mergeVec i j v i0 = v i + v j := by simp [mergeVec, hi0]
    have hrest :
        ∑ r ∈ Finset.univ.erase i0, mergeVec i j v r =
        ∑ r ∈ Finset.univ.erase i0, v (skipIdx j r) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hne : skipIdx j r ≠ i := fun heq =>
        Finset.ne_of_mem_erase hr (hinj (heq.trans hi0.symm))
      simp [mergeVec, hne]
    have hall2 := (Finset.add_sum_erase Finset.univ
      (fun r : Fin (S.k - 1) => v (skipIdx j r)) (Finset.mem_univ i0)).symm
    rw [hi0] at hall2
    omega
  ⟨S.k - 1, mergeVec i j S.a, ⟨mergeVec i j S.b,
   by have := hij; have := j.2; omega,
   by rw [hsum_merge S.a, (Subtype.property (Sigma.snd (Sigma.snd S))).2.1],
   by rw [hsum_merge S.b, (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.1],
   fun r => by
     unfold mergeVec
     split_ifs
     · have h1 : 1 ≤ S.a i + S.b i := (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.1 i
       have h2 : 1 ≤ S.a j + S.b j := (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.1 j
       omega
     · exact (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.1 (skipIdx j r),
   fun r h => by
     unfold mergeVec at h ⊢
     split_ifs at h ⊢
     · unfold wNat at hw
       constructor <;> by_contra hc <;> push Not at hc
       · have ha0 : S.a i = 0 ∧ S.a j = 0 := by omega
         rw [ha0.1, ha0.2] at hw; omega
       · have hb0 : S.b i = 0 ∧ S.b j = 0 := by omega
         rw [hb0.1, hb0.2] at hw; omega
     · exact (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.2 (skipIdx j r) h⟩⟩

/-- One-step coalescent expectation `(P V)(S) = (1 / Z(S)) ∑_{i < j} w_{ij} V(merge(S, i, j))`. -/
noncomputable def stepExpect {m n : ℕ} (V : BipState m n → ℝ) (S : BipState m n) : ℝ :=
  (1 / Z S) * ∑ p ∈ (pairs S.k).attach,
    if hw : 0 < wNat S p.1.1 p.1.2 then
      w S p.1.1 p.1.2 * V (mergeState S p.1.1 p.1.2 (by simpa [pairs] using p.2) hw)
    else 0

/-- Finite-horizon coalescent expectation accumulated over `steps` transitions. -/
noncomputable def coalescentExpectAux {m n : ℕ} (r : BipState m n → ℝ) :
    ℕ → BipState m n → ℝ
  | 0, _ => 0
  | steps + 1, S =>
    if _hk : 2 ≤ S.k then
      r S + stepExpect (coalescentExpectAux r steps) S
    else 0

/-- Full coalescent chain expectation from state `S` down to a single spanning tree. -/
noncomputable def coalescentExpect {m n : ℕ} (r : BipState m n → ℝ) (S : BipState m n) : ℝ :=
  coalescentExpectAux r (S.k - 1) S

/-- One-step expected increment of `Φ_L = ∑_{u ∈ L} deg(u)(deg(u) - 1)`. -/
noncomputable def expectedDeltaPhiL {m n : ℕ} (S : BipState m n) : ℝ :=
  (2 / Z S) * ∑ i : Fin S.k, ((n : ℝ) - S.b i) * ((S.a i : ℝ) + S.b i - 1)

/-- One-step expected increment of `Φ_R = ∑_{v ∈ R} deg(v)(deg(v) - 1)`. -/
noncomputable def expectedDeltaPhiR {m n : ℕ} (S : BipState m n) : ℝ :=
  (2 / Z S) * ∑ i : Fin S.k, ((m : ℝ) - S.a i) * ((S.a i : ℝ) + S.b i - 1)

/-- One-step expected increment of `Φ = Φ_L + Φ_R`. -/
noncomputable def expectedDeltaPhi {m n : ℕ} (S : BipState m n) : ℝ :=
  expectedDeltaPhiL S + expectedDeltaPhiR S

/-- Coalescent expectation `E[Φ_L]` starting from `S`. -/
noncomputable def expectedPhiL {m n : ℕ} (S : BipState m n) : ℝ :=
  coalescentExpect expectedDeltaPhiL S

/-- Coalescent expectation `E[Φ_R]` starting from `S`. -/
noncomputable def expectedPhiR {m n : ℕ} (S : BipState m n) : ℝ :=
  coalescentExpect expectedDeltaPhiR S

/-- Coalescent expectation `E[Φ]` starting from `S`. -/
noncomputable def expectedPhi {m n : ℕ} (S : BipState m n) : ℝ :=
  coalescentExpect expectedDeltaPhi S

/-- Expected MST total weight `E[L_{m,n}]` in the cross-multiplicative coalescent. -/
noncomputable def expectedLength {m n : ℕ} (S : BipState m n) : ℝ :=
  coalescentExpect (fun T => ((T.k : ℝ) - 1) / Z T) S

/-- Instantaneous skewed-imbalance rate `(∑_i (n a_i - m b_i)^2) / Z(S)`. -/
noncomputable def skewedImbRate {m n : ℕ} (S : BipState m n) : ℝ :=
  (∑ i : Fin S.k, ((n : ℝ) * S.a i - (m : ℝ) * S.b i) ^ 2) / Z S

/-- Expected integrated skewed imbalance `E[Imb_{m,n}]`. -/
noncomputable def expectedSkewedImb {m n : ℕ} (S : BipState m n) : ℝ :=
  coalescentExpect skewedImbRate S

/-- Balanced squared-imbalance functional `W(S) = ∑_i (a_i - b_i)^2`. -/
def W {n : ℕ} (S : BipState n n) : ℝ := ∑ i : Fin S.k, (d S i) ^ 2

/-- Expected integrated balanced imbalance `E[Imb_{n,n}^{bal}]`. -/
noncomputable def expectedBalImb {n : ℕ} (S : BipState n n) : ℝ :=
  coalescentExpect (fun T => W T / Z T) S

/-- Common edge inclusion probability `p_0 = (m + n - 1) / (m n)` in `K_{m,n}`. -/
noncomputable def p0 (m n : ℕ) : ℝ := ((m : ℝ) + n - 1) / ((m : ℝ) * n)

/-- Adjacent edge-pair probability `p_adj(n) = E[Φ] / (2 n^2 (n - 1))` on balanced `K_{n,n}`. -/
noncomputable def pAdj (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    expectedPhi (initState n n hn hn) / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))
  else 0

/-- Vertex-disjoint edge-pair probability `p_disj(n)` on balanced `K_{n,n}`. -/
noncomputable def pDisj (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) - expectedPhi (initState n n hn hn)) /
      ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))
  else 0

/-- Exact finite uniform probability space `(J*, X) ∈ Fin n × (Fin n → Bool)` for `K_{2,n}`. -/
abbrev OmegaK2n (n : ℕ) := Fin n × (Fin n → Bool)

/-- Exact MST edge indicator for edge `(u_side, v_j)` in `K_{2,n}` (`true` = `u₁`). -/
def inK2nMST {n : ℕ} (ω : OmegaK2n n) (side : Bool) (j : Fin n) : Prop :=
  ω.1 = j ∨ ω.2 j = side

instance {n : ℕ} (side : Bool) (j : Fin n) :
    DecidablePred (fun ω : OmegaK2n n => inK2nMST ω side j) :=
  fun _ => by unfold inK2nMST; infer_instance

/-- Uniform probability of a decidable event on `OmegaK2n n`. -/
noncomputable def probK2n {n : ℕ} (E : OmegaK2n n → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card (OmegaK2n n) : ℝ)

/-- Non-bridging factor `π(q; a, b) = q^a + q^b - q^(a + b)`. -/
def pi (q : ℝ) (a b : ℕ) : ℝ := q ^ a + q ^ b - q ^ (a + b)

/-- Component-sum kernel appearing in Equation (4) of Theorem 3. -/
def percSum (q : ℝ) {m : ℕ} (S : BipState m m) : ℝ :=
  ∑ i : Fin S.k,
    ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
      ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j)

/-- Number of isolated (size-1) components in `S`. -/
def N1 {m n : ℕ} (S : BipState m n) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.k => s S i = 1)).card

theorem theorem1 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let hm1 : 1 ≤ m := Nat.le_of_succ_le hm
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState m n hm1 hn1
    (m : ℝ) ^ 2 * expectedPhiL S0 + (n : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((m : ℝ) + n) ^ 2 * ((m : ℝ) + n - 1) -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * expectedLength S0 -
        2 * expectedSkewedImb S0 := by
  sorry

theorem theorem1_balanced (n : ℕ) (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState n n hn1 hn1
    expectedPhi S0 =
      8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 - 2 * expectedBalImb S0 ∧
    (expectedPhi S0 + 2 * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ)) =
      10 * (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) - 2 * expectedLength S0 -
        expectedBalImb S0 / (n : ℝ) := by
  sorry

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
      pDK < p0K ^ 2 := by
  sorry

theorem theorem3_percSum_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : BipState m m) :
    (∀ i : Fin S.k,
      0 ≤ ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j)) ∧
    ((∃ i : Fin S.k, S.a i ≠ S.b i) → 0 < percSum q S) ∧
    (N1 S : ℝ) * (1 - q) * q ^ (m - 1) ≤ percSum q S := by
  sorry

theorem theorem3_integral_and_bound (n : ℕ) (hn : 2 ≤ n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) ∧
    4 - 2 / (n : ℝ) -
      2 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      4 - 2 / (n : ℝ) - (n : ℝ) / (2 * (n : ℝ) - 1) := by
  sorry

theorem theorem4_disjoint_pnc_n2 : pDisj 2 < (p0 2 2) ^ 2 := by
  sorry

theorem theorem4_adjacent_pnc (n : ℕ) (hn : 2 ≤ n) :
    pAdj n < (p0 n n) ^ 2 := by
  sorry

theorem theorem4_disjoint_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pDisj n < (p0 n n) ^ 2 := by
  sorry

theorem theorem4_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pAdj n < (p0 n n) ^ 2 ∧ pDisj n < (p0 n n) ^ 2 := by
  sorry

end BipartiteMST
