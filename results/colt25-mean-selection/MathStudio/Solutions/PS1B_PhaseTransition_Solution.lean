import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import MathStudio.Lib.SupportReduction

open BigOperators Finset

namespace MathStudio.PS1B_PhaseTransition

/-- Empirical mean of a finite multiset `x : Fin N → Fin d → ℝ`. -/
noncomputable def meanVec {N d : ℕ} (x : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  fun c => (∑ k : Fin N, x k c) / (N : ℝ)

/-- Mean squared Euclidean loss `L_D(h) = (1/N) ∑_k ‖x_k - h‖₂²`. -/
noncomputable def sqLoss {N d : ℕ} (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ c : Fin d, (x k c - h c) ^ 2) / (N : ℝ)

/-- Empirical mean of an `n`-tuple selection `I : Fin n → Fin N` (with replacement). -/
noncomputable def tupleMean {N d n : ℕ} (x : Fin N → Fin d → ℝ)
    (I : Fin n → Fin N) : Fin d → ℝ :=
  fun c => (∑ t : Fin n, x (I t) c) / (n : ℝ)

private def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, (v c) ^ 2

private lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-! ### Section 0: Bias-Variance Decomposition & Theorem 0 -/

private lemma sum_centered_eq_zero {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (c : Fin d) :
    ∑ k : Fin N, (x k c - meanVec x c) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [meanVec]
  field_simp [hNne]
  ring

private lemma sqLoss_eq_bias_variance {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x h = sqLoss x (meanVec x) + normSq (fun c => h c - meanVec x c) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold sqLoss normSq
  have hterm : ∀ k : Fin N, ∀ c : Fin d,
      (x k c - h c) ^ 2 =
        (x k c - meanVec x c) ^ 2
          - 2 * (x k c - meanVec x c) * (h c - meanVec x c)
          + (h c - meanVec x c) ^ 2 := by
    intro k c; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcoord : ∀ c : Fin d,
      ∑ k : Fin N,
        ((x k c - meanVec x c) ^ 2
          - 2 * (x k c - meanVec x c) * (h c - meanVec x c)
          + (h c - meanVec x c) ^ 2) =
      (∑ k : Fin N, (x k c - meanVec x c) ^ 2) + (N : ℝ) * (h c - meanVec x c) ^ 2 := by
    intro c
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ k : Fin N, 2 * (x k c - meanVec x c) * (h c - meanVec x c) = 0 := by
      have hpull :
          ∑ k : Fin N, 2 * (x k c - meanVec x c) * (h c - meanVec x c) =
            (2 * (h c - meanVec x c)) * ∑ k : Fin N, (x k c - meanVec x c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull, sum_centered_eq_zero hN x c, mul_zero]
    rw [hcross, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  field_simp [hNne]

/-- Theorem 0: `meanVec x` achieves the global minimum `L_D*` of `sqLoss x h`. -/
theorem meanVec_minimizes_sqLoss {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x (meanVec x) ≤ sqLoss x h := by
  rw [sqLoss_eq_bias_variance hN x h]
  linarith [normSq_nonneg (fun c => h c - meanVec x c)]

/-! ### Section 1: Theorem 2 (Matching All-n Lower Bound for all d ≥ 1, n ≥ 2) -/

/-- Theorem 2 (Matching All-n Lower Bound for all d ≥ 1, n ≥ 2). -/
theorem mean_selection_lower {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  let N : ℕ := 2 * n
  have hN : 1 ≤ N := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let c0 : Fin d := ⟨0, by omega⟩
  let k0 : Fin N := ⟨0, by omega⟩
  let x : Fin N → Fin d → ℝ := fun k c => if c = c0 ∧ k = k0 then 1 else 0
  have hmean_c0 : meanVec x c0 = 1 / (2 * (n : ℝ)) := by
    simp only [meanVec, x, N, true_and]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  have hmean_ne : ∀ c : Fin d, c ≠ c0 → meanVec x c = 0 := by
    intro c hc
    simp only [meanVec, x, hc, false_and, ↓reduceIte, Finset.sum_const_zero, zero_div]
  have hL : sqLoss x (meanVec x) = (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    unfold sqLoss
    have hinner : ∀ k : Fin N,
        ∑ c : Fin d, (x k c - meanVec x c) ^ 2 = (x k c0 - meanVec x c0) ^ 2 := by
      intro k
      rw [Finset.sum_eq_single c0]
      · intro c _ hc
        simp [x, hc, hmean_ne c hc]
      · intro h; exact absurd (Finset.mem_univ c0) h
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hk0 : x k0 c0 = 1 := by simp [x]
    have hother : ∑ k ∈ Finset.univ.erase k0, (x k c0 - meanVec x c0) ^ 2 =
        ((2 * n - 1 : ℕ) : ℝ) * (meanVec x c0) ^ 2 := by
      have hcongr : ∀ k ∈ Finset.univ.erase k0,
          (x k c0 - meanVec x c0) ^ 2 = (meanVec x c0) ^ 2 := by
        intro k hk
        have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
        simp [x, hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hk0, hother, hmean_c0]
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    simp only [N]
    push_cast
    field_simp [ne_of_gt hn_pos]
    ring
  have hLpos : 0 < sqLoss x (meanVec x) := by
    rw [hL]; exact div_pos h2n1_pos (by positivity)
  refine ⟨N, x, hN, hLpos, ?_⟩
  intro I
  rw [sqLoss_eq_bias_variance hN x (tupleMean x I)]
  have htm_c0 : tupleMean x I c0 =
      ((Finset.univ.filter (fun t : Fin n => I t = k0)).card : ℝ) / (n : ℝ) := by
    simp only [tupleMean, x, true_and]
    rw [Finset.sum_boole]
  let r : ℕ := (Finset.univ.filter (fun t : Fin n => I t = k0)).card
  have hsq_ge1 : (1 : ℝ) ≤ (2 * (r : ℝ) - 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0]; norm_num
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
      nlinarith
  have hnorm_ge : 1 / (4 * (n : ℝ) ^ 2) ≤ normSq (fun c => tupleMean x I c - meanVec x c) := by
    unfold normSq
    have hsingle : (tupleMean x I c0 - meanVec x c0) ^ 2 ≤
        ∑ c : Fin d, (tupleMean x I c - meanVec x c) ^ 2 :=
      Finset.single_le_sum (f := fun c : Fin d => (tupleMean x I c - meanVec x c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c0)
    have hdiff : (tupleMean x I c0 - meanVec x c0) ^ 2 =
        (2 * (r : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) := by
      rw [htm_c0, hmean_c0]
      change (((r : ℝ) / (n : ℝ) - 1 / (2 * (n : ℝ))) ^ 2) = _
      field_simp [ne_of_gt hn_pos]; ring
    have hdiv : 1 / (4 * (n : ℝ) ^ 2) ≤ (2 * (r : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hsq_ge1 (by positivity)
    linarith
  rw [hL] at *
  have hid : ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) =
      (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) := by
    field_simp [ne_of_gt hn_pos, ne_of_gt h2n1_pos]; ring
  linarith

/-! ### Section 2: Theorem 3 (Universal Sharp Breakdown for all d ≥ 4, n ≥ 2) -/

private lemma card_filter_fin_Ico {N a b : ℕ} (hbN : b ≤ N) :
    (Finset.univ.filter (fun k : Fin N => a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  have hbij :
      (Finset.univ.filter (fun k : Fin N => a ≤ k.1 ∧ k.1 < b)).card =
        (Finset.Ico a b).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro m hm
      have ⟨hma, hmb⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmb hbN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma, hmb⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma tet_orth_nonneg (m1 m2 m3 m4 : ℕ) :
    (m1 + m2 + m3 + m4) ^ 2 ≤ 4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2) := by
  have h : (m1 + m2 + m3 + m4 : ℤ) ^ 2 ≤
      4 * ((m1 : ℤ) ^ 2 + (m2 : ℤ) ^ 2 + (m3 : ℤ) ^ 2 + (m4 : ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((m1 : ℤ) - m2), sq_nonneg ((m1 : ℤ) - m3),
      sq_nonneg ((m1 : ℤ) - m4), sq_nonneg ((m2 : ℤ) - m3),
      sq_nonneg ((m2 : ℤ) - m4), sq_nonneg ((m3 : ℤ) - m4)]
  exact_mod_cast h

private lemma tet_orth_mod13 (m1 m2 m3 m4 : ℕ)
    (hmod : (m1 + m2 + m3 + m4) % 4 = 1 ∨ (m1 + m2 + m3 + m4) % 4 = 3) :
    (m1 + m2 + m3 + m4) ^ 2 + 3 ≤ 4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2) := by
  have hle := tet_orth_nonneg m1 m2 m3 m4
  set s := m1 + m2 + m3 + m4
  have hsqmod : s ^ 2 % 4 = 1 := by
    rcases hmod with h1 | h3
    · have hs : s = 4 * (s / 4) + 1 := by omega
      rw [hs]; ring_nf; omega
    · have hs : s = 4 * (s / 4) + 3 := by omega
      rw [hs]; ring_nf; omega
  omega

private lemma tet_orth_mod2 (m1 m2 m3 m4 : ℕ)
    (hmod : (m1 + m2 + m3 + m4) % 4 = 2) :
    (m1 + m2 + m3 + m4) ^ 2 + 4 ≤ 4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2) := by
  have hle := tet_orth_nonneg m1 m2 m3 m4
  set s := m1 + m2 + m3 + m4
  have hsqmod : s ^ 2 % 4 = 0 := by
    have hs : s = 4 * (s / 4) + 2 := by omega
    rw [hs]; ring_nf; omega
  have hne : 4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2) ≠ s ^ 2 := by
    intro heq
    have heqz : (4 * ((m1 : ℤ) ^ 2 + (m2 : ℤ) ^ 2 + (m3 : ℤ) ^ 2 + (m4 : ℤ) ^ 2)) =
        ((m1 : ℤ) + m2 + m3 + m4) ^ 2 := by exact_mod_cast heq
    have hdiff : ((m1 : ℤ) - m2) ^ 2 + ((m1 : ℤ) - m3) ^ 2 + ((m1 : ℤ) - m4) ^ 2 +
        ((m2 : ℤ) - m3) ^ 2 + ((m2 : ℤ) - m4) ^ 2 + ((m3 : ℤ) - m4) ^ 2 = 0 := by
      linarith
    have h12 : (m1 : ℤ) = m2 := by nlinarith
    have h13 : (m1 : ℤ) = m3 := by nlinarith
    have h14 : (m1 : ℤ) = m4 := by nlinarith
    omega
  omega

/-- Standalone 5-case polynomial inequality for the `d ≥ 4` hybrid simplex breakdown. -/
private lemma d4_breakdown_arith {n r m1 m2 m3 m4 : ℕ} (hn : 2 ≤ n)
    (hsum : r + m1 + m2 + m3 + m4 = n) :
    (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1) ≤
      (2 * (n : ℝ) - 1) *
        (((2 * (n : ℝ) - 1) * (r : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 +
         (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) *
           (4 * ((m1 : ℝ) ^ 2 + (m2 : ℝ) ^ 2 + (m3 : ℝ) ^ 2 + (m4 : ℝ) ^ 2) -
             ((m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) + (m4 : ℝ)) ^ 2)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set s := m1 + m2 + m3 + m4
  set Q : ℝ := 4 * ((m1 : ℝ) ^ 2 + (m2 : ℝ) ^ 2 + (m3 : ℝ) ^ 2 + (m4 : ℝ) ^ 2) -
    ((m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) + (m4 : ℝ)) ^ 2
  have hQ_nn : 0 ≤ Q := by
    have h := tet_orth_nonneg m1 m2 m3 m4
    have hR : ((m1 + m2 + m3 + m4 : ℕ) : ℝ) ^ 2 ≤
        (4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR; dsimp only [Q]; linarith
  have hcoeff_pos : 0 < (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
  by_cases hs0 : s = 0
  · have hrn : (r : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : r = n)
    rw [hrn]
    have hq : 0 ≤ (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * Q := mul_nonneg (le_of_lt hcoeff_pos) hQ_nn
    have hid :
        (2 * (n : ℝ) - 1) * ((2 * (n : ℝ) - 1) * (n : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 -
        ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1)) =
        4 * (4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) := by ring
    nlinarith
  · by_cases hs1 : s = 1
    · have hr1 : (r : ℝ) = (n : ℝ) - 1 := by
        have hR : (r : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : r + 1 = n)
        linarith
      have hQ3 : 3 ≤ Q := by
        have h := tet_orth_mod13 m1 m2 m3 m4 (Or.inl (by omega))
        have hR : (((m1 + m2 + m3 + m4) ^ 2 + 3 : ℕ) : ℝ) ≤
            (4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at hR; dsimp only [Q]; linarith
      rw [hr1]
      have hq : 3 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ≤
          (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * Q := by nlinarith
      have hid :
          (2 * (n : ℝ) - 1) * (((2 * (n : ℝ) - 1) * ((n : ℝ) - 1) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 +
            3 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) =
          (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1) := by ring
      nlinarith
    · by_cases hs2 : s = 2
      · have hr2 : (r : ℝ) = (n : ℝ) - 2 := by
          have hR : (r : ℝ) + 2 = (n : ℝ) := by exact_mod_cast (by omega : r + 2 = n)
          linarith
        have hQ4 : 4 ≤ Q := by
          have h := tet_orth_mod2 m1 m2 m3 m4 (by omega)
          have hR : (((m1 + m2 + m3 + m4) ^ 2 + 4 : ℕ) : ℝ) ≤
              (4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at hR; dsimp only [Q]; linarith
        rw [hr2]
        have hq : 4 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ≤
            (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * Q := by nlinarith
        have hid :
            (2 * (n : ℝ) - 1) * (((2 * (n : ℝ) - 1) * ((n : ℝ) - 2) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 +
              4 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) =
            (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1) := by ring
        nlinarith
      · by_cases hs3 : s = 3
        · have hr3 : (r : ℝ) = (n : ℝ) - 3 := by
            have hR : (r : ℝ) + 3 = (n : ℝ) := by exact_mod_cast (by omega : r + 3 = n)
            linarith
          have hQ3 : 3 ≤ Q := by
            have h := tet_orth_mod13 m1 m2 m3 m4 (Or.inr (by omega))
            have hR : (((m1 + m2 + m3 + m4) ^ 2 + 3 : ℕ) : ℝ) ≤
                (4 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
            push_cast at hR; dsimp only [Q]; linarith
          rw [hr3]
          have hq : 3 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ≤
              (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * Q := by nlinarith
          have hid :
              (2 * (n : ℝ) - 1) * (((2 * (n : ℝ) - 1) * ((n : ℝ) - 3) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 +
                3 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) -
              ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1)) =
              4 * (4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 1) := by ring
          nlinarith
        · have hr4 : (r : ℝ) ≤ (n : ℝ) - 4 := by
            have hR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (by omega : r + 4 ≤ n)
            linarith
          have hax : (2 * (n : ℝ) - 1) * (r : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≤
              -(4 * (n : ℝ) - 1) := by nlinarith
          have hsq : (4 * (n : ℝ) - 1) ^ 2 ≤
              ((2 * (n : ℝ) - 1) * (r : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 := by nlinarith
          have hq : 0 ≤ (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * Q :=
            mul_nonneg (le_of_lt hcoeff_pos) hQ_nn
          have hid :
              (2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 1) ^ 2 -
              ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1)) =
              4 * (12 * (n : ℝ) ^ 2 - 12 * (n : ℝ) + 3) := by ring
          nlinarith

/-- Theorem 3 (Sharp Breakdown for all d ≥ 4, n ≥ 2 with explicit margin > 0). -/
theorem mean_selection_d4_breakdown {d n : ℕ} (hd : 4 ≤ d) (hn : 2 ≤ n) :
    let m : ℝ := (4 * ((n : ℝ) - 1)) /
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1))
    0 < m ∧
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1) + m) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have h4n3_pos : (0 : ℝ) < 4 * (n : ℝ) - 3 := by linarith
  have h4n1_pos : (0 : ℝ) < 4 * (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  dsimp only
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  let M0 : ℕ := 4 * (n - 1) * (2 * n - 3)
  let M1 : ℕ := 4 * n - 3
  let N : ℕ := 4 * n * (2 * n - 1)
  have hN_eq : M0 + 4 * M1 = N := by
    dsimp only [M0, M1, N]
    zify [show 1 ≤ n by omega, show 3 ≤ 2 * n by omega,
          show 3 ≤ 4 * n by omega, show 1 ≤ 2 * n by omega]
    ring
  have hN : 1 ≤ N := by
    have : 4 * 2 * (2 * 2 - 1) ≤ N := by
      dsimp only [N]
      have h1 : 2 ≤ n := hn
      have h2 : 3 ≤ 2 * n - 1 := by omega
      nlinarith
    omega
  let cls : Fin N → Fin 5 := fun k =>
    if k.1 < M0 then 0
    else if k.1 < M0 + M1 then 1
    else if k.1 < M0 + 2 * M1 then 2
    else if k.1 < M0 + 3 * M1 then 3
    else 4
  have hcard0 : (Finset.univ.filter (fun k : Fin N => cls k = 0)).card = M0 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => cls k = 0) =
        Finset.univ.filter (fun k : Fin N => 0 ≤ k.1 ∧ k.1 < M0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, cls]
      split_ifs <;> omega
    rw [hfilt, card_filter_fin_Ico (by omega), Nat.sub_zero]
  have hcard1 : (Finset.univ.filter (fun k : Fin N => cls k = 1)).card = M1 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => cls k = 1) =
        Finset.univ.filter (fun k : Fin N => M0 ≤ k.1 ∧ k.1 < M0 + M1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
      split_ifs <;> omega
    rw [hfilt, card_filter_fin_Ico (by omega)]; omega
  have hcard2 : (Finset.univ.filter (fun k : Fin N => cls k = 2)).card = M1 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => cls k = 2) =
        Finset.univ.filter (fun k : Fin N => M0 + M1 ≤ k.1 ∧ k.1 < M0 + 2 * M1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
      split_ifs <;> omega
    rw [hfilt, card_filter_fin_Ico (by omega)]; omega
  have hcard3 : (Finset.univ.filter (fun k : Fin N => cls k = 3)).card = M1 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => cls k = 3) =
        Finset.univ.filter (fun k : Fin N => M0 + 2 * M1 ≤ k.1 ∧ k.1 < M0 + 3 * M1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
      split_ifs <;> omega
    rw [hfilt, card_filter_fin_Ico (by omega)]; omega
  have hcard4 : (Finset.univ.filter (fun k : Fin N => cls k = 4)).card = M1 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => cls k = 4) =
        Finset.univ.filter (fun k : Fin N => M0 + 3 * M1 ≤ k.1 ∧ k.1 < M0 + 4 * M1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
      have hkN : k.1 < M0 + 4 * M1 := hN_eq.symm ▸ k.2
      split_ifs <;> omega
    rw [hfilt, card_filter_fin_Ico (by omega)]; omega
  have hsum_cls : ∀ F : Fin 5 → ℝ,
      ∑ k : Fin N, F (cls k) =
        (M0 : ℝ) * F 0 + (M1 : ℝ) * (F 1 + F 2 + F 3 + F 4) := by
    intro F
    have hpart :
        ∑ k : Fin N, F (cls k) =
          ∑ j : Fin 5, ∑ k ∈ Finset.univ.filter (fun k : Fin N => cls k = j), F (cls k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (fun _ _ => Finset.mem_univ _)]
    rw [hpart, Fin.sum_univ_five]
    have hconst : ∀ j : Fin 5,
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => cls k = j), F (cls k) =
          ((Finset.univ.filter (fun k : Fin N => cls k = j)).card : ℝ) * F j := by
      intro j
      have hc : ∀ k ∈ Finset.univ.filter (fun k : Fin N => cls k = j), F (cls k) = F j :=
        fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hconst]
    rw [hcard0, hcard1, hcard2, hcard3, hcard4]
    ring
  let a : ℝ := 4 * (n : ℝ) - 3
  let b : ℝ := -((n : ℝ) - 1) * (2 * (n : ℝ) - 3)
  let c : ℝ := (n : ℝ) * Real.sqrt ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))
  have hc2 : c ^ 2 = (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  let proto : Fin 5 → Fin d → ℝ := fun j coord =>
    if coord.1 = 0 then (if j.1 = 0 then a else b)
    else if coord.1 = 1 then
      if j.1 = 0 then 0 else if j.1 = 1 ∨ j.1 = 2 then c else -c
    else if coord.1 = 2 then
      if j.1 = 0 then 0 else if j.1 = 1 ∨ j.1 = 3 then c else -c
    else if coord.1 = 3 then
      if j.1 = 0 then 0 else if j.1 = 1 ∨ j.1 = 4 then c else -c
    else 0
  let x : Fin N → Fin d → ℝ := fun k => proto (cls k)
  have hM0R : (M0 : ℝ) = 4 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
    dsimp only [M0]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ 2 * n)]
    push_cast; ring
  have hM1R : (M1 : ℝ) = 4 * (n : ℝ) - 3 := by
    dsimp only [M1]
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * n)]
    push_cast; ring
  have hNR : (N : ℝ) = 4 * (n : ℝ) * (2 * (n : ℝ) - 1) := by
    dsimp only [N]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; ring
  have hmean : ∀ coord : Fin d, meanVec x coord = 0 := by
    intro coord
    simp only [meanVec, x]
    rw [hsum_cls (fun j => proto j coord)]
    by_cases h0 : coord.1 = 0
    · simp only [proto, h0, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero]
      rw [hM0R, hM1R]
      dsimp only [a, b]
      have hnum : 4 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) +
          (4 * (n : ℝ) - 3) * (-(↑n - 1) * (2 * ↑n - 3) + -(↑n - 1) * (2 * ↑n - 3) +
          -(↑n - 1) * (2 * ↑n - 3) + -(↑n - 1) * (2 * ↑n - 3)) = 0 := by ring
      rw [hnum, zero_div]
    · by_cases h1 : coord.1 = 1
      · simp only [proto, h0, h1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
          Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_false, or_true, false_or]
        have : (M0 : ℝ) * 0 + (M1 : ℝ) * (c + c + -c + -c) = 0 := by ring
        rw [this, zero_div]
      · by_cases h2 : coord.1 = 2
        · simp only [proto, h0, h1, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
            Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_false, or_true, false_or]
          have : (M0 : ℝ) * 0 + (M1 : ℝ) * (c + -c + c + -c) = 0 := by ring
          rw [this, zero_div]
        · by_cases h3 : coord.1 = 3
          · simp only [proto, h0, h1, h2, h3, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
              Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_false, or_true, false_or]
            have : (M0 : ℝ) * 0 + (M1 : ℝ) * (c + -c + -c + c) = 0 := by ring
            rw [this, zero_div]
          · simp [proto, h0, h1, h2, h3]
  have hsum4 : ∀ f : Fin d → ℝ, (∀ coord : Fin d, 4 ≤ coord.1 → f coord = 0) →
      ∑ coord : Fin d, f coord =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f hf
    let s4 : Finset (Fin d) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hsub : ∑ coord : Fin d, f coord = ∑ coord ∈ s4, f coord := by
      refine (Finset.sum_subset (Finset.subset_univ s4) ?_).symm
      intro coord _ hnot
      apply hf
      by_contra hlt
      push Not at hlt
      apply hnot
      simp only [s4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hsub]
    dsimp only [s4]
    norm_num
    ring
  have hL : sqLoss x (meanVec x) =
      (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) := by
    unfold sqLoss
    simp_rw [hmean, sub_zero]
    have hfn : ∀ k : Fin N, ∑ coord : Fin d, (x k coord) ^ 2 =
        ∑ coord : Fin d, (proto (cls k) coord) ^ 2 := fun _ => rfl
    simp_rw [hfn]
    rw [hsum_cls (fun j => ∑ coord : Fin d, (proto j coord) ^ 2)]
    have hproto_sq : ∀ j : Fin 5,
        ∑ coord : Fin d, (proto j coord) ^ 2 = if j.1 = 0 then a ^ 2 else b ^ 2 + 3 * c ^ 2 := by
      intro j
      rw [hsum4 _ (fun coord hc => by
        have h0 : coord.1 ≠ 0 := by omega
        have h1 : coord.1 ≠ 1 := by omega
        have h2 : coord.1 ≠ 2 := by omega
        have h3 : coord.1 ≠ 3 := by omega
        simp [proto, h0, h1, h2, h3])]
      fin_cases j <;> simp [proto] <;> ring
    simp_rw [hproto_sq]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero]
    rw [hM0R, hM1R, hNR]
    dsimp only [a, b]
    rw [hc2, div_eq_iff (show (4 * (n : ℝ) * (2 * (n : ℝ) - 1)) ≠ 0 by positivity)]
    ring
  have hLpos : 0 < sqLoss x (meanVec x) := by rw [hL]; positivity
  refine ⟨N, x, hN, hLpos, ?_⟩
  intro I
  rw [sqLoss_eq_bias_variance hN x (tupleMean x I)]
  have hnorm_tm : normSq (fun coord => tupleMean x I coord - meanVec x coord) =
      normSq (tupleMean x I) := by
    unfold normSq; simp_rw [hmean, sub_zero]
  rw [hnorm_tm]
  let cnt : Fin 5 → ℕ := fun j => (Finset.univ.filter (fun t : Fin n => cls (I t) = j)).card
  have hcnt_sum : cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 = n := by
    have hpart : ∑ j : Fin 5, cnt j = (Finset.univ : Finset (Fin n)).card := by
      dsimp only [cnt]
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hij ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [Fin.sum_univ_five, Finset.card_univ, Fintype.card_fin] at hpart
    linarith
  have hsum_I : ∀ F : Fin 5 → ℝ,
      ∑ t : Fin n, F (cls (I t)) =
        (cnt 0 : ℝ) * F 0 + (cnt 1 : ℝ) * F 1 + (cnt 2 : ℝ) * F 2 +
          (cnt 3 : ℝ) * F 3 + (cnt 4 : ℝ) * F 4 := by
    intro F
    have hpart :
        ∑ t : Fin n, F (cls (I t)) =
          ∑ j : Fin 5, ∑ t ∈ Finset.univ.filter (fun t : Fin n => cls (I t) = j),
            F (cls (I t)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => cls (I t))
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart, Fin.sum_univ_five]
    have hconst : ∀ j : Fin 5,
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => cls (I t) = j), F (cls (I t)) =
          (cnt j : ℝ) * F j := by
      intro j
      have hc : ∀ t ∈ Finset.univ.filter (fun t : Fin n => cls (I t) = j),
          F (cls (I t)) = F j := fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hconst]
  have hnorm_exact :
      normSq (tupleMean x I) =
        ((2 * (n : ℝ) - 1) * (cnt 0 : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) ^ 2 +
        (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) *
          (4 * ((cnt 1 : ℝ) ^ 2 + (cnt 2 : ℝ) ^ 2 + (cnt 3 : ℝ) ^ 2 + (cnt 4 : ℝ) ^ 2) -
            ((cnt 1 : ℝ) + (cnt 2 : ℝ) + (cnt 3 : ℝ) + (cnt 4 : ℝ)) ^ 2) := by
    unfold normSq
    rw [hsum4 _ (fun coord hc => by
      simp only [tupleMean, x]
      have h0 : coord.1 ≠ 0 := by omega
      have h1 : coord.1 ≠ 1 := by omega
      have h2 : coord.1 ≠ 2 := by omega
      have h3 : coord.1 ≠ 3 := by omega
      simp [proto, h0, h1, h2, h3])]
    have ht0 : tupleMean x I ⟨0, by omega⟩ =
        (2 * (n : ℝ) - 1) * (cnt 0 : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
      simp only [tupleMean, x]
      rw [hsum_I (fun j => proto j ⟨0, by omega⟩)]
      simp only [proto, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero]
      dsimp only [a, b]
      have hsumR : (cnt 0 : ℝ) + (cnt 1 : ℝ) + (cnt 2 : ℝ) + (cnt 3 : ℝ) + (cnt 4 : ℝ) = (n : ℝ) := by
        exact_mod_cast hcnt_sum
      have hnum :
          (cnt 0 : ℝ) * (4 * (n : ℝ) - 3) +
            (cnt 1 : ℝ) * (-((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) +
            (cnt 2 : ℝ) * (-((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) +
            (cnt 3 : ℝ) * (-((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) +
            (cnt 4 : ℝ) * (-((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) =
          (n : ℝ) * ((2 * (n : ℝ) - 1) * (cnt 0 : ℝ) - ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) := by
        have hrem : (cnt 1 : ℝ) + (cnt 2 : ℝ) + (cnt 3 : ℝ) + (cnt 4 : ℝ) = (n : ℝ) - (cnt 0 : ℝ) := by
          linarith
        nlinarith
      rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    have ht1 : tupleMean x I ⟨1, by omega⟩ =
        ((cnt 1 : ℝ) + (cnt 2 : ℝ) - (cnt 3 : ℝ) - (cnt 4 : ℝ)) * c / (n : ℝ) := by
      simp only [tupleMean, x]
      rw [hsum_I (fun j => proto j ⟨1, by omega⟩)]
      simp only [proto, Nat.one_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_false, or_true]
      ring
    have ht2 : tupleMean x I ⟨2, by omega⟩ =
        ((cnt 1 : ℝ) - (cnt 2 : ℝ) + (cnt 3 : ℝ) - (cnt 4 : ℝ)) * c / (n : ℝ) := by
      simp only [tupleMean, x]
      rw [hsum_I (fun j => proto j ⟨2, by omega⟩)]
      simp only [proto, Nat.reduceEqDiff, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, or_false, or_true]
      ring
    have ht3 : tupleMean x I ⟨3, by omega⟩ =
        ((cnt 1 : ℝ) - (cnt 2 : ℝ) - (cnt 3 : ℝ) + (cnt 4 : ℝ)) * c / (n : ℝ) := by
      simp only [tupleMean, x]
      rw [hsum_I (fun j => proto j ⟨3, by omega⟩)]
      simp only [proto, Nat.reduceEqDiff, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, or_false, or_true]
      ring
    rw [ht0, ht1, ht2, ht3]
    have hdiv :
        (((cnt 1 : ℝ) + cnt 2 - cnt 3 - cnt 4) * c / (n : ℝ)) ^ 2 +
        (((cnt 1 : ℝ) - cnt 2 + cnt 3 - cnt 4) * c / (n : ℝ)) ^ 2 +
        (((cnt 1 : ℝ) - cnt 2 - cnt 3 + cnt 4) * c / (n : ℝ)) ^ 2 =
        (c ^ 2 / (n : ℝ) ^ 2) *
          (4 * ((cnt 1 : ℝ) ^ 2 + (cnt 2 : ℝ) ^ 2 + (cnt 3 : ℝ) ^ 2 + (cnt 4 : ℝ) ^ 2) -
            ((cnt 1 : ℝ) + (cnt 2 : ℝ) + (cnt 3 : ℝ) + (cnt 4 : ℝ)) ^ 2) := by
      field_simp [ne_of_gt hn_pos]; ring
    have hc2_div : c ^ 2 / (n : ℝ) ^ 2 = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by
      rw [hc2]; field_simp [ne_of_gt hn_pos]
    rw [hc2_div] at hdiv
    linarith
  have hkey :
      (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1) ≤
        (2 * (n : ℝ) - 1) * normSq (tupleMean x I) := by
    rw [hnorm_exact]
    exact d4_breakdown_arith hn hcnt_sum
  rw [hL]
  have halg :
      ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1) +
        4 * ((n : ℝ) - 1) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1))) *
        ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1)) =
      (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) +
        ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1)) /
          (2 * (n : ℝ) - 1) := by
    set L : ℝ := (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1)
    have hLne : L ≠ 0 := by dsimp only [L]; positivity
    have hfac : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) =
        (2 * (n : ℝ) - 1) * L := by dsimp only [L]; ring
    rw [hfac, add_mul]
    have h1 : 4 * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * L) * L =
        4 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
      rw [← div_div, div_mul_cancel₀ _ hLne]
    have h2 : 2 * (n : ℝ) / (2 * (n : ℝ) - 1) * L = L + L / (2 * (n : ℝ) - 1) := by
      have h2' : 2 * (n : ℝ) / (2 * (n : ℝ) - 1) = 1 + 1 / (2 * (n : ℝ) - 1) := by
        rw [one_add_div (ne_of_gt h2n1_pos)]; ring
      rw [h2']; ring
    rw [h1, h2]; ring
  rw [halg]
  have hdiv :
      ((2 * (n : ℝ) - 3) * (4 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) + 4 * ((n : ℝ) - 1)) /
        (2 * (n : ℝ) - 1) ≤ normSq (tupleMean x I) := by
    rw [div_le_iff₀ h2n1_pos]
    linarith
  linarith

/-! ### Section 3: Theorem 1 (Exact All-n Upper Bound for d ≤ 3, n ≥ 2) -/

private lemma exists_sub_counts :
    ∀ (m : ℕ) (a : Fin m → ℕ) (target : ℕ),
      target ≤ ∑ i : Fin m, a i →
      ∃ k : Fin m → ℕ, (∀ i : Fin m, k i ≤ a i) ∧ ∑ i : Fin m, k i = target := by
  intro m
  induction m with
  | zero =>
    intro a target ht
    simp at ht
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [ht]⟩
  | succ m ih =>
    intro a target ht
    rw [Fin.sum_univ_succ] at ht
    let k0 : ℕ := min (a 0) target
    have hk0_le : k0 ≤ a 0 := Nat.min_le_left _ _
    have hk0_t : k0 ≤ target := Nat.min_le_right _ _
    have hrem : target - k0 ≤ ∑ i : Fin m, a i.succ := by omega
    obtain ⟨k', hk'le, hk'sum⟩ := ih (fun i => a i.succ) (target - k0) hrem
    refine ⟨Fin.cons k0 k', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hk0_le
      · intro j; simpa using hk'le j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega

private lemma exists_tuple_of_counts {N d n : ℕ} (y : Fin N → Fin d → ℝ) :
    ∀ (m : ℕ) (idx : Fin m → Fin N) (cnt : Fin m → ℕ),
      ∑ i : Fin m, cnt i = n →
      ∃ I : Fin n → Fin N,
        ∀ c : Fin d, ∑ t : Fin n, y (I t) c = ∑ i : Fin m, (cnt i : ℝ) * y (idx i) c := by
  intro m idx cnt hsum
  revert n
  induction m with
  | zero =>
    intro n hsum
    simp at hsum
    subst hsum
    exact ⟨fun t => Fin.elim0 t, fun c => by simp⟩
  | succ m ih =>
    intro n hsum
    rw [Fin.sum_univ_succ] at hsum
    let n1 := cnt 0
    let n2 := ∑ i : Fin m, cnt i.succ
    have hn12 : n1 + n2 = n := hsum
    obtain ⟨I2, hI2⟩ := ih (fun i => idx i.succ) (fun i => cnt i.succ) rfl
    let I : Fin n → Fin N := fun t =>
      if h : t.1 < n1 then idx 0 else I2 ⟨t.1 - n1, by omega⟩
    refine ⟨I, fun c => ?_⟩
    rw [Fin.sum_univ_succ]
    have hsplit : ∑ t : Fin n, y (I t) c =
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < n1), y (I t) c) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.1 < n1), y (I t) c) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n => t.1 < n1) _).symm
    rw [hsplit]
    have hpart1 :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < n1), y (I t) c =
          (n1 : ℝ) * y (idx 0) c := by
      have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < n1),
          y (I t) c = y (idx 0) c := by
        intro t ht
        have hlt : t.1 < n1 := (Finset.mem_filter.mp ht).2
        simp [I, hlt]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun t : Fin n => t.1 < n1)).card = n1 := by
        have hfilt : Finset.univ.filter (fun t : Fin n => t.1 < n1) =
            Finset.univ.filter (fun t : Fin n => 0 ≤ t.1 ∧ t.1 < n1) := by
          ext t; simp
        rw [hfilt, card_filter_fin_Ico (by omega), Nat.sub_zero]
      rw [hcard]
    have hpart2 :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.1 < n1), y (I t) c =
          ∑ t : Fin n2, y (I2 t) c := by
      refine Finset.sum_bij (fun t ht => ⟨t.1 - n1, by
        have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t1 ht1 t2 ht2 heq
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        have hv : t1.1 - n1 = t2.1 - n1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro s _
        refine ⟨⟨s.1 + n1, by have hs := s.2; dsimp only [n1, n2] at hn12 hs ⊢; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext; dsimp only; omega
      · intro t ht
        have hnot : ¬ t.1 < n1 := (Finset.mem_filter.mp ht).2
        simp [I, hnot]
    rw [hpart1, hpart2, hI2 c]

private lemma sq_sum_le_sum_mul_sum_sq {m : ℕ} (w u : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : Fin m, w i * u i) ^ 2 ≤ (∑ i : Fin m, w i) * (∑ i : Fin m, w i * (u i) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * w j * (u i - u j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)))
  have hexp :
      ∑ i : Fin m, ∑ j : Fin m, w i * w j * (u i - u j) ^ 2 =
        2 * ((∑ i : Fin m, w i) * (∑ i : Fin m, w i * (u i) ^ 2) -
          (∑ i : Fin m, w i * u i) ^ 2) := by
    have hterm : ∀ i j : Fin m,
        w i * w j * (u i - u j) ^ 2 =
          (w i * (u i) ^ 2) * w j - 2 * (w i * u i) * (w j * u j) + w i * (w j * (u j) ^ 2) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Universal Upward Star Theorem (for ANY `m : ℕ`, ANY `n ≥ 2`, ANY `d : ℕ`). -/
private lemma upward_star_exists {m d n : ℕ} (hn : 2 ≤ n)
    (w : Fin m → ℝ) (u : Fin m → Fin d → ℝ) (k : Fin m → ℕ)
    (hw_sum : ∑ i : Fin m, w i = 1)
    (hmean : ∀ c : Fin d, ∑ i : Fin m, w i * u i c = 0)
    (hk_sum : ∑ i : Fin m, k i = n - 1)
    (hk_le : ∀ i : Fin m, ((n : ℝ) - 1) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * w i) :
    ∃ i : Fin m,
      normSq (fun c => ((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * normSq (u j) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hk_sumR : ∑ i : Fin m, (k i : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    have : ((∑ i : Fin m, k i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_sum
    rw [Nat.cast_sum, Nat.cast_sub h1] at this
    simpa using this
  let W : Fin m → ℝ := fun i =>
    ((n : ℝ) ^ 2 * w i - ((n : ℝ) - 1) * (k i : ℝ)) / (2 * (n : ℝ) - 1)
  have hW_nn : ∀ i : Fin m, 0 ≤ W i := fun i =>
    div_nonneg (by linarith [hk_le i]) (le_of_lt h2n1_pos)
  have hW_sum : ∑ i : Fin m, W i = 1 := by
    dsimp only [W]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hw_sum, hk_sumR, ← div_eq_mul_inv, div_eq_iff (ne_of_gt h2n1_pos)]
    ring
  have hcoord : ∀ c : Fin d,
      ∑ i : Fin m, W i * (((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) ^ 2 ≤
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * (u j c) ^ 2 := by
    intro c
    set z : ℝ := ∑ j : Fin m, (k j : ℝ) * u j c
    have hWu : ∑ i : Fin m, W i * u i c = -(((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * z := by
      have hrew : ∀ i : Fin m, W i * u i c =
          ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) * (w i * u i c) -
          (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * ((k i : ℝ) * u i c) := by
        intro i; dsimp only [W]; ring
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmean c, mul_zero, zero_sub]
      change -(((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * z) = _
      ring
    have hWu2 : ∑ i : Fin m, W i * (u i c) ^ 2 =
        ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) * (∑ i : Fin m, w i * (u i c) ^ 2) -
        (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * (∑ i : Fin m, (k i : ℝ) * (u i c) ^ 2) := by
      have hrew : ∀ i : Fin m, W i * (u i c) ^ 2 =
          ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) * (w i * (u i c) ^ 2) -
          (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * ((k i : ℝ) * (u i c) ^ 2) := by
        intro i; dsimp only [W]; ring
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hexp :
        ∑ i : Fin m, W i * ((z + u i c) / (n : ℝ)) ^ 2 =
          (1 / (n : ℝ) ^ 2) *
            ((∑ i : Fin m, W i) * z ^ 2 + 2 * z * (∑ i : Fin m, W i * u i c) +
              ∑ i : Fin m, W i * (u i c) ^ 2) := by
      have ht : ∀ i : Fin m, W i * ((z + u i c) / (n : ℝ)) ^ 2 =
          (1 / (n : ℝ) ^ 2) * (W i * z ^ 2 + 2 * z * (W i * u i c) + W i * (u i c) ^ 2) := by
        intro i; ring
      simp_rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hexp, hW_sum, one_mul, hWu, hWu2]
    have hcs : z ^ 2 ≤ ((n : ℝ) - 1) * ∑ i : Fin m, (k i : ℝ) * (u i c) ^ 2 := by
      have := sq_sum_le_sum_mul_sum_sq (fun i => (k i : ℝ)) (fun i => u i c)
        (fun i => Nat.cast_nonneg _)
      rw [hk_sumR] at this
      exact this
    have hdiff :
        (1 / (2 * (n : ℝ) - 1)) * (∑ i : Fin m, w i * (u i c) ^ 2) -
        (1 / (n : ℝ) ^ 2) *
          (z ^ 2 + 2 * z * (-(((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * z) +
            (((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) * (∑ i : Fin m, w i * (u i c) ^ 2) -
              (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * (∑ i : Fin m, (k i : ℝ) * (u i c) ^ 2))) =
        (((n : ℝ) - 1) * (∑ i : Fin m, (k i : ℝ) * (u i c) ^ 2) - z ^ 2) /
          ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt h2n1_pos]
      ring
    have hnn : 0 ≤ (((n : ℝ) - 1) * (∑ i : Fin m, (k i : ℝ) * (u i c) ^ 2) - z ^ 2) /
        ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have havg :
      ∑ i : Fin m, W i * normSq (fun c => ((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * normSq (u j) := by
    have hlhs :
        ∑ i : Fin m, W i * normSq (fun c => ((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) =
          ∑ c : Fin d, ∑ i : Fin m,
            W i * (((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) ^ 2 := by
      unfold normSq
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hrhs :
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * normSq (u j) =
          ∑ c : Fin d, (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * (u j c) ^ 2 := by
      unfold normSq
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlhs, hrhs]
    exact Finset.sum_le_sum (fun c _ => hcoord c)
  by_contra hall
  push Not at hall
  have hstrict :
      (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * normSq (u j) <
        ∑ i : Fin m, W i *
          normSq (fun c => ((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) := by
    have hpos_ex : ∃ i0 : Fin m, 0 < W i0 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i : Fin m, W i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hno i) (hW_nn i))
      linarith
    obtain ⟨i0, hi0⟩ := hpos_ex
    have hsum_gt :
        ∑ i : Fin m, W i * ((1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin m, w j * normSq (u j)) <
          ∑ i : Fin m, W i *
            normSq (fun c => ((∑ j : Fin m, (k j : ℝ) * u j c) + u i c) / (n : ℝ)) := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hall i)) (hW_nn i))
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hall i0) hi0⟩
    rw [← Finset.sum_mul, hW_sum, one_mul] at hsum_gt
    exact hsum_gt
  linarith

/-- Helper: incrementing one entry of `k : Fin m → ℕ` adds `1` to `∑ k` and adds `u i0` to `∑ k_j u_j`. -/
private lemma inc_count_props {m d : ℕ} (k : Fin m → ℕ) (u : Fin m → Fin d → ℝ) (i0 : Fin m) :
    let cnt : Fin m → ℕ := fun j => if j = i0 then k j + 1 else k j
    (∑ j : Fin m, cnt j = (∑ j : Fin m, k j) + 1) ∧
    (∀ c : Fin d, ∑ j : Fin m, (cnt j : ℝ) * u j c =
      (∑ j : Fin m, (k j : ℝ) * u j c) + u i0 c) := by
  intro cnt
  refine ⟨?_, ?_⟩
  · have h1 := Finset.add_sum_erase (s := Finset.univ) (f := cnt) (Finset.mem_univ i0)
    have h2 := Finset.add_sum_erase (s := Finset.univ) (f := k) (Finset.mem_univ i0)
    have hcongr : ∑ j ∈ Finset.univ.erase i0, cnt j = ∑ j ∈ Finset.univ.erase i0, k j :=
      Finset.sum_congr rfl (fun j hj => by simp [cnt, (Finset.mem_erase.mp hj).1])
    have hc0 : cnt i0 = k i0 + 1 := by simp [cnt]
    omega
  · intro c
    have h1 := Finset.add_sum_erase (s := Finset.univ)
      (f := fun j => (cnt j : ℝ) * u j c) (Finset.mem_univ i0)
    have h2 := Finset.add_sum_erase (s := Finset.univ)
      (f := fun j => (k j : ℝ) * u j c) (Finset.mem_univ i0)
    have hcongr : ∑ j ∈ Finset.univ.erase i0, (cnt j : ℝ) * u j c =
        ∑ j ∈ Finset.univ.erase i0, (k j : ℝ) * u j c :=
      Finset.sum_congr rfl (fun j hj => by simp [cnt, (Finset.mem_erase.mp hj).1])
    have hc0 : (cnt i0 : ℝ) * u i0 c = (k i0 : ℝ) * u i0 c + u i0 c := by
      simp only [cnt, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    linarith

private lemma three_point_upward_star {d n : ℕ} (hn : 2 ≤ n)
    (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 3, w i = 1)
    (hmean : ∀ c : Fin d, ∑ i : Fin 3, w i * u i c = 0) :
    ∃ cnt : Fin 3 → ℕ, ∑ i : Fin 3, cnt i = n ∧
      normSq (fun c => (∑ j : Fin 3, (cnt j : ℝ) * u j c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin 3, w j * normSq (u j) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let S : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) - 1)
  let a : Fin 3 → ℕ := fun i => ⌊S * w i⌋₊
  have ha_le : ∀ i : Fin 3, ((a i : ℕ) : ℝ) ≤ S * w i :=
    fun i => Nat.floor_le (mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hn1_pos)) (hw_nn i))
  have ha_gt : ∀ i : Fin 3, S * w i - 1 < (a i : ℝ) := by
    intro i; linarith [Nat.lt_floor_add_one (S * w i)]
  have hsum_ge : n - 1 ≤ ∑ i : Fin 3, a i := by
    have hsumR : S - 3 < ∑ i : Fin 3, (a i : ℝ) := by
      have h1 := ha_gt 0; have h2 := ha_gt 1; have h3 := ha_gt 2
      rw [Fin.sum_univ_three] at hw_sum ⊢
      have hSw : S * w 0 + S * w 1 + S * w 2 = S := by
        calc S * w 0 + S * w 1 + S * w 2 = S * (w 0 + w 1 + w 2) := by ring
          _ = S := by rw [hw_sum]; ring
      linarith
    have hS_gt : ((n - 2 : ℕ) : ℝ) < S - 3 := by
      rw [Nat.cast_sub hn]
      dsimp only [S]
      have hdiff : (n : ℝ) ^ 2 / ((n : ℝ) - 1) - 3 - ((n : ℝ) - 2) = 1 / ((n : ℝ) - 1) := by
        field_simp [ne_of_gt hn1_pos]; ring
      have hpos : 0 < 1 / ((n : ℝ) - 1) := div_pos zero_lt_one hn1_pos
      linarith
    have hnat : (n - 2 : ℕ) < ∑ i : Fin 3, a i := by
      have : ((n - 2 : ℕ) : ℝ) < ((∑ i : Fin 3, a i : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; linarith
      exact_mod_cast this
    omega
  obtain ⟨k, hk_le_a, hk_sum⟩ := exists_sub_counts 3 a (n - 1) hsum_ge
  have hk_le : ∀ i : Fin 3, ((n : ℝ) - 1) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * w i := by
    intro i
    have h1 : (k i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hk_le_a i
    have h2 : (k i : ℝ) ≤ S * w i := le_trans h1 (ha_le i)
    have h3 : ((n : ℝ) - 1) * (k i : ℝ) ≤ ((n : ℝ) - 1) * (S * w i) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hn1_pos)
    have h4 : ((n : ℝ) - 1) * (S * w i) = (n : ℝ) ^ 2 * w i := by
      dsimp only [S]; field_simp [ne_of_gt hn1_pos]
    linarith
  obtain ⟨i0, hi0⟩ := upward_star_exists hn w u k hw_sum hmean hk_sum hk_le
  obtain ⟨hsum_cnt, hvec_cnt⟩ := inc_count_props k u i0
  refine ⟨fun j => if j = i0 then k j + 1 else k j, by omega, ?_⟩
  have heq : (fun c => (∑ j : Fin 3, ((if j = i0 then k j + 1 else k j : ℕ) : ℝ) * u j c) / (n : ℝ)) =
      (fun c => ((∑ j : Fin 3, (k j : ℝ) * u j c) + u i0 c) / (n : ℝ)) := by
    ext c; rw [hvec_cnt c]
  rw [heq]; exact hi0

private lemma merge_two_variance {d : ℕ} (p0 p1 : ℝ) (hp : 0 < p0 + p1)
    (y0 y1 : Fin d → ℝ) :
    let ybar : Fin d → ℝ := fun c => (p0 * y0 c + p1 * y1 c) / (p0 + p1)
    p0 * normSq y0 + p1 * normSq y1 - (p0 + p1) * normSq ybar =
      (p0 * p1 / (p0 + p1)) * normSq (fun c => y0 c - y1 c) := by
  intro ybar
  unfold normSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  dsimp only [ybar]
  field_simp [ne_of_gt hp]; ring

private lemma split_1d_unbiased {d n : ℕ} (hn : 1 ≤ n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (m c2 c3 : ℕ)
    (y0 y1 y2 y3 : Fin d → ℝ) :
    ∃ (mlo mhi : ℕ) (θ : ℝ),
      mlo ≤ m ∧ mhi ≤ m ∧ 0 ≤ θ ∧ θ < 1 ∧
      θ = (m : ℝ) * r - (⌊(m : ℝ) * r⌋₊ : ℝ) ∧
      (1 - θ) * normSq (fun c => ((mlo : ℝ) * y0 c + ((m - mlo : ℕ) : ℝ) * y1 c +
          (c2 : ℝ) * y2 c + (c3 : ℝ) * y3 c) / (n : ℝ)) +
      θ * normSq (fun c => ((mhi : ℝ) * y0 c + ((m - mhi : ℕ) : ℝ) * y1 c +
          (c2 : ℝ) * y2 c + (c3 : ℝ) * y3 c) / (n : ℝ)) =
        normSq (fun c => ((m : ℝ) * (r * y0 c + (1 - r) * y1 c) +
          (c2 : ℝ) * y2 c + (c3 : ℝ) * y3 c) / (n : ℝ)) +
        (θ * (1 - θ) / (n : ℝ) ^ 2) * normSq (fun c => y0 c - y1 c) := by
  let mlo : ℕ := ⌊(m : ℝ) * r⌋₊
  let θ : ℝ := (m : ℝ) * r - (mlo : ℝ)
  let mhi : ℕ := if θ = 0 then mlo else mlo + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmr_nn : 0 ≤ (m : ℝ) * r := mul_nonneg (Nat.cast_nonneg m) hr0
  have hmr_le : (m : ℝ) * r ≤ (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hmlo_le_R : (mlo : ℝ) ≤ (m : ℝ) * r := Nat.floor_le hmr_nn
  have hmlo_le : mlo ≤ m := by exact_mod_cast (le_trans hmlo_le_R hmr_le)
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith [Nat.lt_floor_add_one ((m : ℝ) * r)]
  have hmhi_le : mhi ≤ m := by
    dsimp only [mhi]
    split_ifs with h0
    · exact hmlo_le
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm h0)
      have hlt : (mlo : ℝ) < (m : ℝ) := by dsimp only [θ] at hθ_pos; linarith
      have hltN : mlo < m := by exact_mod_cast hlt
      omega
  refine ⟨mlo, mhi, θ, hmlo_le, hmhi_le, hθ_nn, hθ_lt1, rfl, ?_⟩
  unfold normSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Nat.cast_sub hmlo_le, Nat.cast_sub hmhi_le]
  dsimp only [mhi]
  split_ifs with h0
  · have hmr_eq : (mlo : ℝ) = (m : ℝ) * r := by dsimp only [θ] at h0; linarith
    rw [h0, hmr_eq]; field_simp [ne_of_gt hn_pos]; ring
  · push_cast
    have hmlo_eq : (mlo : ℝ) = (m : ℝ) * r - θ := by dsimp only [θ]; ring
    rw [hmlo_eq]; field_simp [ne_of_gt hn_pos]; ring

private lemma exists_top_two_perm (w : Fin 4 → ℝ) :
    ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧
      w (π 1) ≤ w (π 0) ∧ w (π 2) ≤ w (π 1) ∧ w (π 3) ≤ w (π 1) := by
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) w
    ⟨0, Finset.mem_univ 0⟩
  have hne1 : (Finset.univ.erase i0).Nonempty := by
    have hcard : (Finset.univ.erase i0).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i1, hi1_mem, hi1_max⟩ := Finset.exists_max_image (Finset.univ.erase i0) w hne1
  have hi10 : i1 ≠ i0 := (Finset.mem_erase.mp hi1_mem).1
  let s2 : Finset (Fin 4) := (Finset.univ.erase i0).erase i1
  have hs2_card : s2.card = 2 := by
    dsimp only [s2]
    rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨i2, i3, h23, hs2_eq⟩ := Finset.card_eq_two.mp hs2_card
  have hi2_mem : i2 ∈ s2 := by rw [hs2_eq]; simp
  have hi3_mem : i3 ∈ s2 := by rw [hs2_eq]; simp
  have hi21 : i2 ≠ i1 := (Finset.mem_erase.mp hi2_mem).1
  have hi20 : i2 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2_mem).2).1
  have hi31 : i3 ≠ i1 := (Finset.mem_erase.mp hi3_mem).1
  have hi30 : i3 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1
  let π : Fin 4 → Fin 4 := ![i0, i1, i2, i3]
  have hbij : Function.Bijective π := by
    have hinj : Function.Injective π := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [π] at hab ⊢
      · exact absurd hab.symm hi10
      · exact absurd hab.symm hi20
      · exact absurd hab.symm hi30
      · exact absurd hab hi10
      · exact absurd hab.symm hi21
      · exact absurd hab.symm hi31
      · exact absurd hab hi20
      · exact absurd hab hi21
      · exact absurd hab h23
      · exact absurd hab hi30
      · exact absurd hab hi31
      · exact absurd hab.symm h23
    exact (Fintype.bijective_iff_injective_and_card π).mpr ⟨hinj, rfl⟩
  refine ⟨π, hbij, hi0_max i1 (Finset.mem_univ i1),
    hi1_max i2 (Finset.mem_erase.mp hi2_mem).2,
    hi1_max i3 (Finset.mem_erase.mp hi3_mem).2⟩

/-- Standalone Plan B Lemma 3 (`n ≥ 4`): pure zero-calculus quadratic bound
`(2n - 1)/(4n^2) ≤ p0 * p1 / (p0 + p1)` for ordered octahedron weights. -/
private lemma planB_quad_ge4 {n : ℕ} (hn4 : 4 ≤ n) (p0 p1 : ℝ)
    (hp0_pos : 0 < p0) (hp1_pos : 0 < p1)
    (hx0_ge : (n : ℝ) ^ 2 / ((n : ℝ) - 1) / 4 ≤ (n : ℝ) ^ 2 / ((n : ℝ) - 1) * p0)
    (hx0_lt : (n : ℝ) ^ 2 / ((n : ℝ) - 1) * p0 < (n : ℝ) - 1)
    (hx1_ge : (n : ℝ) ^ 2 / ((n : ℝ) - 1) - (n : ℝ) ^ 2 / ((n : ℝ) - 1) * p0 ≤
      3 * ((n : ℝ) ^ 2 / ((n : ℝ) - 1) * p1)) :
    (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ≤ p0 * p1 / (p0 + p1) := by
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by linarith
  set S : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) - 1)
  set x0 : ℝ := S * p0
  set x1 : ℝ := S * p1
  have hS_pos : 0 < S := div_pos (sq_pos_of_pos hn_pos) hn1_pos
  have hx0_pos : 0 < x0 := mul_pos hS_pos hp0_pos
  have hx1_pos : 0 < x1 := mul_pos hS_pos hp1_pos
  have hstep1 : x0 * (S - x0) / (S + 2 * x0) ≤ x0 * x1 / (x0 + x1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hid : x0 * x1 * (S + 2 * x0) - x0 * (S - x0) * (x0 + x1) =
        x0 ^ 2 * (3 * x1 - (S - x0)) := by ring
    have hnn : 0 ≤ x0 ^ 2 * (3 * x1 - (S - x0)) := mul_nonneg (sq_nonneg x0) (by linarith)
    linarith
  have hstep2 : (2 * (n : ℝ) - 1) / (4 * ((n : ℝ) - 1)) ≤ x0 * (S - x0) / (S + 2 * x0) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    set L : ℝ := S / 4
    set R : ℝ := (n : ℝ) - 1
    have hRL : R - L = ((n : ℝ) - 2) * (3 * (n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) := by
      dsimp only [R, L, S]; field_simp [ne_of_gt hn1_pos]; ring
    have hRL_pos : 0 < R - L := by
      rw [hRL]; exact div_pos (mul_pos hn2_pos h3n2_pos) (by linarith)
    let Q : ℝ → ℝ := fun t => 4 * ((n : ℝ) - 1) * t * (S - t) - (2 * (n : ℝ) - 1) * (S + 2 * t)
    have hpoly_pos : 0 < (n : ℝ) ^ 2 - 4 * (n : ℝ) + 2 := by nlinarith
    have hQL : Q L = 3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) / (4 * ((n : ℝ) - 1)) := by
      dsimp only [Q, L, S]; field_simp [ne_of_gt hn1_pos]; ring
    have hQR : Q R = (2 * (n : ℝ) - 1) * ((n : ℝ) ^ 2 - 4 * (n : ℝ) + 2) / ((n : ℝ) - 1) := by
      dsimp only [Q, R, S]; field_simp [ne_of_gt hn1_pos]; ring
    have hQL_pos : 0 < Q L := by
      rw [hQL]; exact div_pos (mul_pos (by positivity) hpoly_pos) (by linarith)
    have hQR_pos : 0 < Q R := by
      rw [hQR]; exact div_pos (mul_pos h2n1_pos hpoly_pos) hn1_pos
    have hQ_id : Q x0 = ((R - x0) / (R - L)) * Q L + ((x0 - L) / (R - L)) * Q R +
        4 * ((n : ℝ) - 1) * (x0 - L) * (R - x0) := by
      dsimp only [Q]; field_simp [ne_of_gt hRL_pos]; ring
    have hQ_nn : 0 ≤ Q x0 := by
      rw [hQ_id]
      have h1 : 0 ≤ ((R - x0) / (R - L)) * Q L :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hRL_pos)) (le_of_lt hQL_pos)
      have h2 : 0 ≤ ((x0 - L) / (R - L)) * Q R :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hRL_pos)) (le_of_lt hQR_pos)
      have h3 : 0 ≤ 4 * ((n : ℝ) - 1) * (x0 - L) * (R - x0) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    dsimp only [Q] at hQ_nn
    linarith
  have hscale : p0 * p1 / (p0 + p1) = (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (x0 * x1 / (x0 + x1)) := by
    dsimp only [x0, x1, S]
    have hp01_ne : p0 + p1 ≠ 0 := by linarith
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, hp01_ne]
  rw [hscale]
  have hcomb : (2 * (n : ℝ) - 1) / (4 * ((n : ℝ) - 1)) ≤ x0 * x1 / (x0 + x1) :=
    le_trans hstep2 hstep1
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (le_of_lt hn1_pos) (sq_nonneg (n : ℝ)))
  have hlhs : (((n : ℝ) - 1) / (n : ℝ) ^ 2) * ((2 * (n : ℝ) - 1) / (4 * ((n : ℝ) - 1))) =
      (2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  linarith

/-- Standalone `n = 3` fractional-part bound: if `3/5 < r < 12/17`, then `θ0 * (1 - θ0) < 4/25`. -/
private lemma n3_theta0_bound {r : ℝ} (hr_gt : (3 / 5 : ℝ) < r) (hr_lt : r < 12 / 17) :
    let m0lo := ⌊(3 : ℝ) * r⌋₊
    let θ0 := (3 : ℝ) * r - (m0lo : ℝ)
    θ0 * (1 - θ0) < 4 / 25 := by
  intro m0lo θ0
  by_cases hlt2 : (3 : ℝ) * r < 2
  · have hm0 : m0lo = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hθ0_val : θ0 = 3 * r - 1 := by dsimp only [θ0]; rw [hm0]; norm_num
    nlinarith
  · push Not at hlt2
    have hm0 : m0lo = 2 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hθ0_val : θ0 = 3 * r - 2 := by dsimp only [θ0]; rw [hm0]; norm_num
    nlinarith

/-- Tiny helper: `t * (1 - t) ≤ 1 / 4` without scanning caller context. -/
private lemma quad_quarter (t : ℝ) : t * (1 - t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- Tiny helper: a 2-point convex average `≤ T` implies at least one endpoint `≤ T`. -/
private lemma convex2_min_le {θ a b T : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (havg : (1 - θ) * a + θ * b ≤ T) : a ≤ T ∨ b ≤ T := by
  by_cases h : a ≤ b
  · left; nlinarith
  · right; nlinarith

/-- Tiny helper: a 6-point hierarchical convex average `≤ T` implies at least one point `≤ T`. -/
private lemma convex6_min_le {W0 W1 W2 θ0 θ1 θ2 a0 b0 a1 b1 a2 b2 T : ℝ}
    (hW0 : 0 ≤ W0) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hWsum : W0 + W1 + W2 = 1)
    (hθ0 : 0 ≤ θ0) (hθ0' : θ0 ≤ 1) (hθ1 : 0 ≤ θ1) (hθ1' : θ1 ≤ 1)
    (hθ2 : 0 ≤ θ2) (hθ2' : θ2 ≤ 1)
    (havg : W0 * ((1 - θ0) * a0 + θ0 * b0) + W1 * ((1 - θ1) * a1 + θ1 * b1) +
      W2 * ((1 - θ2) * a2 + θ2 * b2) ≤ T) :
    a0 ≤ T ∨ b0 ≤ T ∨ a1 ≤ T ∨ b1 ≤ T ∨ a2 ≤ T ∨ b2 ≤ T := by
  by_contra h
  push Not at h
  rcases h with ⟨ha0, hb0, ha1, hb1, ha2, hb2⟩
  have h0 : T < (1 - θ0) * a0 + θ0 * b0 := by by_cases h : a0 ≤ b0 <;> nlinarith
  have h1 : T < (1 - θ1) * a1 + θ1 * b1 := by by_cases h : a1 ≤ b1 <;> nlinarith
  have h2 : T < (1 - θ2) * a2 + θ2 * b2 := by by_cases h : a2 ≤ b2 <;> nlinarith
  let c0 := (1 - θ0) * a0 + θ0 * b0
  let c1 := (1 - θ1) * a1 + θ1 * b1
  let c2 := (1 - θ2) * a2 + θ2 * b2
  let m := min (min c0 c1) c2
  have hm_gt : T < m := lt_min (lt_min h0 h1) h2
  have hm0 : m ≤ c0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm1 : m ≤ c1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm2 : m ≤ c2 := min_le_right _ _
  have hw0 : W0 * m ≤ W0 * c0 := mul_le_mul_of_nonneg_left hm0 hW0
  have hw1 : W1 * m ≤ W1 * c1 := mul_le_mul_of_nonneg_left hm1 hW1
  have hw2 : W2 * m ≤ W2 * c2 := mul_le_mul_of_nonneg_left hm2 hW2
  have hmeq : W0 * m + W1 * m + W2 * m = m := by
    calc W0 * m + W1 * m + W2 * m = (W0 + W1 + W2) * m := by ring
      _ = m := by rw [hWsum, one_mul]
  linarith only [hw0, hw1, hw2, hmeq, hm_gt, havg]

/-- Standalone Plan B Lemma 4 (`n = 3` octahedron case): exact 3-point equality + `4437 < 4500`. -/
private lemma planB_case_n3 {d : ℕ} (p : Fin 4 → ℝ) (y : Fin 4 → Fin d → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : p 0 + p 1 + p 2 + p 3 = 1)
    (hy_mean : ∀ c : Fin d, p 0 * y 0 c + p 1 * y 1 c + p 2 * y 2 c + p 3 * y 3 c = 0)
    (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1) (h13 : p 3 ≤ p 1)
    (hfloor_sum : ⌊(9 / 2 : ℝ) * p 0⌋₊ + ⌊(9 / 2 : ℝ) * p 1⌋₊ +
      ⌊(9 / 2 : ℝ) * p 2⌋₊ + ⌊(9 / 2 : ℝ) * p 3⌋₊ ≤ 1) :
    ∃ cp : Fin 4 → ℕ, cp 0 + cp 1 + cp 2 + cp 3 = 3 ∧
      normSq (fun c => ((cp 0 : ℝ) * y 0 c + (cp 1 : ℝ) * y 1 c +
          (cp 2 : ℝ) * y 2 c + (cp 3 : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) ≤
        (1 / (2 * ((3 : ℕ) : ℝ) - 1)) *
          (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
  let x0 := (9 / 2 : ℝ) * p 0; let x1 := (9 / 2 : ℝ) * p 1
  let x2 := (9 / 2 : ℝ) * p 2; let x3 := (9 / 2 : ℝ) * p 3
  have hx_sum : x0 + x1 + x2 + x3 = 9 / 2 := by dsimp only [x0, x1, x2, x3]; linarith
  have hx01 : x1 ≤ x0 := by dsimp only [x0, x1]; linarith
  have hx12 : x2 ≤ x1 := by dsimp only [x1, x2]; linarith
  have hx13 : x3 ≤ x1 := by dsimp only [x1, x3]; linarith
  have hf_le1 : ⌊x0⌋₊ + ⌊x1⌋₊ + ⌊x2⌋₊ + ⌊x3⌋₊ ≤ 1 := hfloor_sum
  have hf0_eq : ⌊x0⌋₊ = 1 ∧ ⌊x1⌋₊ = 0 ∧ ⌊x2⌋₊ = 0 ∧ ⌊x3⌋₊ = 0 := by
    have hgt : (9 / 2 : ℝ) < (⌊x0⌋₊ : ℝ) + ⌊x1⌋₊ + ⌊x2⌋₊ + ⌊x3⌋₊ + 4 := by
      linarith [Nat.lt_floor_add_one x0, Nat.lt_floor_add_one x1,
        Nat.lt_floor_add_one x2, Nat.lt_floor_add_one x3]
    have hsum_pos : 1 ≤ ⌊x0⌋₊ + ⌊x1⌋₊ + ⌊x2⌋₊ + ⌊x3⌋₊ := by
      by_contra h0
      have hz : ⌊x0⌋₊ + ⌊x1⌋₊ + ⌊x2⌋₊ + ⌊x3⌋₊ = 0 := by omega
      have h0R : (⌊x0⌋₊ : ℝ) + ⌊x1⌋₊ + ⌊x2⌋₊ + ⌊x3⌋₊ = 0 := by exact_mod_cast hz
      linarith
    have hle01 : ⌊x1⌋₊ ≤ ⌊x0⌋₊ := Nat.floor_mono hx01
    have hle12 : ⌊x2⌋₊ ≤ ⌊x1⌋₊ := Nat.floor_mono hx12
    have hle13 : ⌊x3⌋₊ ≤ ⌊x1⌋₊ := Nat.floor_mono hx13
    omega
  have hx0_lt2 : x0 < 2 := by
    have := Nat.lt_floor_add_one x0; rw [hf0_eq.1] at this; norm_num at this; linarith
  have hx1_lt1 : x1 < 1 := by
    have := Nat.lt_floor_add_one x1; rw [hf0_eq.2.1] at this; norm_num at this; linarith
  have hx2_lt1 : x2 < 1 := by
    have := Nat.lt_floor_add_one x2; rw [hf0_eq.2.2.1] at this; norm_num at this; linarith
  have hx3_lt1 : x3 < 1 := by
    have := Nat.lt_floor_add_one x3; rw [hf0_eq.2.2.2] at this; norm_num at this; linarith
  have hx0_gt32 : (3 / 2 : ℝ) < x0 := by linarith
  have hx01_gt52 : (5 / 2 : ℝ) < x0 + x1 := by linarith
  have hx1_gt56 : (5 / 6 : ℝ) < x1 := by linarith
  have hp0_pos : 0 < p 0 := by dsimp only [x0] at hx0_gt32; linarith
  have hp1_pos : 0 < p 1 := by dsimp only [x1] at hx1_gt56; linarith
  have hp01_pos : 0 < p 0 + p 1 := by linarith
  let r : ℝ := p 0 / (p 0 + p 1)
  have hr0 : 0 ≤ r := div_nonneg (le_of_lt hp0_pos) (le_of_lt hp01_pos)
  have hr1 : r ≤ 1 := (div_le_one hp01_pos).mpr (by linarith)
  have hr_eq_x : r = x0 / (x0 + x1) := by
    dsimp only [r, x0, x1]; field_simp [ne_of_gt hp01_pos]
  have hr_gt : (3 / 5 : ℝ) < r := by
    rw [hr_eq_x, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hr_lt : r < (12 / 17 : ℝ) := by
    rw [hr_eq_x, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let W0 : ℝ := (9 * (p 0 + p 1) - 4) / 5
  let W1 : ℝ := 9 * p 2 / 5
  let W2 : ℝ := 9 * p 3 / 5
  have hW0_gt : (1 / 5 : ℝ) < W0 := by dsimp only [W0, x0, x1] at *; linarith
  have hW0_nn : 0 ≤ W0 := by linarith only [hW0_gt]
  have hW1_nn : 0 ≤ W1 := by dsimp only [W1]; linarith [hp_nn 2]
  have hW2_nn : 0 ≤ W2 := by dsimp only [W2]; linarith [hp_nn 3]
  have hW_sum : W0 + W1 + W2 = 1 := by dsimp only [W0, W1, W2]; linarith
  have hsave_ge : (4 / 153 : ℝ) ≤ (1 / 5 : ℝ) * (p 0 * p 1 / (p 0 + p 1)) := by
    have hstep1 : x0 * (9 / 2 - x0) / (9 / 2 + 2 * x0) ≤ x0 * x1 / (x0 + x1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hid : x0 * x1 * (9 / 2 + 2 * x0) - x0 * (9 / 2 - x0) * (x0 + x1) =
          x0 ^ 2 * (3 * x1 - (9 / 2 - x0)) := by ring
      have hnn : 0 ≤ x0 ^ 2 * (3 * x1 - (9 / 2 - x0)) := mul_nonneg (sq_nonneg x0) (by linarith)
      linarith
    have hstep2 : (10 / 17 : ℝ) ≤ x0 * (9 / 2 - x0) / (9 / 2 + 2 * x0) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hfac : 17 * (x0 * (9 / 2 - x0)) - 10 * (9 / 2 + 2 * x0) =
          (2 - x0) * (17 * x0 - 45 / 2) := by ring
      have hpos : 0 < (2 - x0) * (17 * x0 - 45 / 2) := mul_pos (by linarith) (by linarith)
      linarith
    have hscale : p 0 * p 1 / (p 0 + p 1) = (2 / 9 : ℝ) * (x0 * x1 / (x0 + x1)) := by
      dsimp only [x0, x1]; field_simp [ne_of_gt hp01_pos]
    rw [hscale]; linarith only [hstep1, hstep2]
  let ybar : Fin d → ℝ := fun c => (p 0 * y 0 c + p 1 * y 1 c) / (p 0 + p 1)
  have hybar_r : ∀ c : Fin d, ybar c = r * y 0 c + (1 - r) * y 1 c := by
    intro c; dsimp only [ybar, r]; field_simp [ne_of_gt hp01_pos]; ring
  let u0 : Fin d → ℝ := fun c => (3 * ybar c + 0 * y 2 c + 0 * y 3 c) / 3
  let u1 : Fin d → ℝ := fun c => (2 * ybar c + 1 * y 2 c + 0 * y 3 c) / 3
  let u2 : Fin d → ℝ := fun c => (2 * ybar c + 0 * y 2 c + 1 * y 3 c) / 3
  have hstar3_eq :
      W0 * normSq u0 + W1 * normSq u1 + W2 * normSq u2 =
        (1 / 5 : ℝ) * ((p 0 + p 1) * normSq ybar + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
    unfold normSq
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    dsimp only [W0, W1, W2, u0, u1, u2]
    have hm0 : (p 0 + p 1) * ybar c = p 0 * y 0 c + p 1 * y 1 c := by
      dsimp only [ybar]; field_simp [ne_of_gt hp01_pos]
    have hp23 : p 2 + p 3 = 1 - (p 0 + p 1) := by linarith only [hp_sum]
    have hy23 : p 2 * y 2 c + p 3 * y 3 c = -(p 0 + p 1) * ybar c := by linarith only [hy_mean c, hm0]
    calc (9 * (p 0 + p 1) - 4) / 5 * ((3 * ybar c + 0 * y 2 c + 0 * y 3 c) / 3) ^ 2 +
          9 * p 2 / 5 * ((2 * ybar c + 1 * y 2 c + 0 * y 3 c) / 3) ^ 2 +
          9 * p 3 / 5 * ((2 * ybar c + 0 * y 2 c + 1 * y 3 c) / 3) ^ 2
        = (1 / 5 : ℝ) * ((9 * (p 0 + p 1) - 4 + 4 * (p 2 + p 3)) * (ybar c) ^ 2 +
            4 * ybar c * (p 2 * y 2 c + p 3 * y 3 c) + p 2 * (y 2 c) ^ 2 + p 3 * (y 3 c) ^ 2) := by
          ring
      _ = (1 / 5 : ℝ) * ((p 0 + p 1) * (ybar c) ^ 2 + p 2 * (y 2 c) ^ 2 + p 3 * (y 3 c) ^ 2) := by
          rw [hp23, hy23]; ring
  obtain ⟨m0lo, m0hi, θ0, h0lo_le, h0hi_le, hθ0_nn, hθ0_lt1, hθ0_def, hsp0_eq⟩ :=
    split_1d_unbiased (by norm_num : 1 ≤ 3) r hr0 hr1 3 0 0 (y 0) (y 1) (y 2) (y 3)
  obtain ⟨m1lo, m1hi, θ1, h1lo_le, h1hi_le, hθ1_nn, hθ1_lt1, _, hsp1_eq⟩ :=
    split_1d_unbiased (by norm_num : 1 ≤ 3) r hr0 hr1 2 1 0 (y 0) (y 1) (y 2) (y 3)
  obtain ⟨m2lo, m2hi, θ2, h2lo_le, h2hi_le, hθ2_nn, hθ2_lt1, _, hsp2_eq⟩ :=
    split_1d_unbiased (by norm_num : 1 ≤ 3) r hr0 hr1 2 0 1 (y 0) (y 1) (y 2) (y 3)
  have hθ0_bound : θ0 * (1 - θ0) < 4 / 25 := by
    have h := n3_theta0_bound hr_gt hr_lt
    dsimp only at h
    have hdef : θ0 = (3 : ℝ) * r - (⌊(3 : ℝ) * r⌋₊ : ℝ) := by simpa using hθ0_def
    rw [hdef]; exact h
  have hθ1_le : θ1 * (1 - θ1) ≤ 1 / 4 := quad_quarter θ1
  have hθ2_le : θ2 * (1 - θ2) ≤ 1 / 4 := quad_quarter θ2
  have hsplit_overhead :
      W0 * (θ0 * (1 - θ0) / ((3 : ℕ) : ℝ) ^ 2) + W1 * (θ1 * (1 - θ1) / ((3 : ℕ) : ℝ) ^ 2) +
        W2 * (θ2 * (1 - θ2) / ((3 : ℕ) : ℝ) ^ 2) ≤ 29 / 1125 := by
    have h1 : W0 * (θ0 * (1 - θ0)) ≤ W0 * (4 / 25) :=
      mul_le_mul_of_nonneg_left (le_of_lt hθ0_bound) hW0_nn
    have h2 : W1 * (θ1 * (1 - θ1)) ≤ W1 * (1 / 4) := mul_le_mul_of_nonneg_left hθ1_le hW1_nn
    have h3 : W2 * (θ2 * (1 - θ2)) ≤ W2 * (1 / 4) := mul_le_mul_of_nonneg_left hθ2_le hW2_nn
    have h9 : (((3 : ℕ) : ℝ) ^ 2) = 9 := by norm_num
    rw [h9]
    linarith only [h1, h2, h3, hW0_gt, hW_sum]
  have hu0_eq : normSq (fun c => (((3 : ℕ) : ℝ) * (r * y 0 c + (1 - r) * y 1 c) +
      ((0 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) = normSq u0 := by
    congr 1; ext c; dsimp only [u0]; rw [hybar_r c]; norm_num
  have hu1_eq : normSq (fun c => (((2 : ℕ) : ℝ) * (r * y 0 c + (1 - r) * y 1 c) +
      ((1 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) = normSq u1 := by
    congr 1; ext c; dsimp only [u1]; rw [hybar_r c]; norm_num
  have hu2_eq : normSq (fun c => (((2 : ℕ) : ℝ) * (r * y 0 c + (1 - r) * y 1 c) +
      ((0 : ℕ) : ℝ) * y 2 c + ((1 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) = normSq u2 := by
    congr 1; ext c; dsimp only [u2]; rw [hybar_r c]; norm_num
  rw [hu0_eq] at hsp0_eq
  rw [hu1_eq] at hsp1_eq
  rw [hu2_eq] at hsp2_eq
  have hmerge := merge_two_variance (p 0) (p 1) hp01_pos (y 0) (y 1)
  dsimp only at hmerge
  have hgap :
      W0 * (θ0 * (1 - θ0) / ((3 : ℕ) : ℝ) ^ 2) + W1 * (θ1 * (1 - θ1) / ((3 : ℕ) : ℝ) ^ 2) +
        W2 * (θ2 * (1 - θ2) / ((3 : ℕ) : ℝ) ^ 2) ≤ (1 / 5 : ℝ) * (p 0 * p 1 / (p 0 + p 1)) := by
    linarith only [hsplit_overhead, hsave_ge]
  have hmul := mul_le_mul_of_nonneg_right hgap (normSq_nonneg (fun c => y 0 c - y 1 c))
  have hT_eq : (1 / (2 * ((3 : ℕ) : ℝ) - 1)) *
      (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) =
      (1 / 5 : ℝ) *
      (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
    norm_num
  have h6_avg :
      W0 * ((1 - θ0) * normSq (fun c => ((m0lo : ℝ) * y 0 c + ((3 - m0lo : ℕ) : ℝ) * y 1 c +
          ((0 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) +
        θ0 * normSq (fun c => ((m0hi : ℝ) * y 0 c + ((3 - m0hi : ℕ) : ℝ) * y 1 c +
          ((0 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ))) +
      W1 * ((1 - θ1) * normSq (fun c => ((m1lo : ℝ) * y 0 c + ((2 - m1lo : ℕ) : ℝ) * y 1 c +
          ((1 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) +
        θ1 * normSq (fun c => ((m1hi : ℝ) * y 0 c + ((2 - m1hi : ℕ) : ℝ) * y 1 c +
          ((1 : ℕ) : ℝ) * y 2 c + ((0 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ))) +
      W2 * ((1 - θ2) * normSq (fun c => ((m2lo : ℝ) * y 0 c + ((2 - m2lo : ℕ) : ℝ) * y 1 c +
          ((0 : ℕ) : ℝ) * y 2 c + ((1 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ)) +
        θ2 * normSq (fun c => ((m2hi : ℝ) * y 0 c + ((2 - m2hi : ℕ) : ℝ) * y 1 c +
          ((0 : ℕ) : ℝ) * y 2 c + ((1 : ℕ) : ℝ) * y 3 c) / ((3 : ℕ) : ℝ))) ≤
      (1 / (2 * ((3 : ℕ) : ℝ) - 1)) *
        (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
    rw [hsp0_eq, hsp1_eq, hsp2_eq, hT_eq]
    linarith only [hstar3_eq, hmerge, hmul]
  rcases convex6_min_le hW0_nn hW1_nn hW2_nn hW_sum
      hθ0_nn (le_of_lt hθ0_lt1) hθ1_nn (le_of_lt hθ1_lt1) hθ2_nn (le_of_lt hθ2_lt1) h6_avg with
    h | h | h | h | h | h
  · exact ⟨![m0lo, 3 - m0lo, 0, 0], by change m0lo + (3 - m0lo) + 0 + 0 = 3; omega, h⟩
  · exact ⟨![m0hi, 3 - m0hi, 0, 0], by change m0hi + (3 - m0hi) + 0 + 0 = 3; omega, h⟩
  · exact ⟨![m1lo, 2 - m1lo, 1, 0], by change m1lo + (2 - m1lo) + 1 + 0 = 3; omega, h⟩
  · exact ⟨![m1hi, 2 - m1hi, 1, 0], by change m1hi + (2 - m1hi) + 1 + 0 = 3; omega, h⟩
  · exact ⟨![m2lo, 2 - m2lo, 0, 1], by change m2lo + (2 - m2lo) + 0 + 1 = 3; omega, h⟩
  · exact ⟨![m2hi, 2 - m2hi, 0, 1], by change m2hi + (2 - m2hi) + 0 + 1 = 3; omega, h⟩

/-- Standalone Plan B Subcase 2a (`n ≥ 4`): merge top two + 3-point Upward Star + 1D split. -/
private lemma planB_case_ge4 {d n : ℕ} (hn4 : 4 ≤ n)
    (p : Fin 4 → ℝ) (y : Fin 4 → Fin d → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : p 0 + p 1 + p 2 + p 3 = 1)
    (hy_mean : ∀ c : Fin d, p 0 * y 0 c + p 1 * y 1 c + p 2 * y 2 c + p 3 * y 3 c = 0)
    (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1) (h13 : p 3 ≤ p 1)
    (hfloor_sum : ∑ i : Fin 4, ⌊((n : ℝ) ^ 2 / ((n : ℝ) - 1)) * p i⌋₊ ≤ n - 2) :
    ∃ cp : Fin 4 → ℕ, cp 0 + cp 1 + cp 2 + cp 3 = n ∧
      normSq (fun c => ((cp 0 : ℝ) * y 0 c + (cp 1 : ℝ) * y 1 c +
          (cp 2 : ℝ) * y 2 c + (cp 3 : ℝ) * y 3 c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) *
          (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
  have hn : 2 ≤ n := by omega
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let S : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) - 1)
  have hS_pos : 0 < S := div_pos (sq_pos_of_pos hn_pos) hn1_pos
  let x0 := S * p 0; let x1 := S * p 1; let x2 := S * p 2; let x3 := S * p 3
  have hx_sum : x0 + x1 + x2 + x3 = S := by
    dsimp only [x0, x1, x2, x3]
    calc S * p 0 + S * p 1 + S * p 2 + S * p 3 = S * (p 0 + p 1 + p 2 + p 3) := by ring
      _ = S := by rw [hp_sum]; ring
  have hx01 : x1 ≤ x0 := mul_le_mul_of_nonneg_left h01 (le_of_lt hS_pos)
  have hx12 : x2 ≤ x1 := mul_le_mul_of_nonneg_left h12 (le_of_lt hS_pos)
  have hx13 : x3 ≤ x1 := mul_le_mul_of_nonneg_left h13 (le_of_lt hS_pos)
  have hx0_ge : S / 4 ≤ x0 := by linarith only [hx_sum, hx01, hx12, hx13]
  have hx0_lt : x0 < (n : ℝ) - 1 := by
    have hf0 : ⌊x0⌋₊ ≤ n - 2 :=
      le_trans (Finset.single_le_sum (f := fun i : Fin 4 => ⌊S * p i⌋₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))) hfloor_sum
    have hcast : ((⌊x0⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have hR : ((⌊x0⌋₊ + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌊x0⌋₊ + 1 ≤ n - 1)
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
      exact hR
    linarith only [hcast, Nat.lt_floor_add_one x0]
  have hSx0_pos : 0 < S - x0 := by
    have hgt : (n : ℝ) - 1 < S := by
      dsimp only [S]
      have hd : (n : ℝ) ^ 2 / ((n : ℝ) - 1) - ((n : ℝ) - 1) = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := by
        field_simp [ne_of_gt hn1_pos]; ring
      have hp : 0 < (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := div_pos h2n1_pos hn1_pos
      linarith only [hd, hp]
    linarith only [hx0_lt, hgt]
  have hx1_ge : S - x0 ≤ 3 * x1 := by linarith only [hx_sum, hx12, hx13]
  have hp0_pos : 0 < p 0 := by
    have hx0_pos : 0 < x0 := by linarith only [hS_pos, hx0_ge]
    exact pos_of_mul_pos_right hx0_pos (le_of_lt hS_pos)
  have hp1_pos : 0 < p 1 := by
    have hx1_pos : 0 < x1 := by linarith only [hSx0_pos, hx1_ge]
    exact pos_of_mul_pos_right hx1_pos (le_of_lt hS_pos)
  have hp01_pos : 0 < p 0 + p 1 := by linarith only [hp0_pos, hp1_pos]
  have hquad_pos := planB_quad_ge4 hn4 (p 0) (p 1) hp0_pos hp1_pos hx0_ge hx0_lt hx1_ge
  let r : ℝ := p 0 / (p 0 + p 1)
  have hr0 : 0 ≤ r := div_nonneg (le_of_lt hp0_pos) (le_of_lt hp01_pos)
  have hr1 : r ≤ 1 := (div_le_one hp01_pos).mpr (by linarith only [hp1_pos])
  let ybar : Fin d → ℝ := fun c => (p 0 * y 0 c + p 1 * y 1 c) / (p 0 + p 1)
  have hybar_r : ∀ c : Fin d, ybar c = r * y 0 c + (1 - r) * y 1 c := by
    intro c; dsimp only [ybar, r]; field_simp [ne_of_gt hp01_pos]; ring
  let phat : Fin 3 → ℝ := ![p 0 + p 1, p 2, p 3]
  let yhat : Fin 3 → Fin d → ℝ := ![ybar, y 2, y 3]
  have hphat_nn : ∀ i : Fin 3, 0 ≤ phat i := by
    intro i; fin_cases i
    · change 0 ≤ p 0 + p 1; linarith only [hp01_pos]
    · exact hp_nn 2
    · exact hp_nn 3
  have hphat_sum : ∑ i : Fin 3, phat i = 1 := by
    rw [Fin.sum_univ_three]
    change (p 0 + p 1) + p 2 + p 3 = 1; linarith only [hp_sum]
  have hyhat_mean : ∀ c : Fin d, ∑ i : Fin 3, phat i * yhat i c = 0 := by
    intro c
    rw [Fin.sum_univ_three]
    change (p 0 + p 1) * ybar c + p 2 * y 2 c + p 3 * y 3 c = 0
    have hm0 : (p 0 + p 1) * ybar c = p 0 * y 0 c + p 1 * y 1 c := by
      dsimp only [ybar]; field_simp [ne_of_gt hp01_pos]
    linarith only [hm0, hy_mean c]
  have hVhat :
      ∑ j : Fin 3, phat j * normSq (yhat j) =
        (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) -
          (p 0 * p 1 / (p 0 + p 1)) * normSq (fun c => y 0 c - y 1 c) := by
    rw [Fin.sum_univ_three]
    change (p 0 + p 1) * normSq ybar + p 2 * normSq (y 2) + p 3 * normSq (y 3) = _
    have hm := merge_two_variance (p 0) (p 1) hp01_pos (y 0) (y 1)
    dsimp only at hm; linarith only [hm]
  obtain ⟨cnt3, hcnt3_sum, hcnt3_bound⟩ := three_point_upward_star hn phat yhat hphat_nn hphat_sum hyhat_mean
  rw [Fin.sum_univ_three] at hcnt3_sum
  obtain ⟨mlo, mhi, θ, hmlo_le, hmhi_le, hθ_nn, hθ_lt1, _, hsplit_eq⟩ :=
    split_1d_unbiased (by omega : 1 ≤ n) r hr0 hr1 (cnt3 0) (cnt3 1) (cnt3 2)
      (y 0) (y 1) (y 2) (y 3)
  have hu_eq :
      normSq (fun c => ((cnt3 0 : ℝ) * (r * y 0 c + (1 - r) * y 1 c) +
          (cnt3 1 : ℝ) * y 2 c + (cnt3 2 : ℝ) * y 3 c) / (n : ℝ)) =
        normSq (fun c => (∑ j : Fin 3, (cnt3 j : ℝ) * yhat j c) / (n : ℝ)) := by
    congr 1; ext c; rw [Fin.sum_univ_three]
    change ((cnt3 0 : ℝ) * (r * y 0 c + (1 - r) * y 1 c) + (cnt3 1 : ℝ) * y 2 c + (cnt3 2 : ℝ) * y 3 c) / (n : ℝ) =
      ((cnt3 0 : ℝ) * ybar c + (cnt3 1 : ℝ) * y 2 c + (cnt3 2 : ℝ) * y 3 c) / (n : ℝ)
    rw [hybar_r c]
  rw [hu_eq] at hsplit_eq
  have hθ_le : θ * (1 - θ) ≤ 1 / 4 := quad_quarter θ
  have hdiff_c : θ * (1 - θ) / (n : ℝ) ^ 2 ≤
      (1 / (2 * (n : ℝ) - 1)) * (p 0 * p 1 / (p 0 + p 1)) := by
    have h1 : θ * (1 - θ) / (n : ℝ) ^ 2 ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have h4n2 : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by linarith only [hn2]
      rw [div_le_div_iff₀ hn2 h4n2]
      have hmul4 := mul_le_mul_of_nonneg_right hθ_le (le_of_lt h4n2)
      linarith only [hmul4]
    have h2 : 1 / (4 * (n : ℝ) ^ 2) ≤ (1 / (2 * (n : ℝ) - 1)) * (p 0 * p 1 / (p 0 + p 1)) := by
      have h3 := mul_le_mul_of_nonneg_left hquad_pos (div_nonneg zero_le_one (le_of_lt h2n1_pos))
      have h4 : (1 / (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) =
          1 / (4 * (n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt h2n1_pos]
      linarith only [h3, h4]
    linarith only [h1, h2]
  have hmul := mul_le_mul_of_nonneg_right hdiff_c (normSq_nonneg (fun c => y 0 c - y 1 c))
  rw [hVhat] at hcnt3_bound
  have hcomb :
      (1 - θ) * normSq (fun c => ((mlo : ℝ) * y 0 c + ((cnt3 0 - mlo : ℕ) : ℝ) * y 1 c +
          (cnt3 1 : ℝ) * y 2 c + (cnt3 2 : ℝ) * y 3 c) / (n : ℝ)) +
      θ * normSq (fun c => ((mhi : ℝ) * y 0 c + ((cnt3 0 - mhi : ℕ) : ℝ) * y 1 c +
          (cnt3 1 : ℝ) * y 2 c + (cnt3 2 : ℝ) * y 3 c) / (n : ℝ)) ≤
      (1 / (2 * (n : ℝ) - 1)) *
        (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) := by
    rw [hsplit_eq]
    linarith only [hcnt3_bound, hmul]
  rcases convex2_min_le hθ_nn (le_of_lt hθ_lt1) hcomb with hlo | hhi
  · exact ⟨![mlo, cnt3 0 - mlo, cnt3 1, cnt3 2],
      by change mlo + (cnt3 0 - mlo) + cnt3 1 + cnt3 2 = n; omega, hlo⟩
  · exact ⟨![mhi, cnt3 0 - mhi, cnt3 1, cnt3 2],
      by change mhi + (cnt3 0 - mhi) + cnt3 1 + cnt3 2 = n; omega, hhi⟩

/-- Core 4-point theorem (`m = 4`, ALL `n ≥ 2`, ALL `d : ℕ`). -/
private lemma four_point_bound {d n : ℕ} (hn : 2 ≤ n)
    (w : Fin 4 → ℝ) (u : Fin 4 → Fin d → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 4, w i = 1)
    (hmean : ∀ c : Fin d, ∑ i : Fin 4, w i * u i c = 0) :
    ∃ cnt : Fin 4 → ℕ, ∑ i : Fin 4, cnt i = n ∧
      normSq (fun c => (∑ j : Fin 4, (cnt j : ℝ) * u j c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) * ∑ j : Fin 4, w j * normSq (u j) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let S : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) - 1)
  have hS_pos : 0 < S := div_pos (sq_pos_of_pos hn_pos) hn1_pos
  let a : Fin 4 → ℕ := fun i => ⌊S * w i⌋₊
  by_cases hstar : n - 1 ≤ ∑ i : Fin 4, a i
  · obtain ⟨k, hk_le_a, hk_sum⟩ := exists_sub_counts 4 a (n - 1) hstar
    have hk_le : ∀ i : Fin 4, ((n : ℝ) - 1) * (k i : ℝ) ≤ (n : ℝ) ^ 2 * w i := by
      intro i
      have h1 : (k i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hk_le_a i
      have h2 : (a i : ℝ) ≤ S * w i := Nat.floor_le (mul_nonneg (le_of_lt hS_pos) (hw_nn i))
      have h3 : ((n : ℝ) - 1) * (k i : ℝ) ≤ ((n : ℝ) - 1) * (S * w i) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hn1_pos)
      have h4 : ((n : ℝ) - 1) * (S * w i) = (n : ℝ) ^ 2 * w i := by
        dsimp only [S]; field_simp [ne_of_gt hn1_pos]
      linarith
    obtain ⟨i0, hi0⟩ := upward_star_exists hn w u k hw_sum hmean hk_sum hk_le
    obtain ⟨hsum_cnt, hvec_cnt⟩ := inc_count_props k u i0
    refine ⟨fun j => if j = i0 then k j + 1 else k j, by omega, ?_⟩
    have heq : (fun c => (∑ j : Fin 4, ((if j = i0 then k j + 1 else k j : ℕ) : ℝ) * u j c) / (n : ℝ)) =
        (fun c => ((∑ j : Fin 4, (k j : ℝ) * u j c) + u i0 c) / (n : ℝ)) := by
      ext c; rw [hvec_cnt c]
    rw [heq]; exact hi0
  · have hsum_le : ∑ i : Fin 4, a i ≤ n - 2 := by omega
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2 : n = 2 := by omega
      subst hn2
      have hS4 : S = 4 := by dsimp only [S]; norm_num
      have h4 : ∑ i : Fin 4, (4 * w i) = 4 := by rw [← Finset.mul_sum, hw_sum, mul_one]
      have hex : ∃ i : Fin 4, 1 ≤ 4 * w i := by
        by_contra hall; push Not at hall
        have hlt4 : ∑ i : Fin 4, (4 * w i) < ∑ _i : Fin 4, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun i _ => hall i)
        simp at hlt4; linarith
      obtain ⟨i0, hi0⟩ := hex
      have ha_ge1 : 1 ≤ a i0 := by dsimp only [a]; rw [hS4]; exact Nat.le_floor hi0
      have hle_sum : a i0 ≤ ∑ i : Fin 4, a i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    obtain ⟨π, hbij, h01, h12, h13⟩ := exists_top_two_perm w
    let e := Equiv.ofBijective π hbij
    let p : Fin 4 → ℝ := fun i => w (e i)
    let y : Fin 4 → Fin d → ℝ := fun i => u (e i)
    have hp_nn : ∀ i, 0 ≤ p i := fun i => hw_nn (e i)
    have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
      have h := Equiv.sum_comp e w
      rw [hw_sum, Fin.sum_univ_four] at h; exact h
    have hy_mean : ∀ c : Fin d, p 0 * y 0 c + p 1 * y 1 c + p 2 * y 2 c + p 3 * y 3 c = 0 := by
      intro c
      have h := Equiv.sum_comp e (fun i => w i * u i c)
      rw [hmean c, Fin.sum_univ_four] at h; exact h
    have hV_eq :
        p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3) =
          ∑ j : Fin 4, w j * normSq (u j) := by
      have h := Equiv.sum_comp e (fun j => w j * normSq (u j))
      rw [Fin.sum_univ_four] at h; exact h
    have hfloor_sum : ∑ i : Fin 4, ⌊S * p i⌋₊ ≤ n - 2 := by
      have h := Equiv.sum_comp e a
      simpa [a, p] using h.symm ▸ hsum_le
    suffices hperm : ∃ cp : Fin 4 → ℕ, cp 0 + cp 1 + cp 2 + cp 3 = n ∧
        normSq (fun c => ((cp 0 : ℝ) * y 0 c + (cp 1 : ℝ) * y 1 c +
            (cp 2 : ℝ) * y 2 c + (cp 3 : ℝ) * y 3 c) / (n : ℝ)) ≤
          (1 / (2 * (n : ℝ) - 1)) *
            (p 0 * normSq (y 0) + p 1 * normSq (y 1) + p 2 * normSq (y 2) + p 3 * normSq (y 3)) by
      obtain ⟨cp, hcp_sum, hcp_bound⟩ := hperm
      refine ⟨fun j => cp (e.symm j), ?_, ?_⟩
      · have h := Equiv.sum_comp e.symm cp
        rw [h, Fin.sum_univ_four]
        exact hcp_sum
      · rw [← hV_eq]
        have hvec : ∀ c : Fin d,
            ∑ j : Fin 4, ((cp (e.symm j) : ℕ) : ℝ) * u j c =
              (cp 0 : ℝ) * y 0 c + (cp 1 : ℝ) * y 1 c + (cp 2 : ℝ) * y 2 c + (cp 3 : ℝ) * y 3 c := by
          intro c
          have h := Equiv.sum_comp e (fun j => (cp (e.symm j) : ℝ) * u j c)
          simp only [Equiv.symm_apply_apply] at h
          rw [Fin.sum_univ_four] at h; exact h.symm
        simpa [hvec] using hcp_bound
    by_cases hn4 : 4 ≤ n
    · exact planB_case_ge4 hn4 p y hp_nn hp_sum hy_mean h01 h12 h13 hfloor_sum
    · have hn_eq3 : n = 3 := by omega
      subst hn_eq3
      have hS92 : S = 9 / 2 := by dsimp only [S]; norm_num
      rw [Fin.sum_univ_four, hS92] at hfloor_sum
      exact planB_case_n3 p y hp_nn hp_sum hy_mean h01 h12 h13 hfloor_sum

private lemma pad_to_four {N d : ℕ} (s' : Finset (Fin N)) (p' : Fin N → ℝ)
    (y : Fin N → Fin d → ℝ) (V : ℝ)
    (hcard : s'.card ≤ 4) (hp_nn : ∀ k ∈ s', 0 ≤ p' k) (hp_sum : ∑ k ∈ s', p' k = 1)
    (hmean : ∀ c : Fin d, ∑ k ∈ s', p' k * y k c = 0)
    (hvar : ∑ k ∈ s', p' k * normSq (y k) ≤ V) :
    ∃ (idx : Fin 4 → Fin N) (w : Fin 4 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 4, w i = 1) ∧
      (∀ c : Fin d, ∑ i : Fin 4, w i * y (idx i) c = 0) ∧
      (∑ i : Fin 4, w i * normSq (y (idx i)) ≤ V) := by
  have hne : s'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hp_sum; simp at hp_sum
  obtain ⟨k0, hk0⟩ := hne
  let L : List (Fin N) := s'.toList
  have hL_len : L.length = s'.card := Finset.length_toList s'
  have hL_nodup : L.Nodup := Finset.nodup_toList s'
  have hL_mem : ∀ k, k ∈ L ↔ k ∈ s' := fun k => Finset.mem_toList
  let idx : Fin 4 → Fin N := fun i => if h : i.1 < L.length then L[i.1]'h else k0
  let w : Fin 4 → ℝ := fun i => if h : i.1 < L.length then p' (L[i.1]'h) else 0
  have hsum_transfer : ∀ F : Fin N → ℝ,
      ∑ i : Fin 4, w i * F (idx i) = ∑ k ∈ s', p' k * F k := by
    intro F
    have hsplit : ∑ i : Fin 4, w i * F (idx i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.1 < L.length), w i * F (idx i) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro i _ hnot
      have hge : ¬ i.1 < L.length := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [w, hge]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => L[i.1]'(Finset.mem_filter.mp hi).2) ?_ ?_ ?_ ?_
    · intro i hi
      exact (hL_mem _).mp (List.getElem_mem (Finset.mem_filter.mp hi).2)
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
    · intro k hk
      have hmemL : k ∈ L := (hL_mem k).mpr hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmemL
      have hj4 : j < 4 := by omega
      exact ⟨⟨j, hj4⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      simp [w, idx, hlt]
  refine ⟨idx, w, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [w]
    split_ifs with hlt
    · exact hp_nn _ ((hL_mem _).mp (List.getElem_mem hlt))
    · exact le_refl 0
  · have h := hsum_transfer (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hp_sum]
  · intro c
    rw [hsum_transfer (fun k => y k c), hmean c]
  · rw [hsum_transfer (fun k => normSq (y k))]
    exact hvar

/-- Theorem 1 (Exact All-n Upper Bound for d ≤ 3): for every d ≤ 3, n ≥ 2, N ≥ 1. -/
theorem mean_selection_d3_upper {d n N : ℕ} (hd : d ≤ 3) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin n → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let y : Fin N → Fin d → ℝ := fun k c => x k c - meanVec x c
  let p0 : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  have hp0_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ p0 k :=
    fun _ _ => div_nonneg zero_le_one (le_of_lt hNpos)
  have hp0_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k = 1 := by
    simp only [p0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hNpos]
  have hp0_mean : ∀ c : Fin d, ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k * y k c = 0 := by
    intro c
    simp only [p0, y, ← Finset.mul_sum]
    rw [sum_centered_eq_zero hN x c, mul_zero]
  have hp0_var :
      ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k * normSq (y k) ≤ sqLoss x (meanVec x) := by
    apply le_of_eq
    unfold sqLoss normSq
    simp only [p0, y, ← Finset.mul_sum]
    ring
  obtain ⟨s', p', _, hs'card, hs'nn, hs'sum, hs'mean, hs'var⟩ :=
    MathStudio.Lib.SupportReduction.exists_sparse_weights y (fun k => normSq (y k))
      (sqLoss x (meanVec x)) N Finset.univ p0 (by simp) hp0_nn hp0_sum hp0_mean hp0_var
  obtain ⟨idx, w, hw_nn, hw_sum, hw_mean, hw_var⟩ :=
    pad_to_four s' p' y (sqLoss x (meanVec x)) (by omega) hs'nn hs'sum hs'mean hs'var
  obtain ⟨cnt, hcnt_sum, hcnt_bound⟩ :=
    four_point_bound hn w (fun i => y (idx i)) hw_nn hw_sum hw_mean
  obtain ⟨I, hI⟩ := exists_tuple_of_counts y 4 idx cnt hcnt_sum
  refine ⟨I, ?_⟩
  rw [sqLoss_eq_bias_variance hN x (tupleMean x I)]
  have htm_shift : ∀ c : Fin d,
      tupleMean x I c - meanVec x c = (∑ t : Fin n, y (I t) c) / (n : ℝ) := by
    intro c
    simp only [tupleMean, y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hn_pos]
  have hnorm_eq :
      normSq (fun c => tupleMean x I c - meanVec x c) =
        normSq (fun c => (∑ j : Fin 4, (cnt j : ℝ) * y (idx j) c) / (n : ℝ)) := by
    congr 1; ext c; rw [htm_shift c, hI c]
  rw [hnorm_eq]
  have hle1 :
      normSq (fun c => (∑ j : Fin 4, (cnt j : ℝ) * y (idx j) c) / (n : ℝ)) ≤
        (1 / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) := by
    have hmul := mul_le_mul_of_nonneg_left hw_var (div_nonneg zero_le_one (le_of_lt h2n1_pos))
    linarith
  have halg :
      ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) =
        sqLoss x (meanVec x) + (1 / (2 * (n : ℝ) - 1)) * sqLoss x (meanVec x) := by
    field_simp [ne_of_gt h2n1_pos]; ring
  linarith

end MathStudio.PS1B_PhaseTransition
