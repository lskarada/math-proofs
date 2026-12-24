import MathStudio.Lib.SupportReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open BigOperators Finset

namespace MathStudio.PS1C_LargeD_Simplex

/-! ### Exact Spec Definitions -/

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

/-! ### Section 0: Squared Norm Helpers & Bias-Variance Decomposition -/

private noncomputable def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, (v c) ^ 2

private noncomputable def innerProd {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, u c * v c

private lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun c _ => sq_nonneg (v c))

private lemma sqLoss_decomp {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x h = sqLoss x (meanVec x) + normSq (fun c => h c - meanVec x c) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold sqLoss normSq
  have hinner :
      ∑ k : Fin N, ∑ c : Fin d, (x k c - h c) ^ 2 =
        (∑ k : Fin N, ∑ c : Fin d, (x k c - meanVec x c) ^ 2) +
        (N : ℝ) * ∑ c : Fin d, (h c - meanVec x c) ^ 2 := by
    have hstep : ∀ k : Fin N, ∀ c : Fin d,
        (x k c - h c) ^ 2 =
          (x k c - meanVec x c) ^ 2 -
          2 * (h c - meanVec x c) * (x k c - meanVec x c) +
          (h c - meanVec x c) ^ 2 := fun k c => by ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross :
        ∑ k : Fin N, ∑ c : Fin d, 2 * (h c - meanVec x c) * (x k c - meanVec x c) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hm : (N : ℝ) * meanVec x c = ∑ k : Fin N, x k c := by
        unfold meanVec; exact mul_div_cancel₀ _ hNne
      rw [hm, sub_self, mul_zero]
    have hconst :
        ∑ _k : Fin N, ∑ c : Fin d, (h c - meanVec x c) ^ 2 =
          (N : ℝ) * ∑ c : Fin d, (h c - meanVec x c) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcross, sub_zero, hconst]
  rw [hinner, add_div, mul_div_cancel_left₀ _ hNne]

/-- Theorem 0: `meanVec x` achieves the global minimum `L_D*` of `sqLoss x h`. -/
theorem meanVec_minimizes_sqLoss {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) :
    sqLoss x (meanVec x) ≤ sqLoss x h := by
  rw [sqLoss_decomp hN x h]
  linarith [normSq_nonneg (fun c => h c - meanVec x c)]

/-! ### Section 1: Theorem 2 — Matching Regular d-Simplex Lower Bound (All d ≥ n ≥ 2) -/

/-- Theorem 2 (Matching Regular d-Simplex Lower Bound): for all `d ≥ n ≥ 2`. -/
theorem mean_selection_regSimplex_lower {d n : ℕ} (hn : 2 ≤ n) (hd : n ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin n → Fin N,
        (1 + ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  have hd2 : 2 ≤ d := le_trans hn hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let a : ℝ := (1 + Real.sqrt ((d : ℝ) + 1)) / (d : ℝ)
  have ha_sq : (d : ℝ) * a ^ 2 = 2 * a + 1 := by
    dsimp only [a]
    have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (le_of_lt hd1_pos)
    field_simp [ne_of_gt hd_pos]
    nlinarith [hsq]
  let x : Fin (d + 1) → Fin d → ℝ :=
    fun k c => if k.1 < d then (if k.1 = c.1 then 1 else 0) else a
  have hmean : ∀ c : Fin d, meanVec x c = (1 + a) / ((d : ℝ) + 1) := by
    intro c
    unfold meanVec
    have hsum : ∑ k : Fin (d + 1), x k c = 1 + a := by
      rw [Fin.sum_univ_castSucc]
      have hlast : x (Fin.last d) c = a := by simp [x]
      have hfirst : ∑ k : Fin d, x k.castSucc c = 1 := by
        have hrew : ∀ k : Fin d, x k.castSucc c = if k = c then (1 : ℝ) else 0 := by
          intro k
          simp only [x, Fin.val_castSucc, k.2, ↓reduceIte, Fin.ext_iff]
        simp_rw [hrew]
        simp
      rw [hfirst, hlast]
    rw [hsum, Nat.cast_add, Nat.cast_one]
  have hL : sqLoss x (meanVec x) = (d : ℝ) / ((d : ℝ) + 1) := by
    unfold sqLoss
    simp_rw [hmean]
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ c : Fin d, (x (Fin.last d) c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
        (d : ℝ) * (a - (1 + a) / ((d : ℝ) + 1)) ^ 2 := by
      have : ∀ c : Fin d, x (Fin.last d) c = a := fun _ => by simp [x]
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfirst_k : ∀ k : Fin d,
        ∑ c : Fin d, (x k.castSucc c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          (1 - (1 + a) / ((d : ℝ) + 1)) ^ 2 +
            ((d : ℝ) - 1) * ((1 + a) / ((d : ℝ) + 1)) ^ 2 := by
      intro k
      have hrew : ∀ c : Fin d,
          (x k.castSucc c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
            ((1 + a) / ((d : ℝ) + 1)) ^ 2 +
            if c = k then (1 - 2 * ((1 + a) / ((d : ℝ) + 1))) else 0 := by
        intro c
        by_cases hck : c = k
        · subst hck; simp only [x, Fin.val_castSucc, c.2, ↓reduceIte]; ring
        · have hne : k.1 ≠ c.1 := fun h => hck (Fin.ext h.symm)
          simp only [x, Fin.val_castSucc, k.2, ↓reduceIte, hne, hck]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hfirst_k, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_add, Nat.cast_one]
    have hnum : (d : ℝ) * ((1 - (1 + a) / ((d : ℝ) + 1)) ^ 2 +
          ((d : ℝ) - 1) * ((1 + a) / ((d : ℝ) + 1)) ^ 2) +
        (d : ℝ) * (a - (1 + a) / ((d : ℝ) + 1)) ^ 2 = (d : ℝ) := by
      have hd1ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1_pos
      field_simp [hd1ne]
      nlinarith [ha_sq]
    rw [hnum]
  refine ⟨d + 1, x, by omega, by rw [hL]; exact div_pos hd_pos hd1_pos, ?_⟩
  intro I
  rw [sqLoss_decomp (by omega : 1 ≤ d + 1) x (tupleMean x I), hL]
  let cnt : Fin (d + 1) → ℕ := fun k => (Finset.univ.filter (fun t : Fin n => I t = k)).card
  have hcnt_sum : ∑ k : Fin (d + 1), cnt k = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := I) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin (d + 1)))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  have hcnt_sum_split : (∑ c : Fin d, (cnt c.castSucc : ℝ)) + (cnt (Fin.last d) : ℝ) = (n : ℝ) := by
    have hR : (∑ k : Fin (d + 1), (cnt k : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_sum, hcnt_sum]
    rw [Fin.sum_univ_castSucc] at hR
    exact hR
  have htm : ∀ c : Fin d,
      tupleMean x I c = ((cnt c.castSucc : ℝ) + (cnt (Fin.last d) : ℝ) * a) / (n : ℝ) := by
    intro c
    unfold tupleMean
    congr 1
    have hrew : ∀ t : Fin n, x (I t) c =
        (if I t = c.castSucc then (1 : ℝ) else 0) + (if I t = Fin.last d then a else 0) := by
      intro t
      by_cases hlast : I t = Fin.last d
      · have hne : Fin.last d ≠ c.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [hlast]; simp [x, hne]
      · have hlt : (I t).1 < d := by
          have := (I t).2; have hne : (I t).1 ≠ d := fun h => hlast (Fin.ext h); omega
        by_cases hc : I t = c.castSucc
        · have hne_l : c.castSucc ≠ Fin.last d := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [hc]; simp [x, hne_l]
        · have hne : (I t).1 ≠ c.1 := fun h => hc (Fin.ext h)
          simp only [hlast, hc, ↓reduceIte, x, hlt, hne, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    have h1 : (∑ t : Fin n, if I t = c.castSucc then (1 : ℝ) else 0) = (cnt c.castSucc : ℝ) := by
      simp [cnt]
    have h2 : (∑ t : Fin n, if I t = Fin.last d then a else 0) = (cnt (Fin.last d) : ℝ) * a := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
  have hns : normSq (fun c => tupleMean x I c - meanVec x c) =
      ((∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - (n : ℝ) ^ 2 / ((d : ℝ) + 1)) / (n : ℝ) ^ 2 := by
    unfold normSq
    simp_rw [htm, hmean]
    let μ : ℝ := (n : ℝ) * (1 + a) / ((d : ℝ) + 1)
    have hstep : ∀ c : Fin d,
        (((cnt c.castSucc : ℝ) + (cnt (Fin.last d) : ℝ) * a) / (n : ℝ) - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          ((cnt c.castSucc : ℝ) ^ 2 + 2 * ((cnt (Fin.last d) : ℝ) * a - μ) * (cnt c.castSucc : ℝ) +
            ((cnt (Fin.last d) : ℝ) * a - μ) ^ 2) / (n : ℝ) ^ 2 := by
      intro c
      dsimp only [μ]
      field_simp [ne_of_gt hn_pos, ne_of_gt hd1_pos]
      ring
    simp_rw [hstep, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    have hnum_eq :
        (∑ x : Fin d, (cnt x.castSucc : ℝ) ^ 2) +
            2 * ((cnt (Fin.last d) : ℝ) * a - μ) * (∑ c : Fin d, (cnt c.castSucc : ℝ)) +
            (d : ℝ) * ((cnt (Fin.last d) : ℝ) * a - μ) ^ 2 =
          (∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - (n : ℝ) ^ 2 / ((d : ℝ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      have hS : ∑ c : Fin d, (cnt c.castSucc : ℝ) = (n : ℝ) - (cnt (Fin.last d) : ℝ) := by linarith
      rw [hS]
      dsimp only [μ]
      have hd1ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1_pos
      have hcross : 2 * ((cnt (Fin.last d) : ℝ) * a - (n : ℝ) * (1 + a) / ((d : ℝ) + 1)) *
            ((n : ℝ) - (cnt (Fin.last d) : ℝ)) +
          (d : ℝ) * ((cnt (Fin.last d) : ℝ) * a - (n : ℝ) * (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          (cnt (Fin.last d) : ℝ) ^ 2 - (n : ℝ) ^ 2 / ((d : ℝ) + 1) := by
        let cd : ℝ := (cnt (Fin.last d) : ℝ)
        change 2 * (cd * a - (n : ℝ) * (1 + a) / ((d : ℝ) + 1)) * ((n : ℝ) - cd) +
            (d : ℝ) * (cd * a - (n : ℝ) * (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          cd ^ 2 - (n : ℝ) ^ 2 / ((d : ℝ) + 1)
        field_simp [hd1ne]
        calc (cd * a * ((d : ℝ) + 1) - (n : ℝ) * (1 + a)) *
              (2 * ((d : ℝ) + 1) * ((n : ℝ) - cd) +
                (d : ℝ) * (cd * a * ((d : ℝ) + 1) - (n : ℝ) * (1 + a)))
            = ((d : ℝ) * a ^ 2 - 2 * a - 1) * (cd * ((d : ℝ) + 1) - (n : ℝ)) ^ 2 +
                ((d : ℝ) + 1) * (cd ^ 2 * ((d : ℝ) + 1) - (n : ℝ) ^ 2) := by ring
          _ = ((d : ℝ) + 1) * (cd ^ 2 * ((d : ℝ) + 1) - (n : ℝ) ^ 2) := by rw [ha_sq]; ring
      linarith
    rw [hnum_eq]; ring
  rw [hns]
  have hsq_ge : (n : ℝ) ≤ ∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2 := by
    have h1 : ∀ k : Fin (d + 1), (cnt k : ℝ) ≤ (cnt k : ℝ) ^ 2 := by
      intro k
      have hk : cnt k ≤ cnt k * cnt k := Nat.le_mul_self (cnt k)
      have hkR : (cnt k : ℝ) ≤ ((cnt k * cnt k : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_mul, ← sq] at hkR
      exact hkR
    calc (n : ℝ) = ∑ k : Fin (d + 1), (cnt k : ℝ) := by rw [← Nat.cast_sum, hcnt_sum]
      _ ≤ ∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2 := Finset.sum_le_sum (fun k _ => h1 k)
  have hlb : ((n : ℝ) - (n : ℝ) ^ 2 / ((d : ℝ) + 1)) / (n : ℝ) ^ 2 ≤
      ((∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - (n : ℝ) ^ 2 / ((d : ℝ) + 1)) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
  have halg : (1 + ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * ((d : ℝ) / ((d : ℝ) + 1)) =
      (d : ℝ) / ((d : ℝ) + 1) + ((n : ℝ) - (n : ℝ) ^ 2 / ((d : ℝ) + 1)) / (n : ℝ) ^ 2 := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos, ne_of_gt hn_pos]
  linarith

/-! ### Section 2: Support Reduction Wrapper (Reusing `MathStudio.Lib.SupportReduction`) -/

private lemma reduce_to_simplex_support {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ (idx : Fin (d + 1) → Fin N) (p : Fin (d + 1) → ℝ),
      (∀ i, 0 ≤ p i) ∧
      (∑ i : Fin (d + 1), p i = 1) ∧
      (∀ c : Fin d, ∑ i : Fin (d + 1), p i * (x (idx i) c - meanVec x c) = 0) ∧
      (∑ i : Fin (d + 1), p i * normSq (fun c => x (idx i) c - meanVec x c) ≤
        sqLoss x (meanVec x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let y : Fin N → Fin d → ℝ := fun k c => x k c - meanVec x c
  let p0 : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  have hp0_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ p0 k :=
    fun _ _ => div_nonneg zero_le_one (le_of_lt hNpos)
  have hp0_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k = 1 := by
    simp [p0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNne]
  have hp0_mean : ∀ c : Fin d, ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k * y k c = 0 := by
    intro c
    simp only [p0, y, one_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (N : ℝ) * meanVec x c = ∑ k : Fin N, x k c := by
      unfold meanVec; exact mul_div_cancel₀ _ hNne
    rw [hm, sub_self, mul_zero]
  have hp0_obj : ∑ k ∈ (Finset.univ : Finset (Fin N)), p0 k * normSq (y k) ≤ sqLoss x (meanVec x) := by
    apply le_of_eq
    unfold sqLoss normSq
    simp only [p0, y, ← Finset.mul_sum, div_eq_inv_mul, mul_one]
  obtain ⟨s', p', _, hs'_card, hs'_nn, hs'_sum, hs'_mean, hs'_obj⟩ :=
    MathStudio.Lib.SupportReduction.exists_sparse_weights y (fun k => normSq (y k))
      (sqLoss x (meanVec x)) N Finset.univ p0 (by simp) hp0_nn hp0_sum hp0_mean hp0_obj
  let e : Fin s'.card ≃ s' := s'.equivFin.symm
  let k0 : Fin N := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let idx : Fin (d + 1) → Fin N := fun i => if h : i.1 < s'.card then (e ⟨i.1, h⟩).1 else k0
  let p : Fin (d + 1) → ℝ := fun i => if h : i.1 < s'.card then p' (e ⟨i.1, h⟩).1 else 0
  have hsum_eq : ∀ F : Fin N → ℝ,
      ∑ i : Fin (d + 1), p i * F (idx i) = ∑ k ∈ s', p' k * F k := by
    intro F
    have hsub : ∑ i : Fin (d + 1), p i * F (idx i) =
        ∑ j : Fin s'.card, p' (e j).1 * F (e j).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (d + 1) => i.1 < s'.card)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ i.1 < s'.card),
          p i * F (idx i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [p, (Finset.mem_filter.mp hi).2])
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin s'.card))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hs'_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi => by simp [p, idx, (Finset.mem_filter.mp hi).2])
    rw [hsub, Equiv.sum_comp e (fun k : s' => p' k.1 * F k.1)]
    exact Finset.sum_coe_sort s' (fun k => p' k * F k)
  refine ⟨idx, p, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [p]; split_ifs with h
    · exact hs'_nn _ (e ⟨i.1, h⟩).2
    · exact le_refl 0
  · have h1 : ∑ i : Fin (d + 1), p i = ∑ k ∈ s', p' k := by
      simpa [mul_one] using hsum_eq (fun _ => 1)
    exact h1.trans hs'_sum
  · intro c
    exact (hsum_eq (fun k => y k c)).trans (hs'_mean c)
  · exact le_trans (le_of_eq (hsum_eq (fun k => normSq (y k)))) hs'_obj

/-! ### Section 3: Case 1 — Heavy Vertex (`p_max^2 ≥ 1 / d`, valid for all `d ≥ 9 * n^2`) -/

/-- Exact finite i.i.d. expectation identity (zero measure theory):
for any `v₀ : Fin d → ℝ` and probability distribution `q` on `Fin m` with mean `μ`,
the `q^r`-weighted average of `‖v₀ + ∑_{t < r} y (J t)‖²` equals
`‖v₀ + r μ‖² + r (∑ j, q j ‖y j‖² - ‖μ‖²)`. -/
private lemma finite_iid_normSq {m d : ℕ} (q : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (hq_sum : ∑ j : Fin m, q j = 1) :
    ∀ (r : ℕ) (v₀ : Fin d → ℝ),
      let μ : Fin d → ℝ := fun c => ∑ j : Fin m, q j * y j c
      ∑ J : Fin r → Fin m, (∏ t : Fin r, q (J t)) *
          normSq (fun c => v₀ c + ∑ t : Fin r, y (J t) c) =
        normSq (fun c => v₀ c + (r : ℝ) * μ c) +
          (r : ℝ) * ((∑ j : Fin m, q j * normSq (y j)) - normSq μ) := by
  intro r
  induction r with
  | zero =>
    intro v₀
    dsimp only
    simp [normSq]
  | succ r ih =>
    intro v₀
    dsimp only
    let μ : Fin d → ℝ := fun c => ∑ j : Fin m, q j * y j c
    have hsplit :
        ∑ J : Fin (r + 1) → Fin m, (∏ t : Fin (r + 1), q (J t)) *
            normSq (fun c => v₀ c + ∑ t : Fin (r + 1), y (J t) c) =
          ∑ j : Fin m, q j * ∑ J' : Fin r → Fin m, (∏ t : Fin r, q (J' t)) *
            normSq (fun c => (v₀ c + y j c) + ∑ t : Fin r, y (J' t) c) := by
      let e : (Fin (r + 1) → Fin m) ≃ (Fin m × (Fin r → Fin m)) :=
        { toFun := fun J => (J 0, fun t => J t.succ)
          invFun := fun p => Fin.cons (α := fun _ => Fin m) p.1 p.2
          left_inv := fun J => by
            ext t; refine Fin.cases ?_ ?_ t <;> simp
          right_inv := fun p => by
            ext <;> simp }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      change (∏ t : Fin (r + 1), q (Fin.cons (α := fun _ => Fin m) j J' t)) *
          normSq (fun c => v₀ c + ∑ t : Fin (r + 1), y (Fin.cons (α := fun _ => Fin m) j J' t) c) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hv : (fun c => v₀ c + ∑ t : Fin (r + 1), y (Fin.cons (α := fun _ => Fin m) j J' t) c) =
          (fun c => (v₀ c + y j c) + ∑ t : Fin r, y (J' t) c) := by
        ext c; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      rw [hv, mul_assoc]
    rw [hsplit]
    have hstep : ∀ j : Fin m,
        ∑ J' : Fin r → Fin m, (∏ t : Fin r, q (J' t)) *
            normSq (fun c => (v₀ c + y j c) + ∑ t : Fin r, y (J' t) c) =
          normSq (fun c => (v₀ c + y j c) + (r : ℝ) * μ c) +
            (r : ℝ) * ((∑ k : Fin m, q k * normSq (y k)) - normSq μ) :=
      fun j => ih (fun c => v₀ c + y j c)
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    have h1 :
        ∑ j : Fin m, q j * normSq (fun c => (v₀ c + y j c) + (r : ℝ) * μ c) =
          normSq (fun c => v₀ c + ((r + 1 : ℕ) : ℝ) * μ c) +
            ((∑ j : Fin m, q j * normSq (y j)) - normSq μ) := by
      unfold normSq
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have htot : ∑ j : Fin m, ∑ c : Fin d, q j * (y j c) ^ 2 =
          ∑ c : Fin d, ∑ j : Fin m, q j * (y j c) ^ 2 := Finset.sum_comm
      rw [htot, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hsq : ∀ j : Fin m,
          q j * ((v₀ c + y j c) + (r : ℝ) * μ c) ^ 2 =
            q j * (v₀ c + (r : ℝ) * μ c) ^ 2 +
            2 * (v₀ c + (r : ℝ) * μ c) * (q j * y j c) +
            q j * (y j c) ^ 2 := fun j => by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum, one_mul, ← Finset.mul_sum]
      have hμc : ∑ j : Fin m, q j * y j c = μ c := rfl
      rw [hμc, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1, Nat.cast_add, Nat.cast_one]
    ring

/-- Finite averaging lemma: if nonnegative weights summing to `> 0` have weighted average `≤ T`,
some element achieves `≤ T`. -/
private lemma exists_le_of_weighted_sum_le {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (T : ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i : ι, w i)
    (havg : ∑ i : ι, w i * f i ≤ (∑ i : ι, w i) * T) :
    ∃ i : ι, f i ≤ T := by
  by_contra h
  push Not at h
  have hlt : (∑ i : ι, w i) * T < ∑ i : ι, w i * f i := by
    have hpos_i : ∃ i₀ : ι, 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos (fun i _ => hall i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_i
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (h i)) (hw_nn i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
  linarith

/-- Standalone pure-real Case 1 algebra (Lemma 1.2 + Lemma 1.3): zero Finset/Fin context so
every `nlinarith` runs in milliseconds. -/
private lemma case1_ratio_bound {d n : ℕ} (hn : 2 ≤ n) (hd : 9 * n ^ 2 ≤ d)
    {p0 : ℝ} (hp0_pos : 0 < p0) (hp0_lt1 : p0 < 1) (hp0_sq : 1 / (d : ℝ) ≤ p0 ^ 2) :
    let B : ℕ → ℝ := fun K => ((K : ℝ) - (n : ℝ) * p0) ^ 2 - ((n : ℝ) - (K : ℝ)) * p0
    let aK : ℕ → ℝ := fun K => ((n : ℝ) - (K : ℝ)) / ((n : ℝ) ^ 2 * (1 - p0))
    ∃ (Ks : ℕ) (θ : ℝ),
      Ks < n ∧ 0 ≤ θ ∧ θ < 1 ∧
      (1 - θ) * B Ks + θ * B (Ks + 1) = 0 ∧
      (1 - θ) * aK Ks + θ * aK (Ks + 1) ≤ ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ)) := by
  intro B aK
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdn_ge : 9 * (n : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith
  have h1mp0_pos : 0 < 1 - p0 := by linarith
  let x0 : ℝ := (n : ℝ) * p0
  have hx0_nn : 0 ≤ x0 := mul_nonneg (le_of_lt hn_pos) (le_of_lt hp0_pos)
  have hx0_lt : x0 < (n : ℝ) := by dsimp only [x0]; nlinarith
  let kf : ℕ := ⌊x0⌋₊
  have hkf_lt : kf < n := by
    have : (kf : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le hx0_nn) hx0_lt
    exact_mod_cast this
  have hB_kf : B kf ≤ 0 := by
    let r : ℝ := x0 - (kf : ℝ)
    have hr0 : 0 ≤ r := by dsimp only [r, kf]; linarith [Nat.floor_le hx0_nn]
    have hr1 : r < 1 := by dsimp only [r, kf]; linarith [Nat.lt_floor_add_one x0]
    have hx_eq : (n : ℝ) * p0 = (kf : ℝ) + r := by dsimp only [r, x0]; ring
    have hnB : (n : ℝ) * B kf = (n : ℝ) * r ^ 2 - ((n : ℝ) - (kf : ℝ)) * ((kf : ℝ) + r) := by
      dsimp only [B]; rw [← hx_eq]
      have hp0_eq : p0 = ((n : ℝ) * p0) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      nth_rw 2 [hp0_eq]; field_simp [ne_of_gt hn_pos]; ring
    have hnB_le : (n : ℝ) * B kf ≤ 0 := by
      rw [hnB]
      by_cases hk0 : kf = 0
      · rw [hk0]; push_cast
        have hfac : (n : ℝ) * r ^ 2 - ((n : ℝ) - 0) * (0 + r) = (n : ℝ) * r * (r - 1) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hn_pos) hr0) (by linarith)
      · have hk1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (by omega : 1 ≤ kf)
        have hkn1 : (kf : ℝ) ≤ (n : ℝ) - 1 := by
          have : (kf : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkf_lt
          linarith
        have h1 : 0 ≤ ((n : ℝ) - 1 - (kf : ℝ)) * ((kf : ℝ) - 1 + r) :=
          mul_nonneg (by linarith) (by linarith)
        have h2 : (r - 1) * ((n : ℝ) * r + (n : ℝ) - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
        nlinarith
    nlinarith
  let S_good : Finset ℕ := (Finset.range n).filter (fun K => B K ≤ 0)
  have hS_ne : S_good.Nonempty :=
    ⟨kf, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkf_lt, hB_kf⟩⟩
  let Ks : ℕ := S_good.max' hS_ne
  have hKs_mem : Ks ∈ S_good := Finset.max'_mem S_good hS_ne
  have hKs_lt : Ks < n := Finset.mem_range.mp (Finset.mem_filter.mp hKs_mem).1
  have hB_Ks : B Ks ≤ 0 := (Finset.mem_filter.mp hKs_mem).2
  have hB_Ks1 : 0 < B (Ks + 1) := by
    by_cases hlast : Ks + 1 = n
    · rw [hlast]; dsimp only [B]; push_cast
      have : (n : ℝ) - (n : ℝ) * p0 = (n : ℝ) * (1 - p0) := by ring
      rw [sub_self, zero_mul, sub_zero, this]
      exact sq_pos_of_pos (mul_pos hn_pos h1mp0_pos)
    · by_contra hle; push Not at hle
      have hmem : Ks + 1 ∈ S_good :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have hle' := Finset.le_max' S_good (Ks + 1) hmem
      omega
  have hdiff_pos : 0 < B (Ks + 1) - B Ks := by linarith
  let θ : ℝ := (-B Ks) / (B (Ks + 1) - B Ks)
  have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hdiff_pos)
  have hθ_lt1 : θ < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
  have hB_cancel : (1 - θ) * B Ks + θ * B (Ks + 1) = 0 := by
    dsimp only [θ]; field_simp [ne_of_gt hdiff_pos]; ring
  refine ⟨Ks, θ, hKs_lt, hθ_nn, hθ_lt1, hB_cancel, ?_⟩
  let u : ℝ := (Ks : ℝ) - x0
  have hdiff_u : B (Ks + 1) - B Ks = 2 * u + 1 + p0 := by
    dsimp only [B, u, x0]; push_cast; ring
  have h2u_pos : 0 < 2 * u + 1 + p0 := by linarith
  have hut : u + θ = (u ^ 2 + u + ((n : ℝ) - x0) * p0) / (2 * u + 1 + p0) := by
    dsimp only [θ]
    rw [hdiff_u]
    have hBu : B Ks = u ^ 2 - ((n : ℝ) - x0 - u) * p0 := by dsimp only [B, u, x0]; ring
    rw [hBu]
    rw [eq_div_iff (ne_of_gt h2u_pos), add_mul, div_mul_cancel₀ _ (ne_of_gt h2u_pos)]
    ring
  have hnx_pos : 0 < (n : ℝ) - x0 := by
    have : (n : ℝ) - x0 = (n : ℝ) * (1 - p0) := by dsimp only [x0]; ring
    rw [this]; exact mul_pos hn_pos h1mp0_pos
  have hcomb_eq : (1 - θ) * aK Ks + θ * aK (Ks + 1) =
      (1 / (n : ℝ)) * (1 - (u + θ) / ((n : ℝ) - x0)) := by
    dsimp only [aK, u, x0]; push_cast
    have hnx_ne : (n : ℝ) - (n : ℝ) * p0 ≠ 0 := ne_of_gt hnx_pos
    field_simp [ne_of_gt hn_pos, ne_of_gt h1mp0_pos, hnx_ne]; ring
  have htarget_eq : ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ)) =
      (1 / (n : ℝ)) * (1 - ((n : ℝ) - 1) / (d : ℝ)) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hn_pos]; ring
  rw [hcomb_eq, htarget_eq]
  suffices hsav : ((n : ℝ) - 1) / (d : ℝ) ≤ (u + θ) / ((n : ℝ) - x0) by
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one (le_of_lt hn_pos))
  rw [hut, div_div]
  by_cases hKs0 : Ks = 0
  · have hu0 : u = -x0 := by dsimp only [u]; rw [hKs0]; simp
    have hnum0 : u ^ 2 + u + ((n : ℝ) - x0) * p0 = ((n : ℝ) - 1) * (n : ℝ) * p0 ^ 2 := by
      rw [hu0]; dsimp only [x0]; ring
    have hden0 : (2 * u + 1 + p0) * ((n : ℝ) - x0) =
        (n : ℝ) * ((1 - (2 * (n : ℝ) - 1) * p0) * (1 - p0)) := by
      rw [hu0]; dsimp only [x0]; ring
    rw [hnum0, hden0]
    have hfac_pos : 0 < 1 - (2 * (n : ℝ) - 1) * p0 := by
      have : 2 * u + 1 + p0 = 1 - (2 * (n : ℝ) - 1) * p0 := by rw [hu0]; dsimp only [x0]; ring
      linarith
    have hfac_le1 : (1 - (2 * (n : ℝ) - 1) * p0) * (1 - p0) ≤ 1 := by
      have h1 : 1 - (2 * (n : ℝ) - 1) * p0 ≤ 1 := by nlinarith only [hnR, hp0_pos]
      have h2 : 1 - p0 ≤ 1 := by linarith only [hp0_pos]
      nlinarith only [h1, h2, hfac_pos, h1mp0_pos]
    have hden_pos : 0 < (n : ℝ) * ((1 - (2 * (n : ℝ) - 1) * p0) * (1 - p0)) :=
      mul_pos hn_pos (mul_pos hfac_pos h1mp0_pos)
    rw [div_le_div_iff₀ hd_pos hden_pos]
    have hdp0 : 1 ≤ (d : ℝ) * p0 ^ 2 := by linarith only [(div_le_iff₀ hd_pos).mp hp0_sq]
    have hstep1 : ((n : ℝ) - 1) * ((n : ℝ) * ((1 - (2 * (n : ℝ) - 1) * p0) * (1 - p0))) ≤
        ((n : ℝ) - 1) * (n : ℝ) := by
      have h1 : (n : ℝ) * ((1 - (2 * (n : ℝ) - 1) * p0) * (1 - p0)) ≤ (n : ℝ) := by
        nlinarith only [hn_pos, hfac_le1]
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [hnR])
    have hstep2 : ((n : ℝ) - 1) * (n : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) * ((d : ℝ) * p0 ^ 2) := by
      have := mul_le_mul_of_nonneg_left hdp0 (show 0 ≤ ((n : ℝ) - 1) * (n : ℝ) by nlinarith only [hnR])
      linarith only [this]
    linarith only [hstep1, hstep2]
  · have hKs1 : 1 ≤ Ks := by omega
    by_cases hu_nn : 0 ≤ u
    · have hx_gt13 : (1 / 3 : ℝ) < x0 := by
        by_cases hx1 : x0 ≤ 1
        · have hB1 : B 1 ≤ 0 := by
            by_cases hK1 : Ks = 1
            · rw [← hK1]; exact hB_Ks
            · have hK2 : (2 : ℝ) ≤ (Ks : ℝ) := by exact_mod_cast (by omega : 2 ≤ Ks)
              have hB0 : B 0 ≤ 0 := by
                dsimp only [B]; push_cast
                have : (0 - (n : ℝ) * p0) ^ 2 - ((n : ℝ) - 0) * p0 = x0 * (x0 - 1) := by
                  dsimp only [x0]; ring
                rw [this]
                exact mul_nonpos_of_nonneg_of_nonpos hx0_nn (by linarith only [hx1])
              have hid : ((Ks : ℝ) - 1) * B 0 + B Ks - (Ks : ℝ) * B 1 = (Ks : ℝ) * ((Ks : ℝ) - 1) := by
                dsimp only [B]; push_cast; ring
              nlinarith only [hK2, hB0, hB_Ks, hid]
          dsimp only [B] at hB1; push_cast at hB1
          have hlt : x0 ^ 2 - 3 * x0 + 1 < 0 := by
            dsimp only [x0]; nlinarith only [hB1, hp0_pos, hnR]
          by_contra hle; push Not at hle
          have : 0 < x0 ^ 2 - 3 * x0 + 1 := by nlinarith only [hle, hx0_nn]
          linarith only [hlt, this]
        · push Not at hx1; linarith only [hx1]
      have hp0_gt : 1 < 3 * (n : ℝ) * p0 := by dsimp only [x0] at hx_gt13; linarith only [hx_gt13]
      have hden_pos : 0 < (2 * u + 1 + p0) * ((n : ℝ) - x0) := mul_pos h2u_pos hnx_pos
      rw [div_le_div_iff₀ hd_pos hden_pos]
      by_cases hu_half : (1 / 2 : ℝ) ≤ u
      · have hden_le : (2 * u + 1 + p0) * ((n : ℝ) - x0) ≤ 2 * (u + 1) * (n : ℝ) := by
          have h1 : 2 * u + 1 + p0 ≤ 2 * (u + 1) := by linarith only [hp0_lt1]
          have h2 : (n : ℝ) - x0 ≤ (n : ℝ) := by linarith only [hx0_nn]
          nlinarith only [h1, h2, h2u_pos, hnx_pos]
        have hnum_ge : u * (u + 1) ≤ u ^ 2 + u + ((n : ℝ) - x0) * p0 := by
          nlinarith only [mul_pos hnx_pos hp0_pos]
        have hstep1 : ((n : ℝ) - 1) * ((2 * u + 1 + p0) * ((n : ℝ) - x0)) ≤
            2 * ((n : ℝ) - 1) * (n : ℝ) * (u + 1) := by
          have := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ (n : ℝ) - 1 by linarith only [hnR])
          linarith only [this]
        have hstep2 : 2 * ((n : ℝ) - 1) * (n : ℝ) * (u + 1) ≤ (d : ℝ) * (u * (u + 1)) := by
          have h4 : 2 * ((n : ℝ) - 1) * (n : ℝ) ≤ (d : ℝ) * u := by
            nlinarith only [hnR, hdn_ge, hu_half]
          nlinarith only [h4, hu_half]
        have hstep3 : (d : ℝ) * (u * (u + 1)) ≤ (d : ℝ) * (u ^ 2 + u + ((n : ℝ) - x0) * p0) :=
          mul_le_mul_of_nonneg_left hnum_ge (le_of_lt hd_pos)
        linarith only [hstep1, hstep2, hstep3]
      · push Not at hu_half
        have hden_le : (2 * u + 1 + p0) * ((n : ℝ) - x0) ≤ 3 * ((n : ℝ) - x0) :=
          mul_le_mul_of_nonneg_right (by linarith only [hu_half, hp0_lt1]) (le_of_lt hnx_pos)
        have hnum_ge : ((n : ℝ) - x0) * p0 ≤ u ^ 2 + u + ((n : ℝ) - x0) * p0 := by
          nlinarith only [hu_nn]
        have hprod : 3 * ((n : ℝ) - 1) ≤ (d : ℝ) * p0 := by
          have h1 : 3 * (n : ℝ) * (3 * ((n : ℝ) - 1)) ≤ 3 * (n : ℝ) * ((d : ℝ) * p0) := by
            have h2 : 9 * (n : ℝ) * ((n : ℝ) - 1) ≤ (d : ℝ) := by nlinarith only [hnR, hdn_ge]
            have h3 : (d : ℝ) * 1 ≤ (d : ℝ) * (3 * (n : ℝ) * p0) :=
              mul_le_mul_of_nonneg_left (le_of_lt hp0_gt) (le_of_lt hd_pos)
            linarith only [h2, h3]
          nlinarith only [h1, hn_pos]
        have hstep1 : ((n : ℝ) - 1) * ((2 * u + 1 + p0) * ((n : ℝ) - x0)) ≤
            3 * ((n : ℝ) - 1) * ((n : ℝ) - x0) := by
          have := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ (n : ℝ) - 1 by linarith only [hnR])
          linarith only [this]
        have hstep2 : 3 * ((n : ℝ) - 1) * ((n : ℝ) - x0) ≤ (d : ℝ) * (((n : ℝ) - x0) * p0) := by
          have := mul_le_mul_of_nonneg_right hprod (le_of_lt hnx_pos)
          linarith only [this]
        have hstep3 : (d : ℝ) * (((n : ℝ) - x0) * p0) ≤ (d : ℝ) * (u ^ 2 + u + ((n : ℝ) - x0) * p0) :=
          mul_le_mul_of_nonneg_left hnum_ge (le_of_lt hd_pos)
        linarith only [hstep1, hstep2, hstep3]
    · push Not at hu_nn
      let r : ℝ := -u
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hr_lt1 : r < 1 := by
        have hkf_le : kf ≤ Ks := Finset.le_max' S_good kf
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkf_lt, hB_kf⟩)
        have hkf_leR : (kf : ℝ) ≤ (Ks : ℝ) := by exact_mod_cast hkf_le
        have hx_lt : x0 < (kf : ℝ) + 1 := Nat.lt_floor_add_one x0
        dsimp only [r, u]; linarith
      let a_s : ℝ := (Ks : ℝ) - 1
      let b_s : ℝ := (n : ℝ) - 1 - (Ks : ℝ)
      have ha_nn : 0 ≤ a_s := by
        have : (1 : ℝ) ≤ (Ks : ℝ) := by exact_mod_cast hKs1
        dsimp only [a_s]; linarith
      have hb_nn : 0 ≤ b_s := by
        have : (Ks : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hKs_lt
        dsimp only [b_s]; linarith
      have hden_pos : 0 < (2 * u + 1 + p0) * ((n : ℝ) - x0) := mul_pos h2u_pos hnx_pos
      have hx_kr : x0 = (Ks : ℝ) + r := by dsimp only [r, u]; ring
      have hp0_eq : p0 = ((Ks : ℝ) + r) / (n : ℝ) := by
        dsimp only [x0] at hx_kr; field_simp [ne_of_gt hn_pos]; linarith
      have hsos :
          ((n : ℝ) + 1) * ((n : ℝ) * (u ^ 2 + u + ((n : ℝ) - x0) * p0)) -
            (n : ℝ) * ((2 * u + 1 + p0) * ((n : ℝ) - x0)) =
          (a_s ^ 2 + 2 * a_s) * (1 - r) ^ 2 +
          (b_s ^ 2 + 2 * b_s) * (r ^ 2 + 2 * r) +
          2 * a_s * b_s * r ^ 2 +
          a_s * b_s * (a_s + b_s + 3) := by
        have hu_eq : u = -r := by dsimp only [r]; ring
        have hn_ab : (n : ℝ) = a_s + b_s + 2 := by dsimp only [a_s, b_s]; ring
        have hK_a : (Ks : ℝ) = a_s + 1 := by dsimp only [a_s]; ring
        rw [hu_eq, hx_kr, hp0_eq]
        field_simp [ne_of_gt hn_pos]
        rw [hn_ab, hK_a]
        ring
      have hsos_nn : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) * (u ^ 2 + u + ((n : ℝ) - x0) * p0)) -
          (n : ℝ) * ((2 * u + 1 + p0) * ((n : ℝ) - x0)) := by
        rw [hsos]; positivity
      have hbound_n1 : (2 * u + 1 + p0) * ((n : ℝ) - x0) ≤
          ((n : ℝ) + 1) * (u ^ 2 + u + ((n : ℝ) - x0) * p0) := by
        nlinarith only [hsos_nn, hn_pos]
      rw [div_le_div_iff₀ hd_pos hden_pos]
      have hd_ge_n2 : ((n : ℝ) - 1) * ((n : ℝ) + 1) ≤ (d : ℝ) := by nlinarith only [hnR, hdn_ge]
      have hnum_nn : 0 ≤ u ^ 2 + u + ((n : ℝ) - x0) * p0 := by
        nlinarith only [hbound_n1, hden_pos, hn_pos]
      have h1 : ((n : ℝ) - 1) * ((2 * u + 1 + p0) * ((n : ℝ) - x0)) ≤
          ((n : ℝ) - 1) * (((n : ℝ) + 1) * (u ^ 2 + u + ((n : ℝ) - x0) * p0)) :=
        mul_le_mul_of_nonneg_left hbound_n1 (by linarith only [hnR])
      have h2 : (((n : ℝ) - 1) * ((n : ℝ) + 1)) * (u ^ 2 + u + ((n : ℝ) - x0) * p0) ≤
          (d : ℝ) * (u ^ 2 + u + ((n : ℝ) - x0) * p0) :=
        mul_le_mul_of_nonneg_right hd_ge_n2 hnum_nn
      linarith only [h1, h2]

/-- Case 1 (Lemma 1.1–1.3): If `∃ i₀, 1 / d ≤ (p i₀)^2` and `9 * n^2 ≤ d`, then some `n`-tuple
achieves `normSq ≤ ((d + 1 - n) / (d * n)) * V`. -/
private lemma case1_heavy_vertex {d n : ℕ} (hn : 2 ≤ n) (hd : 9 * n ^ 2 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (d + 1), p i = 1)
    (hmean : ∀ c : Fin d, ∑ i : Fin (d + 1), p i * y i c = 0)
    (hheavy : ∃ i₀ : Fin (d + 1), 1 / (d : ℝ) ≤ (p i₀) ^ 2) :
    ∃ I : Fin n → Fin (d + 1),
      normSq (fun c => (∑ t : Fin n, y (I t) c) / (n : ℝ)) ≤
        (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) *
          ∑ i : Fin (d + 1), p i * normSq (y i) := by
  obtain ⟨i₀, hi₀_sq⟩ := hheavy
  let V : ℝ := ∑ i : Fin (d + 1), p i * normSq (y i)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hp_nn i) (normSq_nonneg (y i)))
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdn_ge : 9 * (n : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by nlinarith
  have hρ_nn : 0 ≤ ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ)) :=
    div_nonneg (by nlinarith) (mul_pos hd_pos hn_pos).le
  by_cases hp0_one : p i₀ = 1
  · refine ⟨fun _ => i₀, ?_⟩
    have hy0 : ∀ c : Fin d, y i₀ c = 0 := by
      intro c
      have hrest : ∀ j : Fin (d + 1), j ≠ i₀ → p j = 0 := by
        intro j hj
        have hsum_er : ∑ k ∈ Finset.univ.erase i₀, p k = 0 := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp_nn k)).mp hsum_er j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hm := hmean c
      rw [← Finset.add_sum_erase Finset.univ (fun k => p k * y k c) (Finset.mem_univ i₀)] at hm
      have h0s : ∑ k ∈ Finset.univ.erase i₀, p k * y k c = 0 :=
        Finset.sum_eq_zero (fun k hk => by rw [hrest k (Finset.mem_erase.mp hk).1, zero_mul])
      rw [hp0_one, one_mul, h0s, add_zero] at hm
      exact hm
    have hns0 : normSq (fun c => (∑ _t : Fin n, y i₀ c) / (n : ℝ)) = 0 := by
      unfold normSq; simp [hy0]
    rw [hns0]
    exact mul_nonneg hρ_nn hV_nn
  · have hp0_pos : 0 < p i₀ := by
      by_contra hle; push Not at hle
      have hp0z : p i₀ = 0 := le_antisymm hle (hp_nn i₀)
      rw [hp0z] at hi₀_sq
      have : (0 : ℝ) < 1 / (d : ℝ) := div_pos zero_lt_one hd_pos
      nlinarith
    have hp0_le1 : p i₀ ≤ 1 := by
      have := Finset.single_le_sum (fun i _ => hp_nn i) (Finset.mem_univ i₀)
      linarith
    have hp0_lt1 : p i₀ < 1 := lt_of_le_of_ne hp0_le1 hp0_one
    have h1mp0_pos : 0 < 1 - p i₀ := by linarith
    let q : Fin (d + 1) → ℝ := fun j => if j = i₀ then 0 else p j / (1 - p i₀)
    have hq_nn : ∀ j, 0 ≤ q j := by
      intro j; dsimp only [q]; split_ifs
      · exact le_refl 0
      · exact div_nonneg (hp_nn j) (le_of_lt h1mp0_pos)
    have hq_sum : ∑ j : Fin (d + 1), q j = 1 := by
      rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)]
      have h0 : q i₀ = 0 := by simp [q]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, q j =
          (∑ j ∈ Finset.univ.erase i₀, p j) / (1 - p i₀) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j hj => by
          simp only [q, (Finset.mem_erase.mp hj).1, ↓reduceIte, div_eq_mul_inv])
      have hsum_er : ∑ j ∈ Finset.univ.erase i₀, p j = 1 - p i₀ := by
        have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
        linarith
      rw [h0, zero_add, hrest, hsum_er, div_self (ne_of_gt h1mp0_pos)]
    have hq_mean : ∀ c : Fin d, ∑ j : Fin (d + 1), q j * y j c = -(p i₀ / (1 - p i₀)) * y i₀ c := by
      intro c
      rw [← Finset.add_sum_erase Finset.univ (fun j => q j * y j c) (Finset.mem_univ i₀)]
      have h0 : q i₀ * y i₀ c = 0 := by simp [q]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, q j * y j c =
          (∑ j ∈ Finset.univ.erase i₀, p j * y j c) / (1 - p i₀) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j hj => by
          simp only [q, (Finset.mem_erase.mp hj).1, ↓reduceIte, div_eq_mul_inv]; ring)
      have hsum_er : ∑ j ∈ Finset.univ.erase i₀, p j * y j c = -(p i₀ * y i₀ c) := by
        have := Finset.add_sum_erase Finset.univ (fun j => p j * y j c) (Finset.mem_univ i₀)
        linarith [hmean c]
      rw [h0, zero_add, hrest, hsum_er]; ring
    have hq_var : ∑ j : Fin (d + 1), q j * normSq (y j) =
        (V - p i₀ * normSq (y i₀)) / (1 - p i₀) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => q j * normSq (y j)) (Finset.mem_univ i₀)]
      have h0 : q i₀ * normSq (y i₀) = 0 := by simp [q]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, q j * normSq (y j) =
          (∑ j ∈ Finset.univ.erase i₀, p j * normSq (y j)) / (1 - p i₀) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j hj => by
          simp only [q, (Finset.mem_erase.mp hj).1, ↓reduceIte, div_eq_mul_inv]; ring)
      have hsum_er : ∑ j ∈ Finset.univ.erase i₀, p j * normSq (y j) = V - p i₀ * normSq (y i₀) := by
        have := Finset.add_sum_erase Finset.univ (fun j => p j * normSq (y j)) (Finset.mem_univ i₀)
        dsimp only [V]; linarith
      rw [h0, zero_add, hrest, hsum_er]
    let B : ℕ → ℝ := fun K => ((K : ℝ) - (n : ℝ) * p i₀) ^ 2 - ((n : ℝ) - (K : ℝ)) * p i₀
    let aK : ℕ → ℝ := fun K => ((n : ℝ) - (K : ℝ)) / ((n : ℝ) ^ 2 * (1 - p i₀))
    let bK : ℕ → ℝ := fun K => B K / ((n : ℝ) ^ 2 * (1 - p i₀) ^ 2)
    have hE_exact : ∀ K : ℕ, K ≤ n →
        ∑ J : Fin (n - K) → Fin (d + 1), (∏ t : Fin (n - K), q (J t)) *
            normSq (fun c => ((K : ℝ) * y i₀ c + ∑ t : Fin (n - K), y (J t) c) / (n : ℝ)) =
          aK K * V + bK K * normSq (y i₀) := by
      intro K hKn
      have hscale : ∀ J : Fin (n - K) → Fin (d + 1),
          normSq (fun c => ((K : ℝ) * y i₀ c + ∑ t : Fin (n - K), y (J t) c) / (n : ℝ)) =
            (1 / (n : ℝ) ^ 2) * normSq (fun c => (K : ℝ) * y i₀ c + ∑ t : Fin (n - K), y (J t) c) := by
        intro J; unfold normSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => by ring)
      simp_rw [hscale, ← mul_assoc]
      have hpull : ∑ J : Fin (n - K) → Fin (d + 1),
            (∏ t : Fin (n - K), q (J t)) * (1 / (n : ℝ) ^ 2) *
              normSq (fun c => (K : ℝ) * y i₀ c + ∑ t : Fin (n - K), y (J t) c) =
          (1 / (n : ℝ) ^ 2) * ∑ J : Fin (n - K) → Fin (d + 1),
            (∏ t : Fin (n - K), q (J t)) *
              normSq (fun c => (K : ℝ) * y i₀ c + ∑ t : Fin (n - K), y (J t) c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun J _ => by ring)
      rw [hpull, finite_iid_normSq q y hq_sum (n - K) (fun c => (K : ℝ) * y i₀ c)]
      have hμ_ns : normSq (fun c => ∑ j : Fin (d + 1), q j * y j c) =
          (p i₀ / (1 - p i₀)) ^ 2 * normSq (y i₀) := by
        unfold normSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => by dsimp only; rw [hq_mean c]; ring)
      have hmean_ns : normSq (fun c => (K : ℝ) * y i₀ c +
            ((n - K : ℕ) : ℝ) * ∑ j : Fin (d + 1), q j * y j c) =
          (((K : ℝ) - (n : ℝ) * p i₀) / (1 - p i₀)) ^ 2 * normSq (y i₀) := by
        unfold normSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        dsimp only
        rw [hq_mean c, Nat.cast_sub hKn]
        have h1ne : 1 - p i₀ ≠ 0 := ne_of_gt h1mp0_pos
        have hlin : (K : ℝ) * y i₀ c + ((n : ℝ) - (K : ℝ)) * (-(p i₀ / (1 - p i₀)) * y i₀ c) =
            (((K : ℝ) - (n : ℝ) * p i₀) / (1 - p i₀)) * y i₀ c := by
          field_simp [h1ne]; ring
        rw [hlin]; ring
      rw [hmean_ns, hq_var, hμ_ns, Nat.cast_sub hKn]
      dsimp only [aK, bK, B]
      field_simp [ne_of_gt hn_pos, ne_of_gt h1mp0_pos]
      ring
    obtain ⟨Ks, θ, hKs_lt, hθ_nn, hθ_lt1, hB_cancel, hrat_le⟩ :=
      case1_ratio_bound hn hd hp0_pos hp0_lt1 hi₀_sq
    let padTuple : ∀ K : ℕ, K ≤ n → (Fin (n - K) → Fin (d + 1)) → (Fin n → Fin (d + 1)) :=
      fun K _ J t => if h : t.1 < K then i₀ else J ⟨t.1 - K, by omega⟩
    have hpad_sum : ∀ (K : ℕ) (hKn : K ≤ n) (J : Fin (n - K) → Fin (d + 1)) (c : Fin d),
        ∑ t : Fin n, y (padTuple K hKn J t) c = (K : ℝ) * y i₀ c + ∑ s : Fin (n - K), y (J s) c := by
      intro K hKn J c
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Fin n => t.1 < K)]
      have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < K),
          y (padTuple K hKn J t) c = (K : ℝ) * y i₀ c := by
        have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < K),
            y (padTuple K hKn J t) c = y i₀ c := by
          intro t ht; simp [padTuple, (Finset.mem_filter.mp ht).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun t : Fin n => t.1 < K)).card = K := by
          refine Finset.card_bij (fun t ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin K))
            (fun _ _ => Finset.mem_univ _)
            (fun t₁ _ t₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hKn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
            |> fun h => h.trans (by simp)
        exact_mod_cast hcard
      have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.1 < K),
          y (padTuple K hKn J t) c = ∑ s : Fin (n - K), y (J s) c := by
        refine Finset.sum_bij
          (fun t ht => (⟨t.1 - K, by have := t.2; have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (n - K)))
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ h => by
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have hv : t₁.1 - K = t₂.1 - K := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun s _ => ⟨⟨s.1 + K, by have := s.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [not_lt]; omega⟩, Fin.ext (by simp)⟩)
          (fun t ht => by simp [padTuple, (Finset.mem_filter.mp ht).2])
      rw [h1, h2]
    let T : ℝ := (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * V
    have hE0 := hE_exact Ks (le_of_lt hKs_lt)
    have hE1 := hE_exact (Ks + 1) (by omega)
    have hcomb_avg :
        (1 - θ) * (∑ J : Fin (n - Ks) → Fin (d + 1), (∏ t, q (J t)) *
          normSq (fun c => ((Ks : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ))) +
        θ * (∑ J : Fin (n - (Ks + 1)) → Fin (d + 1), (∏ t, q (J t)) *
          normSq (fun c => (((Ks + 1 : ℕ) : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ))) ≤ T := by
      rw [hE0, hE1]
      have hbcancel : (1 - θ) * bK Ks + θ * bK (Ks + 1) = 0 := by
        dsimp only [bK]
        have hrew : (1 - θ) * (B Ks / ((n : ℝ) ^ 2 * (1 - p i₀) ^ 2)) +
              θ * (B (Ks + 1) / ((n : ℝ) ^ 2 * (1 - p i₀) ^ 2)) =
            ((1 - θ) * B Ks + θ * B (Ks + 1)) / ((n : ℝ) ^ 2 * (1 - p i₀) ^ 2) := by ring
        rw [hrew, hB_cancel, zero_div]
      have hrew : (1 - θ) * (aK Ks * V + bK Ks * normSq (y i₀)) +
            θ * (aK (Ks + 1) * V + bK (Ks + 1) * normSq (y i₀)) =
          ((1 - θ) * aK Ks + θ * aK (Ks + 1)) * V +
            ((1 - θ) * bK Ks + θ * bK (Ks + 1)) * normSq (y i₀) := by ring
      rw [hrew, hbcancel, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right hrat_le hV_nn
    have hprod_sum : ∀ r : ℕ, ∑ J : Fin r → Fin (d + 1), ∏ t : Fin r, q (J t) = 1 := by
      intro r
      rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Fin (d + 1)) => q j)]
      simp [hq_sum]
    have hprod_nn : ∀ (r : ℕ) (J : Fin r → Fin (d + 1)), 0 ≤ ∏ t : Fin r, q (J t) :=
      fun r J => Finset.prod_nonneg (fun t _ => hq_nn (J t))
    by_cases hle0 :
        ∑ J : Fin (n - Ks) → Fin (d + 1), (∏ t, q (J t)) *
          normSq (fun c => ((Ks : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)) ≤ T
    · obtain ⟨J, hJ⟩ := exists_le_of_weighted_sum_le
        (fun J : Fin (n - Ks) → Fin (d + 1) => ∏ t, q (J t))
        (fun J => normSq (fun c => ((Ks : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)))
        T (hprod_nn _) (by rw [hprod_sum]; norm_num) (by rw [hprod_sum, one_mul]; exact hle0)
      refine ⟨padTuple Ks (le_of_lt hKs_lt) J, ?_⟩
      have heq : (fun c => (∑ t : Fin n, y (padTuple Ks (le_of_lt hKs_lt) J t) c) / (n : ℝ)) =
          (fun c => ((Ks : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)) := by
        ext c; rw [hpad_sum Ks (le_of_lt hKs_lt) J c]
      rw [heq]; exact hJ
    · have hle1 :
          ∑ J : Fin (n - (Ks + 1)) → Fin (d + 1), (∏ t, q (J t)) *
            normSq (fun c => (((Ks + 1 : ℕ) : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)) ≤ T := by
        push Not at hle0
        by_contra hgt1; push Not at hgt1
        have h1 : (1 - θ) * T < (1 - θ) * (∑ J : Fin (n - Ks) → Fin (d + 1), (∏ t, q (J t)) *
            normSq (fun c => ((Ks : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ))) :=
          mul_lt_mul_of_pos_left hle0 (by linarith only [hθ_lt1])
        have h2 : θ * T ≤ θ * (∑ J : Fin (n - (Ks + 1)) → Fin (d + 1), (∏ t, q (J t)) *
            normSq (fun c => (((Ks + 1 : ℕ) : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_of_lt hgt1) hθ_nn
        linarith only [h1, h2, hcomb_avg]
      obtain ⟨J, hJ⟩ := exists_le_of_weighted_sum_le
        (fun J : Fin (n - (Ks + 1)) → Fin (d + 1) => ∏ t, q (J t))
        (fun J => normSq (fun c => (((Ks + 1 : ℕ) : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)))
        T (hprod_nn _) (by rw [hprod_sum]; norm_num) (by rw [hprod_sum, one_mul]; exact hle1)
      refine ⟨padTuple (Ks + 1) (by omega) J, ?_⟩
      have heq : (fun c => (∑ t : Fin n, y (padTuple (Ks + 1) (by omega) J t) c) / (n : ℝ)) =
          (fun c => (((Ks + 1 : ℕ) : ℝ) * y i₀ c + ∑ t, y (J t) c) / (n : ℝ)) := by
        ext c; rw [hpad_sum (Ks + 1) (by omega) J c]
      rw [heq]; exact hJ

/-! ### Section 4A: Finite Geometric Bounds & Alternating Binomial Convolution -/

private lemma geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1mr]
  have hid : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hid]
  have : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

private lemma geom_sum1_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1mr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1mr)]
  have hstep : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) * (1 - r) ≤
      ∑ k ∈ Finset.range N, r ^ k := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, Finset.sum_range_succ]
      have hterm : ((k + 1 : ℕ) : ℝ) * r ^ k * (1 - r) - r ^ k =
          (k : ℝ) * r ^ k - ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by push_cast; ring
      -- Direct exact identity instead:
      have hexact : ∀ M : ℕ, (∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) * r ^ j) * (1 - r) =
          (∑ j ∈ Finset.range M, r ^ j) - (M : ℝ) * r ^ M := by
        intro M; induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul, ihm, Finset.sum_range_succ]; push_cast; ring
      rw [← Finset.sum_range_succ, ← add_mul, ← Finset.sum_range_succ, hexact (k + 1)]
      have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by positivity
      linarith
  have hg := geom_sum_le hr0 hr1 N
  have hg' : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) ≤ 1 := (le_div_iff₀ h1mr).mp hg
  calc (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) * (1 - r) ^ 2
      = ((∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) * (1 - r)) * (1 - r) := by ring
    _ ≤ (∑ k ∈ Finset.range N, r ^ k) * (1 - r) :=
        mul_le_mul_of_nonneg_right hstep (le_of_lt h1mr)
    _ ≤ 1 := hg'

private lemma geom_sum2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k ≤ (1 + r) / (1 - r) ^ 3 := by
  have h1mr : 0 < 1 - r := by linarith
  have hexact : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) * (1 - r) =
      (∑ k ∈ Finset.range N, (2 * ((k + 1 : ℕ) : ℝ) - 1) * r ^ k) - (N : ℝ) ^ 2 * r ^ N := by
    induction N with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, add_mul, ihm, Finset.sum_range_succ]; push_cast; ring
  have h1 : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) * (1 - r) ≤
      2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) - ∑ k ∈ Finset.range N, r ^ k := by
    rw [hexact]
    have hsplit : ∑ k ∈ Finset.range N, (2 * ((k + 1 : ℕ) : ℝ) - 1) * r ^ k =
        2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) - ∑ k ∈ Finset.range N, r ^ k := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsplit]
    have hnn : 0 ≤ (N : ℝ) ^ 2 * r ^ N := by positivity
    linarith
  -- Bound via 2 * ∑(k+1)r^k - ∑ r^k = ∑ (k+1) r^k + ∑ k r^k ≤ 1/(1-r)^2 + r/(1-r)^2 = (1+r)/(1-r)^2!
  have h2 : ∑ k ∈ Finset.range N, (2 * ((k + 1 : ℕ) : ℝ) - 1) * r ^ k ≤ (1 + r) / (1 - r) ^ 2 := by
    have hrew : ∑ k ∈ Finset.range N, (2 * ((k + 1 : ℕ) : ℝ) - 1) * r ^ k =
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) +
          ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
    rw [hrew]
    have htail : ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
      cases N with
      | zero => simp; positivity
      | succ M =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) =
            r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
        rw [hpull]
        calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k
            ≤ r * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left (geom_sum1_le hr0 hr1 M) hr0
          _ = r / (1 - r) ^ 2 := by ring
    have hg1 := geom_sum1_le hr0 hr1 N
    calc (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) + ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k
        ≤ 1 / (1 - r) ^ 2 + r / (1 - r) ^ 2 := add_le_add hg1 htail
      _ = (1 + r) / (1 - r) ^ 2 := by ring
  have hle : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) * (1 - r) ≤ (1 + r) / (1 - r) ^ 2 := by
    rw [hexact]
    have hnn : 0 ≤ (N : ℝ) ^ 2 * r ^ N := by positivity
    linarith
  rw [le_div_iff₀ (pow_pos h1mr 3)]
  have hle' := (le_div_iff₀ (sq_pos_of_pos h1mr)).mp hle
  linarith

private lemma geom_sum3_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ k ≤ (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  have h1mr : 0 < 1 - r := by linarith
  have hexact : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ k) * (1 - r) =
      (∑ k ∈ Finset.range N, (3 * ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ k) -
        (N : ℝ) ^ 3 * r ^ N := by
    induction N with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, add_mul, ihm, Finset.sum_range_succ]; push_cast; ring
  -- Rewrite 3(k+1)^2 - 3(k+1) + 1 = (k+1)^2 + 2 k (k+1) + k^2 = (k+1)^2 + 3 k^2 + ... no:
  -- 3(k+1)^2 - 3(k+1) + 1 = (k+1)^2 + k*(2k+1) = (k+1)^2 + 2*k^2 + k!
  -- Even cleaner: 3(k+1)^2 - 3(k+1) + 1 = (k+1)^2 + k^2 + k*(k+1)
  have hrew : ∑ k ∈ Finset.range N, (3 * ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ k =
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) +
      2 * (∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k) +
      (∑ k ∈ Finset.range N, (k : ℝ) * r ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  have hk2 : ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k ≤ r * (1 + r) / (1 - r) ^ 3 := by
    cases N with
    | zero => simp; positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
      have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) =
          r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull]
      calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k
          ≤ r * ((1 + r) / (1 - r) ^ 3) := mul_le_mul_of_nonneg_left (geom_sum2_le hr0 hr1 M) hr0
        _ = r * (1 + r) / (1 - r) ^ 3 := by ring
  have hk1 : ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
    cases N with
    | zero => simp; positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) =
          r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull]
      calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k
          ≤ r * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left (geom_sum1_le hr0 hr1 M) hr0
        _ = r / (1 - r) ^ 2 := by ring
  have hsum_le :
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ k) * (1 - r) ≤
        (1 + 4 * r + r ^ 2) / (1 - r) ^ 3 := by
    rw [hexact, hrew]
    have hnn : 0 ≤ (N : ℝ) ^ 3 * r ^ N := by positivity
    have hg2 := geom_sum2_le hr0 hr1 N
    have hcomb : (1 + r) / (1 - r) ^ 3 + 2 * (r * (1 + r) / (1 - r) ^ 3) + r / (1 - r) ^ 2 =
        (1 + 4 * r + r ^ 2) / (1 - r) ^ 3 := by
      field_simp [ne_of_gt h1mr]; ring
    linarith
  rw [le_div_iff₀ (pow_pos h1mr 4)]
  have hle' := (le_div_iff₀ (pow_pos h1mr 3)).mp hsum_le
  linarith

/-- Hockey-stick identity on `ℕ`: `∑ r ∈ range (j + 1), choose (b + r) r = choose (b + j + 1) j`. -/
private lemma hockey_stick (b j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), Nat.choose (b + r) r = Nat.choose (b + j + 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : b + (j + 1) + 1 = (b + j + 1) + 1 := by omega
    have h2 : b + (j + 1) = b + j + 1 := by omega
    rw [h1, h2]
    exact (Nat.choose_succ_succ (b + j + 1) j).symm

/-- Finite alternating binomial convolution, base case `b = 1`:
`∑ j ∈ range (k + 1), (-1)^j * choose a (k - j) = choose (a - 1) k` (for `1 ≤ a`). -/
private lemma alt_choose_b1 {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ) =
      (Nat.choose (a - 1) k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    have hshift : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (-1) * (Nat.choose a (k + 1 - (j + 1)) : ℝ) =
        -(∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : k + 1 - (j + 1) = k - j := by omega
      rw [this]; ring
    rw [hshift, ih]
    have hpas : Nat.choose a (k + 1) = Nat.choose (a - 1) k + Nat.choose (a - 1) (k + 1) := by
      cases a with
      | zero => omega
      | succ a' => simp [Nat.choose_succ_succ, add_comm]
    have hpasR : (Nat.choose a (k + 1) : ℝ) = (Nat.choose (a - 1) k : ℝ) + (Nat.choose (a - 1) (k + 1) : ℝ) := by
      exact_mod_cast hpas
    linarith

/-- Lemma 2.3(1): Finite alternating binomial convolution for all `1 ≤ b ≤ a` and `k : ℕ`:
`∑ j ∈ range (k + 1), (-1)^j * choose a (k - j) * choose (b + j - 1) j = choose (a - b) k`. -/
private lemma alt_choose_conv :
    ∀ (b a k : ℕ), 1 ≤ b → b ≤ a →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ) *
          (Nat.choose (b + j - 1) j : ℝ) = (Nat.choose (a - b) k : ℝ) := by
  intro b
  induction b with
  | zero => intro _ _ h0; omega
  | succ b ih =>
    intro a k _ hba
    cases b with
    | zero =>
      simp only [Nat.reduceAdd, add_tsub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one]
      exact alt_choose_b1 hba k
    | succ b' =>
      have hb1 : 1 ≤ b' + 1 := by omega
      have hba1 : b' + 1 ≤ a := by omega
      have hab_pos : 1 ≤ a - (b' + 1) := by omega
      have hstep1 := alt_choose_b1 hab_pos k
      have hsub_eq : a - (b' + 1) - 1 = a - (b' + 2) := by omega
      rw [hsub_eq] at hstep1
      rw [← hstep1]
      have hih : ∀ r ∈ Finset.range (k + 1),
          (Nat.choose (a - (b' + 1)) (k - r) : ℝ) =
            ∑ j ∈ Finset.range (k - r + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - r - j) : ℝ) *
              (Nat.choose (b' + 1 + j - 1) j : ℝ) :=
        fun r _ => (ih a (k - r) hb1 hba1).symm
      calc ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ) *
              (Nat.choose (b' + 1 + 1 + j - 1) j : ℝ)
          = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ) *
              (∑ r ∈ Finset.range (j + 1), (Nat.choose (b' + r) r : ℝ)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            congr 1
            have hhs := hockey_stick b' j
            have hidx : b' + 1 + 1 + j - 1 = b' + j + 1 := by omega
            rw [hidx, ← hhs, Nat.cast_sum]
        _ = ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ j * (Nat.choose a (k - j) : ℝ) * (Nat.choose (b' + r) r : ℝ) := by
            refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
        _ = ∑ t ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - t + 1),
              (-1 : ℝ) ^ (t + r) * (Nat.choose a (k - (t + r)) : ℝ) * (Nat.choose (b' + r) r : ℝ) := by
            -- Reindex by setting t = j - r (so j = t + r) using sigma sums
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij
              (fun (x : Σ _ : ℕ, ℕ) _ => ⟨x.1 - x.2, x.2⟩)
              (fun x hx => by
                simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
              (fun x₁ hx₁ x₂ hx₂ h => by
                rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
                simp at hx₁ hx₂ h
                have h1 : a₁ - b₁ = a₂ - b₂ := h.1
                have h2 : b₁ = b₂ := h.2
                exact Sigma.ext (by dsimp; omega) (heq_of_eq h2))
              (fun y hy => by
                simp only [Finset.mem_sigma, Finset.mem_range] at hy
                refine ⟨⟨y.1 + y.2, y.2⟩, ?_, ?_⟩
                · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                · simp)
              (fun x hx => by
                simp only [Finset.mem_sigma, Finset.mem_range] at hx
                have htr : x.1 - x.2 + x.2 = x.1 := by omega
                simp [htr])
        _ = ∑ t ∈ Finset.range (k + 1), (-1 : ℝ) ^ t *
              (∑ r ∈ Finset.range (k - t + 1), (-1 : ℝ) ^ r * (Nat.choose a (k - t - r) : ℝ) *
                (Nat.choose (b' + 1 + r - 1) r : ℝ)) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have h1 : k - (t + r) = k - t - r := by omega
            have h2 : b' + 1 + r - 1 = b' + r := by omega
            rw [h1, h2, pow_add]; ring
        _ = ∑ t ∈ Finset.range (k + 1), (-1 : ℝ) ^ t * (Nat.choose (a - (b' + 1)) (k - t) : ℝ) := by
            refine Finset.sum_congr rfl (fun t ht => by rw [← hih t ht])

/-! ### Section 4B: Elementary Symmetric Functions & Exact Finite Decomposition (Lemma 2.1) -/

private noncomputable def esymOn {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard k, ∏ i ∈ S, p i

private noncomputable def esym {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  esymOn Finset.univ p k

private noncomputable def powSum {m : ℕ} (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin m, (p i) ^ r

private noncomputable def TsymOn {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard k, (∑ a ∈ S, p a) * ∏ i ∈ S, p i

private noncomputable def Tsym {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  TsymOn Finset.univ p k

private noncomputable def gsym {m : ℕ} (γ : ℝ) (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  esym p k + γ * Tsym p k

private noncomputable def vecPow {m d : ℕ} (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (r : ℕ) : Fin d → ℝ :=
  fun c => ∑ i : Fin m, (p i) ^ r * y i c

private lemma esymOn_zero {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ) :
    esymOn s p 0 = 1 := by
  simp [esymOn]

private lemma TsymOn_zero {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ) :
    TsymOn s p 0 = 0 := by
  simp [TsymOn]

private lemma esymOn_nonneg {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) : 0 ≤ esymOn s p k :=
  Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun i _ => hp i))

private lemma esymOn_erase_succ {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ s) (k : ℕ) :
    esymOn s p (k + 1) = esymOn (s.erase i) p (k + 1) + p i * esymOn (s.erase i) p k := by
  unfold esymOn
  rw [← Finset.sum_filter_add_sum_filter_not (s.powersetCard (k + 1)) (fun S => i ∉ S)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S.erase i)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
      (fun S₁ hS₁ S₂ hS₂ h => by
        simp only [Finset.mem_filter, not_not] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not, Finset.mem_insert, true_or,
          and_true]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hT.1 (Finset.erase_subset i s)⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hiT, hT.2])
      (fun S hS => by
        simp only [Finset.mem_filter, not_not] at hS
        exact (Finset.mul_prod_erase S p hS.2).symm)

private lemma esymOn_erase_eq {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ s) (k : ℕ) :
    esymOn (s.erase i) p k =
      ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * esymOn s p (k - r) * (p i) ^ r := by
  induction k with
  | zero => simp [esymOn_zero]
  | succ k ih =>
    have hrec := esymOn_erase_succ s p hi k
    have hstep : esymOn (s.erase i) p (k + 1) = esymOn s p (k + 1) - p i * esymOn (s.erase i) p k := by
      linarith
    rw [hstep, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
    have htail :
        -(p i * ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * esymOn s p (k - r) * (p i) ^ r) =
          ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (r + 1) * esymOn s p (k + 1 - (r + 1)) * (p i) ^ (r + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hsub : k + 1 - (r + 1) = k - r := by omega
      rw [hsub, pow_succ, pow_succ]; ring
    linarith

private lemma esym_erase2_eq {m : ℕ} (p : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) (k : ℕ) :
    esymOn ((Finset.univ.erase i).erase j) p k =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        (-1 : ℝ) ^ (a + b) * esym p (k - a - b) * (p i) ^ a * (p j) ^ b := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [esymOn_erase_eq (Finset.univ.erase i) p hj k]
  have h1 : ∀ b ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ b * esymOn (Finset.univ.erase i) p (k - b) * (p j) ^ b =
        ∑ a ∈ Finset.range (k - b + 1),
          (-1 : ℝ) ^ (a + b) * esym p (k - a - b) * (p i) ^ a * (p j) ^ b := by
    intro b _
    rw [esymOn_erase_eq Finset.univ p (Finset.mem_univ i) (k - b)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hsub : k - b - a = k - a - b := by omega
    rw [hsub, pow_add]; unfold esym; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
    (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
    (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
    (fun y hy => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hy
      exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
    (fun _ _ => rfl)

/-- Helper: swapping `∑ S ∈ s.powersetCard (k + 1), ∑ i ∈ S, f i * ∏ x ∈ S, p x`. -/
private lemma sum_powersetCard_mem {m : ℕ} (s : Finset (Fin m)) (p f : Fin m → ℝ) (k : ℕ) :
    ∑ S ∈ s.powersetCard (k + 1), (∑ i ∈ S, f i) * ∏ x ∈ S, p x =
      ∑ i ∈ s, f i * p i * esymOn (s.erase i) p k := by
  simp_rw [Finset.sum_mul]
  have hswap :
      ∑ S ∈ s.powersetCard (k + 1), ∑ i ∈ S, f i * ∏ x ∈ S, p x =
        ∑ i ∈ s, ∑ S ∈ (s.powersetCard (k + 1)).filter (fun S => i ∈ S), f i * ∏ x ∈ S, p x := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1 hx.2, ⟨hx.1, hx.2⟩⟩)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hy
        exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_powersetCard]; exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hswap]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  unfold esymOn
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ => S.erase i)
    (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
    (fun S₁ hS₁ S₂ hS₂ h => by
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
    (fun T hT => by
      rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hT.1 (Finset.erase_subset i s)⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hiT, hT.2])
    (fun S hS => by
      simp only [Finset.mem_filter] at hS
      rw [← Finset.mul_prod_erase S p hS.2]; ring)

/-- Newton's identity (3-line corollary of `sum_powersetCard_mem` + `esymOn_erase_eq`). -/
private lemma newton_esym {m : ℕ} (p : Fin m → ℝ) (k : ℕ) :
    (k : ℝ) * esym p k =
      ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * powSum p (r + 1) * esym p (k - 1 - r) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := sum_powersetCard_mem (Finset.univ : Finset (Fin m)) p (fun _ => 1) k
    have hlhs : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
        (∑ _i ∈ S, (1 : ℝ)) * ∏ x ∈ S, p x = ((k + 1 : ℕ) : ℝ) * esym p (k + 1) := by
      unfold esym esymOn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul, mul_one]
    rw [hlhs] at h1
    rw [h1]
    have h2 : ∀ i : Fin m, 1 * p i * esymOn (Finset.univ.erase i) p k =
        ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (p i) ^ (r + 1) * esym p (k - r) := by
      intro i
      rw [one_mul, esymOn_erase_eq Finset.univ p (Finset.mem_univ i) k, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by unfold esym; rw [pow_succ]; ring)
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hsub : k + 1 - 1 - r = k - r := by omega
    rw [hsub]
    unfold powSum
    rw [Finset.mul_sum, Finset.sum_mul]

private lemma TsymOn_eq_sum_erase {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ) (k : ℕ) :
    TsymOn s p (k + 1) = ∑ i ∈ s, (p i) ^ 2 * esymOn (s.erase i) p k := by
  unfold TsymOn
  rw [sum_powersetCard_mem s p p k]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma Tsym_eq_sum_powSum {m : ℕ} (p : Fin m → ℝ) (k : ℕ) :
    Tsym p k = ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * powSum p (r + 2) * esym p (k - 1 - r) := by
  cases k with
  | zero => simp [Tsym, TsymOn_zero]
  | succ k =>
    unfold Tsym
    rw [TsymOn_eq_sum_erase Finset.univ p k]
    have h2 : ∀ i : Fin m, (p i) ^ 2 * esymOn (Finset.univ.erase i) p k =
        ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (p i) ^ (r + 2) * esym p (k - r) := by
      intro i
      rw [esymOn_erase_eq Finset.univ p (Finset.mem_univ i) k, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by unfold esym; rw [pow_add]; ring)
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hsub : k + 1 - 1 - r = k - r := by omega
    rw [hsub]
    unfold powSum
    rw [Finset.mul_sum, Finset.sum_mul]

private lemma TsymOn_erase_succ {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ s) (k : ℕ) :
    TsymOn s p (k + 1) =
      TsymOn (s.erase i) p (k + 1) + p i * TsymOn (s.erase i) p k +
        (p i) ^ 2 * esymOn (s.erase i) p k := by
  unfold TsymOn esymOn
  rw [← Finset.sum_filter_add_sum_filter_not (s.powersetCard (k + 1)) (fun S => i ∉ S)]
  have h1 : ∑ S ∈ (s.powersetCard (k + 1)).filter (fun S => i ∉ S), (∑ a ∈ S, p a) * ∏ x ∈ S, p x =
      ∑ S ∈ (s.erase i).powersetCard (k + 1), (∑ a ∈ S, p a) * ∏ x ∈ S, p x := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  have h2 : ∑ S ∈ (s.powersetCard (k + 1)).filter (fun S => ¬ i ∉ S), (∑ a ∈ S, p a) * ∏ x ∈ S, p x =
      p i * ∑ T ∈ (s.erase i).powersetCard k, (∑ a ∈ T, p a) * ∏ x ∈ T, p x +
        (p i) ^ 2 * ∑ T ∈ (s.erase i).powersetCard k, ∏ x ∈ T, p x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun S _ => S.erase i)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hS ⊢
        refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
      (fun S₁ hS₁ S₂ hS₂ h => by
        simp only [Finset.mem_filter, not_not] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not, Finset.mem_insert, true_or,
          and_true]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hT.1 (Finset.erase_subset i s)⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hiT, hT.2])
      (fun S hS => by
        simp only [Finset.mem_filter, not_not] at hS
        rw [← Finset.add_sum_erase S p hS.2, ← Finset.mul_prod_erase S p hS.2]
        ring)
  rw [h1, h2]; ring

private lemma TsymOn_erase_eq {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ s) (k : ℕ) :
    TsymOn (s.erase i) p k =
      (∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * TsymOn s p (k - r) * (p i) ^ r) -
        ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
          esymOn s p (k - 1 - r) * (p i) ^ (r + 2) := by
  induction k with
  | zero => simp [TsymOn_zero]
  | succ k ih =>
    have hrec := TsymOn_erase_succ s p hi k
    have hstep : TsymOn (s.erase i) p (k + 1) =
        TsymOn s p (k + 1) - p i * TsymOn (s.erase i) p k - (p i) ^ 2 * esymOn (s.erase i) p k := by
      linarith
    rw [hstep, ih, esymOn_erase_eq s p hi k]
    rw [Finset.sum_range_succ' (fun r => (-1 : ℝ) ^ r * TsymOn s p (k + 1 - r) * (p i) ^ r)]
    simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
    rw [Finset.sum_range_succ' (fun r => (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
      esymOn s p (k + 1 - 1 - r) * (p i) ^ (r + 2))]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_one, zero_add]
    have hT_tail :
        -(p i * ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * TsymOn s p (k - r) * (p i) ^ r) =
          ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (r + 1) * TsymOn s p (k + 1 - (r + 1)) * (p i) ^ (r + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have : k + 1 - (r + 1) = k - r := by omega
      rw [this, pow_succ, pow_succ]; ring
    have he_split :
        (p i) ^ 2 * ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * esymOn s p (k - r) * (p i) ^ r =
          (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * esymOn s p (k - 1 - r) * (p i) ^ (r + 3)) +
            esymOn s p k * (p i) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        have : k - (r + 1) = k - 1 - r := by omega
        rw [this, pow_add]; ring
      · ring
    have hcomb :
        (p i * ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            esymOn s p (k - 1 - r) * (p i) ^ (r + 2)) -
        (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * esymOn s p (k - 1 - r) * (p i) ^ (r + 3)) =
        -(∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * ((r + 1 + 1 : ℕ) : ℝ) *
            esymOn s p (k - (r + 1)) * (p i) ^ (r + 1 + 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have h1 : k - (r + 1) = k - 1 - r := by omega
      have h2 : r + 1 + 2 = r + 3 := by omega
      rw [h1, h2, pow_succ, pow_add]; push_cast; ring
    linarith

/-- Helper: Lemma 2.2 (Newton bound on centered elementary symmetric sums, zero square roots). -/
private lemma esym_delta_bound {m : ℕ} (δ : Fin m → ℝ) (A : ℝ)
    (hA_nn : 0 ≤ A) (hA_le : A ≤ 1 / 4)
    (hδ_abs : ∀ i, |δ i| ≤ A)
    (hδ_sum : ∑ i : Fin m, δ i = 0)
    (hΔ_le : powSum δ 2 ≤ A) :
    esym δ 0 = 1 ∧
    esym δ 1 = 0 ∧
    esym δ 2 = -(1 / 2 : ℝ) * powSum δ 2 ∧
    ∀ j : ℕ, 3 ≤ j → |esym δ j| ≤ (1 / 2 : ℝ) * powSum δ 2 * A ^ ((j - 1) / 2) := by
  let Δ : ℝ := powSum δ 2
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg (fun i _ => sq_nonneg (δ i))
  have he0 : esym δ 0 = 1 := esymOn_zero _ _
  have he1 : esym δ 1 = 0 := by
    have h := newton_esym δ 1
    simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_self, he0, mul_one, powSum, zero_add, pow_one] at h
    rw [h, hδ_sum]
  have he2 : esym δ 2 = -(1 / 2 : ℝ) * Δ := by
    have h := newton_esym δ 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_ofNat, pow_zero, one_mul, pow_one, Nat.reduceSub, he1, mul_zero,
      zero_add, he0, mul_one] at h
    dsimp only [Δ]; linarith
  have hσ_bound : ∀ r : ℕ, 2 ≤ r → |powSum δ r| ≤ A ^ (r - 2) * Δ := by
    intro r hr
    unfold powSum
    calc |∑ i : Fin m, (δ i) ^ r|
        ≤ ∑ i : Fin m, |(δ i) ^ r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |δ i| ^ (r - 2) * (δ i) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_pow, ← sq_abs, ← pow_add, Nat.sub_add_cancel hr]
      _ ≤ ∑ i : Fin m, A ^ (r - 2) * (δ i) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hδ_abs i) (r - 2)) (sq_nonneg _))
      _ = A ^ (r - 2) * Δ := by dsimp only [Δ]; unfold powSum; rw [← Finset.mul_sum]
  refine ⟨he0, he1, he2, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj3
    have hnewt := newton_esym δ j
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj_abs : (j : ℝ) * |esym δ j| ≤
        ∑ r ∈ Finset.Icc 2 j, |powSum δ r| * |esym δ (j - r)| := by
      have h1 : (j : ℝ) * |esym δ j| = |(j : ℝ) * esym δ j| := by
        rw [abs_mul, abs_of_pos hj_pos]
      rw [h1, hnewt]
      calc |∑ r ∈ Finset.range j, (-1 : ℝ) ^ r * powSum δ (r + 1) * esym δ (j - 1 - r)|
          ≤ ∑ r ∈ Finset.range j, |(-1 : ℝ) ^ r * powSum δ (r + 1) * esym δ (j - 1 - r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.range j, |powSum δ (r + 1)| * |esym δ (j - 1 - r)| := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ = ∑ s ∈ Finset.Icc 1 j, |powSum δ s| * |esym δ (j - s)| := by
            refine Finset.sum_bij (fun r _ => r + 1)
              (fun r hr => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
              (fun r₁ _ r₂ _ h => by omega)
              (fun s hs => ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
                by have := Finset.mem_Icc.mp hs; omega⟩)
              (fun r _ => by
                have hsub : j - 1 - r = j - (r + 1) := by omega
                rw [hsub])
        _ = ∑ s ∈ Finset.Icc 2 j, |powSum δ s| * |esym δ (j - s)| := by
            have h1in : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
            rw [← Finset.add_sum_erase _ _ h1in]
            have hσ1 : powSum δ 1 = 0 := by simp [powSum, hδ_sum]
            rw [hσ1, abs_zero, zero_mul, zero_add]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    -- Case j = 3, j = 4, j ≥ 5
    by_cases hj3_eq : j = 3
    · subst hj3_eq
      have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hj_abs
      simp only [Nat.reduceSub, he1, abs_zero, mul_zero, zero_add, he0, abs_one, mul_one] at hj_abs
      have h3 := hσ_bound 3 (by omega)
      dsimp only [Δ] at h3
      norm_num at hj_abs h3 ⊢
      nlinarith
    by_cases hj4_eq : j = 4
    · subst hj4_eq
      have hIcc : ∑ r ∈ Finset.Icc 2 4, |powSum δ r| * |esym δ (4 - r)| =
          |powSum δ 2| * |esym δ 2| + |powSum δ 3| * |esym δ 1| + |powSum δ 4| * |esym δ 0| := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_Icc_succ_top (by norm_num)]
        rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_Icc_succ_top (by norm_num)]
        simp
      rw [hIcc] at hj_abs
      simp only [Nat.reduceSub, he1, abs_zero, mul_zero, add_zero, he0, abs_one, mul_one] at hj_abs
      have he2_abs : |esym δ 2| = (1 / 2 : ℝ) * Δ := by
        rw [he2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hΔ_nn]
      have hσ2_abs : |powSum δ 2| = Δ := abs_of_nonneg hΔ_nn
      have hσ4 := hσ_bound 4 (by omega)
      rw [he2_abs, hσ2_abs] at hj_abs
      have hΔ2 : Δ * ((1 / 2 : ℝ) * Δ) ≤ (1 / 2 : ℝ) * A * Δ := by nlinarith
      have hA2 : A ^ 2 * Δ ≤ (1 / 4 : ℝ) * A * Δ := by
        have h1 : A ^ 2 ≤ (1 / 4 : ℝ) * A := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 hΔ_nn
        linarith
      dsimp only [Δ] at hj_abs hσ4 hΔ2 hA2 ⊢
      norm_num at hj_abs hσ4 hΔ2 hA2 ⊢
      nlinarith
    -- Now j ≥ 5!
    have hj5 : 5 ≤ j := by omega
    let qj : ℕ := (j - 1) / 2
    have hqj_ge2 : 2 ≤ qj := by dsimp only [qj]; omega
    -- Bound every term s ∈ Icc 2 j
    have hterm_j : |powSum δ j| * |esym δ (j - j)| ≤ Δ * A ^ qj := by
      rw [Nat.sub_self, he0, abs_one, mul_one]
      have hσj := hσ_bound j (by omega)
      have hpow : A ^ (j - 2) ≤ A ^ qj := by
        have hle : qj ≤ j - 2 := by dsimp only [qj]; omega
        have hA1 : A ≤ 1 := by linarith
        exact pow_le_pow_of_le_one hA_nn hA1 hle
      calc |powSum δ j| ≤ A ^ (j - 2) * Δ := hσj
        _ ≤ A ^ qj * Δ := mul_le_mul_of_nonneg_right hpow hΔ_nn
        _ = Δ * A ^ qj := by ring
    have hterm_j1 : |powSum δ (j - 1)| * |esym δ (j - (j - 1))| = 0 := by
      have : j - (j - 1) = 1 := by omega
      rw [this, he1, abs_zero, mul_zero]
    have hterm_j2 : |powSum δ (j - 2)| * |esym δ (j - (j - 2))| ≤ (1 / 2 : ℝ) * Δ * A ^ qj := by
      have h1 : j - (j - 2) = 2 := by omega
      rw [h1, he2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hΔ_nn]
      have hσ := hσ_bound (j - 2) (by omega)
      have hpow : A ^ (j - 2 - 2) * Δ ≤ A ^ qj := by
        have hle : qj ≤ j - 2 - 2 + 1 := by dsimp only [qj]; omega
        have h1' : A ^ (j - 2 - 2) * Δ ≤ A ^ (j - 2 - 2) * A :=
          mul_le_mul_of_nonneg_left hΔ_le (pow_nonneg hA_nn _)
        have h2' : A ^ (j - 2 - 2) * A = A ^ (j - 2 - 2 + 1) := (pow_succ A _).symm
        have h3' : A ^ (j - 2 - 2 + 1) ≤ A ^ qj := pow_le_pow_of_le_one hA_nn (by linarith) hle
        linarith
      calc |powSum δ (j - 2)| * ((1 / 2 : ℝ) * Δ)
          ≤ (A ^ (j - 2 - 2) * Δ) * ((1 / 2 : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_right hσ (by positivity)
        _ ≤ A ^ qj * ((1 / 2 : ℝ) * Δ) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (1 / 2 : ℝ) * Δ * A ^ qj := by ring
    have hterm_mid : ∀ s ∈ Finset.Icc 2 (j - 3),
        |powSum δ s| * |esym δ (j - s)| ≤ (1 / 2 : ℝ) * Δ * A ^ qj * A ^ ((s - 2) / 2) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsj : s ≤ j - 3 := (Finset.mem_Icc.mp hs).2
      have hjs_lt : j - s < j := by omega
      have hjs_ge3 : 3 ≤ j - s := by omega
      have hih_s := ih (j - s) hjs_lt hjs_ge3
      have hσs := hσ_bound s hs2
      have hpow_le : qj + (s - 2) / 2 ≤ (s - 2) + 1 + (j - s - 1) / 2 := by dsimp only [qj]; omega
      have hA_comb : A ^ (s - 2) * Δ * A ^ ((j - s - 1) / 2) ≤ A ^ (qj + (s - 2) / 2) := by
        calc A ^ (s - 2) * Δ * A ^ ((j - s - 1) / 2)
            ≤ A ^ (s - 2) * A * A ^ ((j - s - 1) / 2) := by
              have h1 := mul_le_mul_of_nonneg_left hΔ_le (pow_nonneg hA_nn (s - 2))
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hA_nn _)
          _ = A ^ ((s - 2) + 1 + (j - s - 1) / 2) := by rw [← pow_succ, ← pow_add]
          _ ≤ A ^ (qj + (s - 2) / 2) := pow_le_pow_of_le_one hA_nn (by linarith) hpow_le
      calc |powSum δ s| * |esym δ (j - s)|
          ≤ (A ^ (s - 2) * Δ) * ((1 / 2 : ℝ) * Δ * A ^ ((j - s - 1) / 2)) :=
            mul_le_mul hσs hih_s (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * Δ * (A ^ (s - 2) * Δ * A ^ ((j - s - 1) / 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * Δ * A ^ (qj + (s - 2) / 2) :=
            mul_le_mul_of_nonneg_left hA_comb (by positivity)
        _ = (1 / 2 : ℝ) * Δ * A ^ qj * A ^ ((s - 2) / 2) := by rw [pow_add]; ring
    -- Split Icc 2 j into Icc 2 (j - 3) + {j - 2, j - 1, j}
    have hsplit_Icc :
        ∑ s ∈ Finset.Icc 2 j, |powSum δ s| * |esym δ (j - s)| =
          (∑ s ∈ Finset.Icc 2 (j - 3), |powSum δ s| * |esym δ (j - s)|) +
          |powSum δ (j - 2)| * |esym δ (j - (j - 2))| +
          |powSum δ (j - 1)| * |esym δ (j - (j - 1))| +
          |powSum δ j| * |esym δ (j - j)| := by
      have hj_eq : j = (j - 1) + 1 := by omega
      have hj1_eq : j - 1 = (j - 2) + 1 := by omega
      have hj2_eq : j - 2 = (j - 3) + 1 := by omega
      conv_lhs => rw [hj_eq]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (j - 1) + 1)]
      conv_lhs => arg 1; rw [hj1_eq]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (j - 2) + 1)]
      conv_lhs => arg 1; arg 1; rw [hj2_eq]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (j - 3) + 1)]
      rw [← hj2_eq, ← hj1_eq, ← hj_eq]
    have hmid_sum : ∑ s ∈ Finset.Icc 2 (j - 3), A ^ ((s - 2) / 2) ≤ 2 / (1 - A) := by
      -- Map s ∈ Icc 2 (j - 3) into pairs (2t+2, 2t+3) bounded by 2 * ∑_{t < j} A^t
      have h1 : ∑ s ∈ Finset.Icc 2 (j - 3), A ^ ((s - 2) / 2) ≤
          ∑ r ∈ Finset.range (2 * j), A ^ (r / 2) := by
        have hsub : ∑ s ∈ Finset.Icc 2 (j - 3), A ^ ((s - 2) / 2) =
            ∑ r ∈ Finset.range (j - 4), A ^ (r / 2) := by
          refine Finset.sum_bij (fun s _ => s - 2)
            (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
            (fun s₁ hs₁ s₂ hs₂ h => by have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
            (fun r hr => ⟨r + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
            (fun _ _ => rfl)
        rw [hsub]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => pow_nonneg hA_nn _)
      have h2 : ∀ N : ℕ, ∑ r ∈ Finset.range (2 * N), A ^ (r / 2) = 2 * ∑ t ∈ Finset.range N, A ^ t := by
        intro N
        induction N with
        | zero => simp
        | succ k ihk =>
          have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, ihk, Finset.sum_range_succ]
          have hd1 : (2 * k + 1) / 2 = k := by omega
          have hd2 : (2 * k) / 2 = k := by omega
          rw [hd1, hd2]; ring
      calc ∑ s ∈ Finset.Icc 2 (j - 3), A ^ ((s - 2) / 2)
          ≤ 2 * ∑ t ∈ Finset.range j, A ^ t := (h2 j) ▸ h1
        _ ≤ 2 * (1 / (1 - A)) := mul_le_mul_of_nonneg_left (geom_sum_le hA_nn (by linarith) j) (by norm_num)
        _ = 2 / (1 - A) := by ring
    have hsum_mid : ∑ s ∈ Finset.Icc 2 (j - 3), |powSum δ s| * |esym δ (j - s)| ≤
        ((1 / 2 : ℝ) * Δ * A ^ qj) * (2 / (1 - A)) := by
      calc ∑ s ∈ Finset.Icc 2 (j - 3), |powSum δ s| * |esym δ (j - s)|
          ≤ ∑ s ∈ Finset.Icc 2 (j - 3), ((1 / 2 : ℝ) * Δ * A ^ qj) * A ^ ((s - 2) / 2) :=
            Finset.sum_le_sum hterm_mid
        _ = ((1 / 2 : ℝ) * Δ * A ^ qj) * ∑ s ∈ Finset.Icc 2 (j - 3), A ^ ((s - 2) / 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 / 2 : ℝ) * Δ * A ^ qj) * (2 / (1 - A)) :=
            mul_le_mul_of_nonneg_left hmid_sum (by positivity)
    have hfrac_le : (2 : ℝ) / (1 - A) ≤ 8 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have htot_le : (j : ℝ) * |esym δ j| ≤ (17 / 6 : ℝ) * (Δ * A ^ qj) := by
      rw [hsplit_Icc, hterm_j1, add_zero] at hj_abs
      have hmid' : ((1 / 2 : ℝ) * Δ * A ^ qj) * (2 / (1 - A)) ≤ (4 / 3 : ℝ) * (Δ * A ^ qj) := by
        have := mul_le_mul_of_nonneg_left hfrac_le (show 0 ≤ (1 / 2 : ℝ) * Δ * A ^ qj by positivity)
        linarith
      linarith
    have hj5R : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj5
    by_cases hj5_eq : j = 5
    · subst hj5_eq
      rw [hsplit_Icc, hterm_j1, add_zero] at hj_abs
      have hIcc5 : Finset.Icc 2 (5 - 3) = {2} := by decide
      rw [hIcc5, Finset.sum_singleton] at hj_abs
      have h2 := hterm_mid 2 (by decide)
      simp only [Nat.sub_self, Nat.zero_div, pow_zero, mul_one] at h2
      dsimp only [Δ, qj] at hj_abs h2 hterm_j2 hterm_j ⊢
      norm_num at hj_abs h2 hterm_j2 hterm_j ⊢
      linarith
    · have hj6R : (6 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 6 ≤ j)
      have hmul : (6 : ℝ) * |esym δ j| ≤ (j : ℝ) * |esym δ j| :=
        mul_le_mul_of_nonneg_right hj6R (abs_nonneg _)
      have hnonneg : 0 ≤ Δ * A ^ qj := by positivity
      dsimp only [Δ, qj] at htot_le hnonneg ⊢
      linarith [mul_assoc (1 / 2 : ℝ) (powSum δ 2) (A ^ ((j - 1) / 2))]

/-- Lemma 2.3(2) — Centered expansion of `esym p k` around `1 / m` (`p i = 1 / m + δ i`). -/
private lemma esym_centered_expansion {m : ℕ} (p δ : Fin m → ℝ) (c0 : ℝ)
    (hδ : ∀ i, p i = c0 + δ i) (k : ℕ) :
    esym p k = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose (m - j) (k - j) : ℝ) * c0 ^ (k - j) * esym δ j := by
  unfold esym esymOn
  have hexp : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∏ i ∈ S, p i = ∑ T ∈ S.powerset, c0 ^ (k - T.card) * ∏ i ∈ T, δ i := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hrew : ∏ i ∈ S, p i = ∏ i ∈ S, (δ i + c0) :=
      Finset.prod_congr rfl (fun i _ => by rw [hδ i, add_comm])
    rw [hrew, Finset.prod_add]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hsub : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, mul_comm]
  rw [Finset.sum_congr rfl hexp]
  -- Swap sums over S (card k) and T ⊆ S, then group T by T.card = j ≤ k
  have hswap :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          ∑ T ∈ S.powerset, c0 ^ (k - T.card) * ∏ i ∈ T, δ i =
        ∑ j ∈ Finset.range (k + 1),
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
            ∑ _S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => T ⊆ S),
              c0 ^ (k - j) * ∏ i ∈ T, δ i := by
    rw [Finset.sum_sigma']
    trans ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ k),
        ∑ _S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => T ⊆ S),
          c0 ^ (k - T.card) * ∏ i ∈ T, δ i
    · rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
            Finset.mem_filter] at hx ⊢
          exact ⟨⟨Finset.subset_univ _, le_trans (Finset.card_le_card hx.2) (le_of_eq hx.1.2)⟩,
            ⟨hx.1, hx.2⟩⟩)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
            Finset.mem_powersetCard] at hy
          exact ⟨⟨y.2, y.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
            exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · symm
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => x.2)
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.mem_powerset] at hx ⊢
          exact ⟨Finset.subset_univ _, by omega⟩)
        (fun x₁ hx₁ x₂ hx₂ h => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx₁ hx₂
          have h1 : x₁.1 = x₂.1 := by rw [← hx₁.2.2, ← hx₂.2.2, h]
          cases x₁; cases x₂; simp at h h1; exact Sigma.ext h1 (heq_of_eq h))
        (fun T hT => by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT
          exact ⟨⟨T.card, T⟩, by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
              Finset.subset_univ, and_self, and_true]; omega, rfl⟩)
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
          rw [hx.2.2])
  rw [hswap]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hTcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_ext :
      (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => T ⊆ S)).card =
        Nat.choose (m - j) (k - j) := by
    have hbij :
        (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => T ⊆ S)).card =
          ((Finset.univ \ T).powersetCard (k - j)).card := by
      refine Finset.card_bij (fun S _ => S \ T)
        (fun S hS => by
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
          refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl T), ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1.2, hTcard])
        (fun S₁ hS₁ S₂ hS₂ h => by
          simp only [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, h])
        (fun U hU => by
          rw [Finset.mem_powersetCard] at hU
          have hdisj : Disjoint U T := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
          refine ⟨U ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hU.2, hTcard]; omega)
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin, hTcard]
  rw [hcard_ext]; ring

/-! ### Section 4C: Exact Finite Decomposition of `∑ W_S ‖∑ y_i‖²` (Lemma 2.1) -/

private lemma normSq_sum_finset {m d : ℕ} (S : Finset (Fin m)) (y : Fin m → Fin d → ℝ) :
    normSq (fun c => ∑ i ∈ S, y i c) =
      (∑ i ∈ S, normSq (y i)) + ∑ i ∈ S, ∑ j ∈ S.erase i, innerProd (y i) (y j) := by
  unfold normSq innerProd
  have h1 : ∀ c : Fin d, (∑ i ∈ S, y i c) ^ 2 =
      ∑ i ∈ S, (y i c ^ 2 + ∑ j ∈ S.erase i, y i c * y j c) := by
    intro c
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun j => y i c * y j c) hi, sq]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

private lemma sum_offdiag_vecPow {m d : ℕ} (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (a b : ℕ) :
    ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        (p i) ^ a * (p j) ^ b * innerProd (y i) (y j) =
      innerProd (vecPow p y a) (vecPow p y b) -
        ∑ i : Fin m, (p i) ^ (a + b) * normSq (y i) := by
  have hall :
      ∑ i : Fin m, ∑ j : Fin m, (p i) ^ a * (p j) ^ b * innerProd (y i) (y j) =
        innerProd (vecPow p y a) (vecPow p y b) := by
    symm
    unfold innerProd vecPow
    have hswap : ∀ c : Fin d,
        (∑ i : Fin m, (p i) ^ a * y i c) * (∑ j : Fin m, (p j) ^ b * y j c) =
          ∑ i : Fin m, ∑ j : Fin m, (p i) ^ a * (p j) ^ b * (y i c * y j c) := by
      intro c
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  have hsplit :
      ∑ i : Fin m, ∑ j : Fin m, (p i) ^ a * (p j) ^ b * innerProd (y i) (y j) =
        (∑ i : Fin m, (p i) ^ (a + b) * normSq (y i)) +
          ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            (p i) ^ a * (p j) ^ b * innerProd (y i) (y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ (fun j => (p i) ^ a * (p j) ^ b * innerProd (y i) (y j))
      (Finset.mem_univ i)]
    congr 1
    unfold normSq innerProd
    rw [pow_add, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  linarith

private lemma sum_powersetCard_pairs {m : ℕ} (p : Fin m → ℝ) (f : Fin m → Fin m → ℝ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
        (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        f i j * p i * p j * esymOn (((Finset.univ : Finset (Fin m)).erase i).erase j) p k := by
  have hdist :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
          (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
          ∑ i ∈ S, (∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x :=
    Finset.sum_congr rfl (fun S _ => Finset.sum_mul _ _ _)
  rw [hdist]
  have hswap :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
          ∑ i ∈ S, (∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
        ∑ i : Fin m,
          ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 2)).filter (fun S => i ∈ S),
            (∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, ⟨hx.1, hx.2⟩⟩)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hy
        exact ⟨⟨y.2, y.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard]; exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hswap]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hbij :
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 2)).filter (fun S => i ∈ S),
          (∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
        p i * ∑ T ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard (k + 1),
          (∑ j ∈ T, f i j) * ∏ x ∈ T, p x := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S.erase i)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
      (fun S₁ hS₁ S₂ hS₂ h => by
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem hiT, hT.2])
      (fun S hS => by
        simp only [Finset.mem_filter] at hS
        rw [← Finset.mul_prod_erase S p hS.2]; ring)
  rw [hbij, sum_powersetCard_mem ((Finset.univ : Finset (Fin m)).erase i) p (f i) k, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma sum_powersetCard_mem_tilt {m : ℕ} (p f : Fin m → ℝ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
        (∑ c ∈ S, p c) * (∑ i ∈ S, f i) * ∏ x ∈ S, p x =
      (∑ i : Fin m, f i * (p i) ^ 2 * esymOn ((Finset.univ : Finset (Fin m)).erase i) p k) +
      (∑ i : Fin m, f i * p i * TsymOn ((Finset.univ : Finset (Fin m)).erase i) p k) := by
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
      (∑ c ∈ S, p c) * (∑ i ∈ S, f i) * ∏ x ∈ S, p x =
        ∑ i ∈ S, (f i * p i + f i * ∑ c ∈ S.erase i, p c) * ∏ x ∈ S, p x := by
    intro S _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.add_sum_erase S p hi]; ring
  rw [Finset.sum_congr rfl h1]
  have hswap :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
          ∑ i ∈ S, (f i * p i + f i * ∑ c ∈ S.erase i, p c) * ∏ x ∈ S, p x =
        ∑ i : Fin m,
          ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter (fun S => i ∈ S),
            (f i * p i + f i * ∑ c ∈ S.erase i, p c) * ∏ x ∈ S, p x := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, ⟨hx.1, hx.2⟩⟩)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hy
        exact ⟨⟨y.2, y.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard]; exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold esymOn TsymOn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun S _ => S.erase i)
    (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
    (fun S₁ hS₁ S₂ hS₂ h => by
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
    (fun T hT => by
      rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hiT, hT.2])
    (fun S hS => by
      simp only [Finset.mem_filter] at hS
      rw [← Finset.mul_prod_erase S p hS.2]; ring)

private lemma sum_powersetCard_pairs_tilt {m : ℕ} (p : Fin m → ℝ) (f : Fin m → Fin m → ℝ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
        (∑ c ∈ S, p c) * (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        f i j * (p i + p j) * p i * p j *
          esymOn (((Finset.univ : Finset (Fin m)).erase i).erase j) p k) +
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        f i j * p i * p j *
          TsymOn (((Finset.univ : Finset (Fin m)).erase i).erase j) p k) := by
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
      (∑ c ∈ S, p c) * (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) * ∏ x ∈ S, p x =
        ∑ i ∈ S, ∑ j ∈ S.erase i,
          (f i j * (p i + p j) + f i j * ∑ c ∈ (S.erase i).erase j, p c) * ∏ x ∈ S, p x := by
    intro S _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← Finset.add_sum_erase S p hi, ← Finset.add_sum_erase (S.erase i) p hj]; ring
  rw [Finset.sum_congr rfl h1]
  have hswap1 :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
          ∑ i ∈ S, ∑ j ∈ S.erase i,
            (f i j * (p i + p j) + f i j * ∑ c ∈ (S.erase i).erase j, p c) * ∏ x ∈ S, p x =
        ∑ i : Fin m,
          ∑ T ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard (k + 1),
            ∑ j ∈ T, (f i j * (p i + p j) + f i j * ∑ c ∈ T.erase j, p c) * (p i * ∏ x ∈ T, p x) := by
    have hs :
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 2),
            ∑ i ∈ S, ∑ j ∈ S.erase i,
              (f i j * (p i + p j) + f i j * ∑ c ∈ (S.erase i).erase j, p c) * ∏ x ∈ S, p x =
          ∑ i : Fin m,
            ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 2)).filter (fun S => i ∈ S),
              ∑ j ∈ S.erase i,
                (f i j * (p i + p j) + f i j * ∑ c ∈ (S.erase i).erase j, p c) * ∏ x ∈ S, p x := by
      conv_lhs => rw [Finset.sum_sigma']
      conv_rhs => rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, ⟨hx.1, hx.2⟩⟩)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hy
          exact ⟨⟨y.2, y.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_powersetCard]; exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_bij (fun S _ => S.erase i)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨Finset.erase_subset_erase i hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]; simp)
      (fun S₁ hS₁ S₂ hS₂ h => by
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h])
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem hiT, hT.2])
      (fun S hS => by
        simp only [Finset.mem_filter] at hS
        rw [← Finset.mul_prod_erase S p hS.2])
  rw [hswap1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  have hswap2 :
      ∑ T ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard (k + 1),
          ∑ j ∈ T, (f i j * (p i + p j) + f i j * ∑ c ∈ T.erase j, p c) * (p i * ∏ x ∈ T, p x) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          ∑ T ∈ (((Finset.univ : Finset (Fin m)).erase i).powersetCard (k + 1)).filter (fun T => j ∈ T),
            (f i j * (p i + p j) + f i j * ∑ c ∈ T.erase j, p c) * (p i * ∏ x ∈ T, p x) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1 hx.2, ⟨hx.1, hx.2⟩⟩)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hy
        exact ⟨⟨y.2, y.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_powersetCard]; exact ⟨hy.2.1, hy.2.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hswap2]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold esymOn TsymOn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun T _ => T.erase j)
    (fun T hT => by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.erase_subset_erase j hT.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]; simp)
    (fun T₁ hT₁ T₂ hT₂ h => by
      simp only [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, h])
    (fun U hU => by
      rw [Finset.mem_powersetCard] at hU
      have hjU : j ∉ U := fun h => (Finset.mem_erase.mp (hU.1 h)).1 rfl
      refine ⟨insert j U, ?_, Finset.erase_insert hjU⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hj, Finset.Subset.trans hU.1 (Finset.erase_subset j _)⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hjU, hU.2])
    (fun T hT => by
      simp only [Finset.mem_filter] at hT
      rw [← Finset.mul_prod_erase T p hT.2]; ring)

private lemma Tsym_erase2_eq {m : ℕ} (p : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) (k : ℕ) :
    TsymOn (((Finset.univ : Finset (Fin m)).erase i).erase j) p k =
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        (-1 : ℝ) ^ (a + b) * Tsym p (k - a - b) * (p i) ^ a * (p j) ^ b) -
      (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k - a),
        (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ (a + 2) * (p j) ^ b) -
      (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k - a),
        (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ a * (p j) ^ (b + 2)) := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [TsymOn_erase_eq ((Finset.univ : Finset (Fin m)).erase i) p hj k]
  -- Expand first sum via TsymOn_erase_eq on univ
  have hS1 :
      ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b * TsymOn (Finset.univ.erase i) p (k - b) * (p j) ^ b =
        (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (k - a - b) * (p i) ^ a * (p j) ^ b) -
        (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k - a),
          (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ (a + 2) * (p j) ^ b) := by
    have hterm : ∀ b ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ b * TsymOn (Finset.univ.erase i) p (k - b) * (p j) ^ b =
          (∑ a ∈ Finset.range (k - b + 1),
            (-1 : ℝ) ^ (a + b) * Tsym p (k - a - b) * (p i) ^ a * (p j) ^ b) -
          (∑ a ∈ Finset.range (k - b),
            (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ (a + 2) * (p j) ^ b) := by
      intro b _
      rw [TsymOn_erase_eq Finset.univ p (Finset.mem_univ i) (k - b), mul_sub, sub_mul]
      congr 1
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have : k - b - a = k - a - b := by omega
        rw [this, pow_add]; unfold Tsym; ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have : k - b - 1 - a = k - 1 - a - b := by omega
        rw [this, pow_add]; unfold esym; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
        (fun _ _ => rfl)
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
        (fun _ _ => rfl)
  -- Expand second sum via esymOn_erase_eq on univ
  have hS2 :
      ∑ b ∈ Finset.range k, (-1 : ℝ) ^ b * ((b + 1 : ℕ) : ℝ) *
          esymOn (Finset.univ.erase i) p (k - 1 - b) * (p j) ^ (b + 2) =
        ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k - a),
          (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ a * (p j) ^ (b + 2) := by
    have hterm : ∀ b ∈ Finset.range k,
        (-1 : ℝ) ^ b * ((b + 1 : ℕ) : ℝ) * esymOn (Finset.univ.erase i) p (k - 1 - b) * (p j) ^ (b + 2) =
          ∑ a ∈ Finset.range (k - 1 - b + 1),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (k - 1 - a - b) * (p i) ^ a * (p j) ^ (b + 2) := by
      intro b _
      rw [esymOn_erase_eq Finset.univ p (Finset.mem_univ i) (k - 1 - b), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : k - 1 - b - a = k - 1 - a - b := by omega
      rw [this, pow_add]; unfold esym; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
      (fun _ _ => rfl)
  rw [hS1, hS2]

private lemma sum_powersetCard_normSq_base {m d n : ℕ} (hn : 2 ≤ n)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ) (hcenter : ∀ c, vecPow p y 1 c = 0) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        (∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hn2 : n = (n - 2) + 2 := by omega
  have hsplit :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          (∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ((n - 1) + 1),
          (∑ i ∈ S, normSq (y i)) * ∏ x ∈ S, p x) +
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ((n - 2) + 2),
          (∑ i ∈ S, ∑ j ∈ S.erase i, innerProd (y i) (y j)) * ∏ x ∈ S, p x) := by
    rw [← hn1, ← hn2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [normSq_sum_finset S y]; ring
  rw [hsplit, sum_powersetCard_mem Finset.univ p (fun i => normSq (y i)) (n - 1),
    sum_powersetCard_pairs p (fun i j => innerProd (y i) (y j)) (n - 2)]
  -- Expand diagonal via esymOn_erase_eq
  have hdiag :
      ∑ i : Fin m, normSq (y i) * p i * esymOn (Finset.univ.erase i) p (n - 1) =
        ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [esymOn_erase_eq Finset.univ p (Finset.mem_univ i) (n - 1), ← hn1]
    unfold esym; ring
  -- Expand off-diagonal via esym_erase2_eq and sum_offdiag_vecPow
  have hoff :
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          innerProd (y i) (y j) * p i * p j * esymOn ((Finset.univ.erase i).erase j) p (n - 2) =
        (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
        (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (r : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) := by
    have h1 :
        ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            innerProd (y i) (y j) * p i * p j * esymOn ((Finset.univ.erase i).erase j) p (n - 2) =
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j)) := by
      have hexp : ∀ i : Fin m, ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          innerProd (y i) (y j) * p i * p j * esymOn ((Finset.univ.erase i).erase j) p (n - 2) =
            ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ((p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j)) := by
        intro i j hj
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [esym_erase2_eq p hij (n - 2)]
        have hrg : n - 2 + 1 = n - 1 := by omega
        rw [hrg, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [pow_succ, pow_succ]; ring
      trans ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              ((p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j))
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => hexp i j hj))
      · simp_rw [Finset.mul_sum]
        trans ∑ i : Fin m, ∑ a ∈ Finset.range (n - 1), ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ((p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j))
        · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          trans ∑ i : Fin m, ∑ b ∈ Finset.range (n - 1 - a),
              ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                  ((p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j))
          · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          · rw [Finset.sum_comm]
    rw [h1]
    simp_rw [sum_offdiag_vecPow, mul_sub, Finset.sum_sub_distrib]
    have hV :
        ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              innerProd (vecPow p y (a + 1)) (vecPow p y (b + 1)) =
          ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b) := by
      -- Drop a = 0 and b = 0 using vecPow p y 1 = 0
      rw [Finset.sum_sigma', Finset.sum_sigma']
      have hfilt :
          ∑ x ∈ (Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a)),
              (-1 : ℝ) ^ (x.1 + x.2) * esym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 1)) =
            ∑ x ∈ ((Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a))).filter
                (fun x => 1 ≤ x.1 ∧ 1 ≤ x.2),
              (-1 : ℝ) ^ (x.1 + x.2) * esym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 1)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hxnot => ?_)
        have hzero : x.1 = 0 ∨ x.2 = 0 := by
          simp only [Finset.mem_filter, not_and] at hxnot
          by_cases h1 : 1 ≤ x.1
          · right; have := hxnot ‹_› h1; omega
          · left; omega
        rcases hzero with h1 | h2
        · rw [h1, zero_add]
          have : innerProd (vecPow p y 1) (vecPow p y (x.2 + 1)) = 0 := by
            unfold innerProd; simp [hcenter]
          rw [this, mul_zero]
        · rw [h2, zero_add]
          have : innerProd (vecPow p y (x.1 + 1)) (vecPow p y 1) = 0 := by
            unfold innerProd; simp [hcenter]
          rw [this, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => ⟨x.1 + 1, x.2 + 1⟩)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
          omega)
        (fun x₁ _ x₂ _ h => by
          rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
          simp at h
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun y hy => by
          rcases y with ⟨a, b⟩
          simp at hy
          refine ⟨⟨a - 1, b - 1⟩, ?_, ?_⟩
          · simp; omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun x _ => by
          have h1 : n - 2 - x.1 - x.2 = n - (x.1 + 1) - (x.2 + 1) := by omega
          have h2 : (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by
            calc (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + x.2) * (-1 : ℝ) ^ 2 := by ring
              _ = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by rw [← pow_add]; congr 1; omega
          rw [h1, h2])
    have hD :
        -(∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              ∑ i : Fin m, (p i) ^ (a + 1 + (b + 1)) * normSq (y i)) =
          ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
            (-1 : ℝ) ^ r * (r : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i) := by
      -- Swap i to the outside and group (a, b) by r = a + b + 1 ∈ Icc 1 (n - 1)
      have hswap_i :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, (p i) ^ (a + 1 + (b + 1)) * normSq (y i) =
            ∑ i : Fin m, ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ a ∈ Finset.range (n - 1), ∑ i : Fin m, ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i)
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => by ring))
        · rw [Finset.sum_comm]
      rw [hswap_i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hgroup :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i) =
            ∑ s ∈ Finset.range (n - 1), ∑ _a ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i) ^ (s + 2) * normSq (y i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩)
          (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
          (fun x₁ _ x₂ _ h => by
            rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
            simp at h
            exact Sigma.ext h.2 (heq_of_eq (by dsimp; omega)))
          (fun y hy => by
            rcases y with ⟨s, a⟩
            simp at hy
            refine ⟨⟨a, s - a⟩, ?_, ?_⟩
            · simp; omega
            · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
          (fun x _ => by
            have h1 : n - 2 - x.1 - x.2 = n - 2 - (x.1 + x.2) := by omega
            have h2 : x.1 + 1 + (x.2 + 1) = x.1 + x.2 + 2 := by omega
            rw [h1, h2])
      rw [hgroup]
      conv_rhs => rw [hn1, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : n - 1 + 1 - 1 - (s + 1) = n - 2 - s := by omega
      rw [h1, pow_succ, pow_succ, pow_succ]; ring
    linarith
  rw [hdiag, hoff]
  have hcomb :
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (r : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) =
        ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * esym p (n - 1 - r) * (p i) ^ r) +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (r : ℝ) * esym p (n - 1 - r) * (p i) ^ r) =
        ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
    rw [← this]; ring
  linarith

private lemma sum_powersetCard_normSq_tilt {m d n : ℕ} (hn : 2 ≤ n)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ) (hcenter : ∀ c, vecPow p y 1 c = 0) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        ((∑ c ∈ S, p c) * ∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) +
      (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
      2 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
          (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y (b + 1)) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hn2 : n = (n - 2) + 2 := by omega
  have hsplit :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          ((∑ c ∈ S, p c) * ∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ((n - 1) + 1),
          (∑ c ∈ S, p c) * (∑ i ∈ S, normSq (y i)) * ∏ x ∈ S, p x) +
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ((n - 2) + 2),
          (∑ c ∈ S, p c) * (∑ i ∈ S, ∑ j ∈ S.erase i, innerProd (y i) (y j)) * ∏ x ∈ S, p x) := by
    rw [← hn1, ← hn2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [normSq_sum_finset S y]; ring
  rw [hsplit, sum_powersetCard_mem_tilt p (fun i => normSq (y i)) (n - 1),
    sum_powersetCard_pairs_tilt p (fun i j => innerProd (y i) (y j)) (n - 2)]
  -- Helper: symmetry of off-diagonal sum when swapping i ↔ j
  have hsym_off : ∀ (a b : ℕ),
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          (p i) ^ a * (p j) ^ b * innerProd (y i) (y j) =
        ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          (p i) ^ b * (p j) ^ a * innerProd (y i) (y j) := by
    intro a b
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx ⊢
        exact ⟨hx.1.symm, trivial⟩)
      (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun y hy => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hy
        exact ⟨⟨y.2, y.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
          exact ⟨hy.1.symm, trivial⟩, rfl⟩)
      (fun x _ => by
        have hcomm : innerProd (y x.1) (y x.2) = innerProd (y x.2) (y x.1) := by
          unfold innerProd; refine Finset.sum_congr rfl (fun c _ => mul_comm _ _)
        rw [hcomm]; ring)
  -- Part 1: Diagonal sum
  have hdiag :
      (∑ i : Fin m, normSq (y i) * (p i) ^ 2 * esymOn (Finset.univ.erase i) p (n - 1)) +
      (∑ i : Fin m, normSq (y i) * p i * TsymOn (Finset.univ.erase i) p (n - 1)) =
        (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
        (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [esymOn_erase_eq Finset.univ p (Finset.mem_univ i) (n - 1),
      TsymOn_erase_eq Finset.univ p (Finset.mem_univ i) (n - 1), ← hn1]
    unfold esym Tsym
    have he_comb :
        (p i * ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * esymOn Finset.univ p (n - 1 - r) * (p i) ^ r) -
          (∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            esymOn Finset.univ p (n - 1 - 1 - r) * (p i) ^ (r + 2)) =
          ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            esymOn Finset.univ p (n - 1 - r) * (p i) ^ (r + 1) := by
      conv_lhs => arg 1; rw [hn1, Finset.sum_range_succ']
      conv_rhs => rw [hn1, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.cast_one, zero_add, pow_one]
      rw [mul_add, Finset.mul_sum]
      have htail :
          (∑ r ∈ Finset.range (n - 1), p i * ((-1 : ℝ) ^ (r + 1) *
              esymOn Finset.univ p (n - 1 + 1 - 1 - (r + 1)) * (p i) ^ (r + 1))) -
            (∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
              esymOn Finset.univ p (n - 1 - 1 - r) * (p i) ^ (r + 2)) =
            ∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ (r + 1) * ((r + 1 + 1 : ℕ) : ℝ) *
              esymOn Finset.univ p (n - 1 + 1 - 1 - (r + 1)) * (p i) ^ (r + 1 + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hsub1 : n - 1 + 1 - 1 - (r + 1) = n - 1 - 1 - r := by omega
        rw [hsub1, pow_succ, pow_succ, pow_succ]; push_cast; ring
      have h0 : p i * esymOn Finset.univ p (n - 1 + 1 - 1) = esymOn Finset.univ p (n - 1 + 1 - 1) * p i := by ring
      linarith
    have hmul := congrArg (fun t => p i * t * normSq (y i)) he_comb
    linarith
  -- Part 2: Off-diagonal `esym` part (from (p_i + p_j) term)
  have hoff_e0 :
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          innerProd (y i) (y j) * (p i + p j) * p i * p j *
            esymOn ((Finset.univ.erase i).erase j) p (n - 2) =
        2 * ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) := by
    have hterm : ∀ i : Fin m, ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        innerProd (y i) (y j) * (p i + p j) * p i * p j *
            esymOn ((Finset.univ.erase i).erase j) p (n - 2) =
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              (((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
                innerProd (y i) (y j)) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [esym_erase2_eq p hij (n - 2), show n - 2 + 1 = n - 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring
    trans ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
        (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
          (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
              innerProd (y i) (y j))
    · trans ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
              (((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
                innerProd (y i) (y j))
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => hterm i j hj))
      · simp_rw [Finset.mul_sum]
        trans ∑ i : Fin m, ∑ a ∈ Finset.range (n - 1), ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                (((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
                  innerProd (y i) (y j))
        · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          trans ∑ i : Fin m, ∑ b ∈ Finset.range (n - 1 - a),
              ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                  (((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
                    innerProd (y i) (y j))
          · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          · rw [Finset.sum_comm]
    · -- Split the two parts and swap (a, b) on the first part using hsym_off
      have hsp :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                  ((p i) ^ (a + 2) * (p j) ^ (b + 1) + (p i) ^ (a + 1) * (p j) ^ (b + 2)) *
                    innerProd (y i) (y j)) =
            (∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                  (p i) ^ (b + 1) * (p j) ^ (a + 2) * innerProd (y i) (y j)) +
            (∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                  (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← mul_add, ← hsym_off (a + 2) (b + 1)]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsp]
      have hswap_ab :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                  (p i) ^ (b + 1) * (p j) ^ (a + 2) * innerProd (y i) (y j) =
            ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                  (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
          (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
          (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
          (fun y hy => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hy
            exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
          (fun x _ => by
            have h1 : x.1 + x.2 = x.2 + x.1 := by omega
            have h2 : n - 2 - x.1 - x.2 = n - 2 - x.2 - x.1 := by omega
            rw [h1, h2])
      rw [hswap_ab]; ring
  -- Part 3: Off-diagonal `Tsym` part (via Tsym_erase2_eq)
  have hoff_T :
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          innerProd (y i) (y j) * p i * p j *
            TsymOn ((Finset.univ.erase i).erase j) p (n - 2) =
        (∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j))) -
        2 * ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
          (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 3) * innerProd (y i) (y j)) := by
    have hsplit3 :
        ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            innerProd (y i) (y j) * p i * p j *
              TsymOn ((Finset.univ.erase i).erase j) p (n - 2) =
          (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
                ((p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j))) -
          (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
              (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
                ((p i) ^ (a + 3) * (p j) ^ (b + 1) * innerProd (y i) (y j))) -
          (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
              (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
                ((p i) ^ (a + 1) * (p j) ^ (b + 3) * innerProd (y i) (y j))) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Tsym_erase2_eq p hij (n - 2), show n - 2 + 1 = n - 1 by omega, mul_sub, mul_sub]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [pow_succ, pow_succ]; ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
          have : n - 2 - 1 - a - b = n - 3 - a - b := by omega
          rw [this, pow_succ, pow_succ]; ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
        have : n - 2 - 1 - a - b = n - 3 - a - b := by omega
        rw [this, pow_succ, pow_succ]; ring
    rw [hsplit3]
    -- Helper to swap (i, j) outside with (a, b) inside
    have hsw : ∀ (K : ℕ) (c : ℕ → ℕ → ℝ) (ea eb : ℕ → ℕ),
        ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range (K - a),
              c a b * ((p i) ^ (ea a) * (p j) ^ (eb b) * innerProd (y i) (y j)) =
          ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range (K - a),
            c a b * (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (ea a) * (p j) ^ (eb b) * innerProd (y i) (y j)) := by
      intro K c ea eb
      simp_rw [Finset.mul_sum]
      trans ∑ i : Fin m, ∑ a ∈ Finset.range K, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          ∑ b ∈ Finset.range (K - a),
            c a b * ((p i) ^ (ea a) * (p j) ^ (eb b) * innerProd (y i) (y j))
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        trans ∑ i : Fin m, ∑ b ∈ Finset.range (K - a),
            ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              c a b * ((p i) ^ (ea a) * (p j) ^ (eb b) * innerProd (y i) (y j))
        · refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
    rw [hsw (n - 1) (fun a b => (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b)) (· + 1) (· + 1),
      hsw (n - 2) (fun a b => (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b)) (· + 3) (· + 1),
      hsw (n - 2) (fun a b => (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b)) (· + 1) (· + 3)]
    -- The two subtracted sums are equal by swapping (a, b) and (i, j)
    have heq23 :
        ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
            (-1 : ℝ) ^ (a + b) * ((a + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
              (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (p i) ^ (a + 3) * (p j) ^ (b + 1) * innerProd (y i) (y j)) =
          ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
              (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (p i) ^ (a + 1) * (p j) ^ (b + 3) * innerProd (y i) (y j)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩)
        (fun x _ => by
          have h1 : x.1 + x.2 = x.2 + x.1 := by omega
          have h2 : n - 3 - x.1 - x.2 = n - 3 - x.2 - x.1 := by omega
          rw [h1, h2, hsym_off (x.1 + 3) (x.2 + 1)])
    rw [heq23]; ring
  -- Combine the two off-diagonal `esym` sums into `2 * ∑_{a,b} (-1)^(a+b) * (b+1) * esym(n-2-a-b) * offdiag(a+1, b+2)`
  have hoff_e_comb :
      (2 * ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * esym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j))) -
      (2 * ∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
          (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 3) * innerProd (y i) (y j))) =
        2 * ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) := by
    rw [← mul_sub]
    congr 1
    -- Reindex second sum by b' = b + 1 (so b' ∈ [1, n - 2 - a])
    have hshift :
        -(∑ a ∈ Finset.range (n - 2), ∑ b ∈ Finset.range (n - 2 - a),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 3 - a - b) *
              (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (p i) ^ (a + 1) * (p j) ^ (b + 3) * innerProd (y i) (y j))) =
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - 2 - a - b) *
              (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
                (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) := by
      -- On the RHS, terms with b = 0 vanish!
      rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ]
      have hlast : ∑ b ∈ Finset.range (n - 2 + 1 - (n - 2)),
          (-1 : ℝ) ^ (n - 2 + b) * (b : ℝ) * esym p (n - 2 - (n - 2) - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (n - 2 + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) = 0 := by
        rw [show n - 2 + 1 - (n - 2) = 1 by omega, Finset.sum_range_one]; simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_lt : a < n - 2 := Finset.mem_range.mp ha
      rw [show n - 2 + 1 - a = (n - 2 - a) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have h1 : n - 2 - a - (b + 1) = n - 3 - a - b := by omega
      have h2 : a + (b + 1) = (a + b) + 1 := by omega
      have h3 : b + 1 + 2 = b + 3 := by omega
      rw [h1, h2, h3, pow_succ]; ring
    rw [sub_eq_add_neg, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => by push_cast; ring)
  -- Now evaluate the `Tsym` off-diagonal sum via sum_offdiag_vecPow (identical to base lemma)
  have hT_eval :
      ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 1) * innerProd (y i) (y j)) =
        (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
        (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (r : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) := by
    simp_rw [sum_offdiag_vecPow, mul_sub, Finset.sum_sub_distrib]
    have hV :
        ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
              innerProd (vecPow p y (a + 1)) (vecPow p y (b + 1)) =
          ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
            (-1 : ℝ) ^ (a + b) * Tsym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      have hfilt :
          ∑ x ∈ (Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a)),
              (-1 : ℝ) ^ (x.1 + x.2) * Tsym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 1)) =
            ∑ x ∈ ((Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a))).filter
                (fun x => 1 ≤ x.1 ∧ 1 ≤ x.2),
              (-1 : ℝ) ^ (x.1 + x.2) * Tsym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 1)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hxnot => ?_)
        have hzero : x.1 = 0 ∨ x.2 = 0 := by
          simp only [Finset.mem_filter, not_and] at hxnot
          by_cases h1 : 1 ≤ x.1
          · right; have := hxnot ‹_› h1; omega
          · left; omega
        rcases hzero with h1 | h2
        · rw [h1, zero_add]
          have : innerProd (vecPow p y 1) (vecPow p y (x.2 + 1)) = 0 := by
            unfold innerProd; simp [hcenter]
          rw [this, mul_zero]
        · rw [h2, zero_add]
          have : innerProd (vecPow p y (x.1 + 1)) (vecPow p y 1) = 0 := by
            unfold innerProd; simp [hcenter]
          rw [this, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => ⟨x.1 + 1, x.2 + 1⟩)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
          omega)
        (fun x₁ _ x₂ _ h => by
          rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
          simp at h
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun y hy => by
          rcases y with ⟨a, b⟩
          simp at hy
          refine ⟨⟨a - 1, b - 1⟩, ?_, ?_⟩
          · simp; omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun x _ => by
          have h1 : n - 2 - x.1 - x.2 = n - (x.1 + 1) - (x.2 + 1) := by omega
          have h2 : (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by
            calc (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + x.2) * (-1 : ℝ) ^ 2 := by ring
              _ = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by rw [← pow_add]; congr 1; omega
          rw [h1, h2])
    have hD :
        -(∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
              ∑ i : Fin m, (p i) ^ (a + 1 + (b + 1)) * normSq (y i)) =
          ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
            (-1 : ℝ) ^ r * (r : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i) := by
      have hswap_i :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) *
                ∑ i : Fin m, (p i) ^ (a + 1 + (b + 1)) * normSq (y i) =
            ∑ i : Fin m, ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ a ∈ Finset.range (n - 1), ∑ i : Fin m, ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i)
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => by ring))
        · rw [Finset.sum_comm]
      rw [hswap_i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hgroup :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * Tsym p (n - 2 - a - b) * (p i) ^ (a + 1 + (b + 1)) * normSq (y i) =
            ∑ s ∈ Finset.range (n - 1), ∑ _a ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ s * Tsym p (n - 2 - s) * (p i) ^ (s + 2) * normSq (y i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩)
          (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
          (fun x₁ _ x₂ _ h => by
            rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
            simp at h
            exact Sigma.ext h.2 (heq_of_eq (by dsimp; omega)))
          (fun y hy => by
            rcases y with ⟨s, a⟩
            simp at hy
            refine ⟨⟨a, s - a⟩, ?_, ?_⟩
            · simp; omega
            · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
          (fun x _ => by
            have h1 : n - 2 - x.1 - x.2 = n - 2 - (x.1 + x.2) := by omega
            have h2 : x.1 + 1 + (x.2 + 1) = x.1 + x.2 + 2 := by omega
            rw [h1, h2])
      rw [hgroup]
      conv_rhs => rw [hn1, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : n - 1 + 1 - 1 - (s + 1) = n - 2 - s := by omega
      rw [h1, pow_succ, pow_succ, pow_succ]; ring
    linarith
  -- Evaluate the combined `esym` off-diagonal sum via sum_offdiag_vecPow
  have he_eval :
      2 * ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
          (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
            (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (p i) ^ (a + 1) * (p j) ^ (b + 2) * innerProd (y i) (y j)) =
        (2 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
          (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) *
            innerProd (vecPow p y a) (vecPow p y (b + 1))) +
        (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r * (r + 1) : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) := by
    simp_rw [sum_offdiag_vecPow, mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub]
    have hV :
        ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
              innerProd (vecPow p y (a + 1)) (vecPow p y (b + 2)) =
          ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
            (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) *
              innerProd (vecPow p y a) (vecPow p y (b + 1)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      have hfilt :
          ∑ x ∈ (Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a)),
              (-1 : ℝ) ^ (x.1 + x.2) * ((x.2 + 1 : ℕ) : ℝ) * esym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 2)) =
            ∑ x ∈ ((Finset.range (n - 1)).sigma (fun a => Finset.range (n - 1 - a))).filter
                (fun x => 1 ≤ x.1),
              (-1 : ℝ) ^ (x.1 + x.2) * ((x.2 + 1 : ℕ) : ℝ) * esym p (n - 2 - x.1 - x.2) *
                innerProd (vecPow p y (x.1 + 1)) (vecPow p y (x.2 + 2)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hxnot => ?_)
        simp only [Finset.mem_filter, not_and] at hxnot
        have h0 : x.1 = 0 := by have := hxnot ‹_›; omega
        rw [h0, zero_add]
        have : innerProd (vecPow p y 1) (vecPow p y (x.2 + 2)) = 0 := by
          unfold innerProd; simp [hcenter]
        rw [this, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => ⟨x.1 + 1, x.2 + 1⟩)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
          omega)
        (fun x₁ _ x₂ _ h => by
          rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
          simp at h
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun y hy => by
          rcases y with ⟨a, b⟩
          simp at hy
          refine ⟨⟨a - 1, b - 1⟩, ?_, ?_⟩
          · simp; omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
        (fun x _ => by
          have h1 : n - 2 - x.1 - x.2 = n - (x.1 + 1) - (x.2 + 1) := by omega
          have h2 : (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by
            calc (-1 : ℝ) ^ (x.1 + x.2) = (-1 : ℝ) ^ (x.1 + x.2) * (-1 : ℝ) ^ 2 := by ring
              _ = (-1 : ℝ) ^ (x.1 + 1 + (x.2 + 1)) := by rw [← pow_add]; congr 1; omega
          rw [h1, h2])
    have hD :
        -(2 * ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
              ∑ i : Fin m, (p i) ^ (a + 1 + (b + 2)) * normSq (y i)) =
          ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
            (-1 : ℝ) ^ r * ((r * (r + 1) : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i) := by
      have hswap_i :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
                ∑ i : Fin m, (p i) ^ (a + 1 + (b + 2)) * normSq (y i) =
            ∑ i : Fin m, ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
                (p i) ^ (a + 1 + (b + 2)) * normSq (y i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ a ∈ Finset.range (n - 1), ∑ i : Fin m, ∑ b ∈ Finset.range (n - 1 - a),
            (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
              (p i) ^ (a + 1 + (b + 2)) * normSq (y i)
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => by ring))
        · rw [Finset.sum_comm]
      rw [hswap_i, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hgroup :
          ∑ a ∈ Finset.range (n - 1), ∑ b ∈ Finset.range (n - 1 - a),
              (-1 : ℝ) ^ (a + b) * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - a - b) *
                (p i) ^ (a + 1 + (b + 2)) * normSq (y i) =
            ∑ s ∈ Finset.range (n - 1),
              (∑ b ∈ Finset.range (s + 1), ((b + 1 : ℕ) : ℝ)) *
                ((-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i) ^ (s + 3) * normSq (y i)) := by
        have hpull : ∀ s ∈ Finset.range (n - 1),
            (∑ b ∈ Finset.range (s + 1), ((b + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i) ^ (s + 3) * normSq (y i)) =
            ∑ b ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ s * ((b + 1 : ℕ) : ℝ) * esym p (n - 2 - s) * (p i) ^ (s + 3) * normSq (y i) := by
          intro s _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        rw [Finset.sum_congr rfl hpull, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.2⟩)
          (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
          (fun x₁ _ x₂ _ h => by
            rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
            simp at h
            exact Sigma.ext (by dsimp; omega) (heq_of_eq h.2))
          (fun y hy => by
            rcases y with ⟨s, b⟩
            simp at hy
            refine ⟨⟨s - b, b⟩, ?_, ?_⟩
            · simp; omega
            · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
          (fun x _ => by
            have h1 : n - 2 - x.1 - x.2 = n - 2 - (x.1 + x.2) := by omega
            have h2 : x.1 + 1 + (x.2 + 2) = x.1 + x.2 + 3 := by omega
            rw [h1, h2])
      have htri : ∀ s : ℕ, 2 * ∑ b ∈ Finset.range (s + 1), ((b + 1 : ℕ) : ℝ) =
          (((s + 1) * (s + 2) : ℕ) : ℝ) := by
        intro s
        induction s with
        | zero => norm_num
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk]; push_cast; ring
      rw [hgroup, Finset.mul_sum, ← Finset.sum_neg_distrib]
      conv_rhs => rw [hn1, Finset.sum_range_succ']
      simp only [zero_mul, Nat.cast_zero, mul_zero, add_zero]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have h1 : n - 1 + 1 - 1 - (s + 1) = n - 2 - s := by omega
      have h2 := htri s
      have h3 : (p i) ^ (s + 3) = p i * (p i) ^ (s + 1 + 1) := by
        rw [show s + 3 = (s + 1 + 1) + 1 by omega, pow_succ]; ring
      rw [h1, h3, pow_succ]
      calc -(2 * ((∑ b ∈ Finset.range (s + 1), ((b + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i * (p i) ^ (s + 1 + 1)) * normSq (y i))))
          = -((2 * ∑ b ∈ Finset.range (s + 1), ((b + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i * (p i) ^ (s + 1 + 1)) * normSq (y i))) := by ring
        _ = -((((s + 1) * (s + 2) : ℕ) : ℝ) *
              ((-1 : ℝ) ^ s * esym p (n - 2 - s) * (p i * (p i) ^ (s + 1 + 1)) * normSq (y i))) := by rw [h2]
        _ = p i * ((-1 : ℝ) ^ s * -1 * (((s + 1) * (s + 1 + 1) : ℕ) : ℝ) *
              esym p (n - 2 - s) * (p i) ^ (s + 1 + 1)) * normSq (y i) := by push_cast; ring
    linarith
  -- Combine all four pieces!
  have hT_diag_comb :
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (r : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) =
        ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * Tsym p (n - 1 - r) * (p i) ^ r) +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (r : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) =
        ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
    rw [← this]; ring
  have he_diag_comb :
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) +
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r * (r + 1) : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) =
        ∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r * (r + 1) : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) =
        ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
    rw [← this]; ring
  linarith

/-- Lemma 2.1 — Exact finite algebraic decomposition of `∑_{|S|=n} W_S ‖∑_{i∈S} y_i‖²`. -/
private lemma case2_exact_decomp {m d n : ℕ} (hn : 2 ≤ n) (γ : ℝ)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ) (hcenter : ∀ c, vecPow p y 1 c = 0) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        ((1 + γ * ∑ c ∈ S, p c) * ∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
      (∑ i : Fin m, p i *
        ((∑ r ∈ Finset.range n,
            (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * gsym γ p (n - 1 - r) * (p i) ^ r) +
          γ * ∑ r ∈ Finset.range n,
            (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) *
        normSq (y i)) +
      ((∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * gsym γ p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
        2 * γ * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
          (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) *
            innerProd (vecPow p y a) (vecPow p y (b + 1))) := by
  have hsp :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          ((1 + γ * ∑ c ∈ S, p c) * ∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c) =
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          (∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c)) +
        γ * (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          ((∑ c ∈ S, p c) * ∏ i ∈ S, p i) * normSq (fun c => ∑ i ∈ S, y i c)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [hsp, sum_powersetCard_normSq_base hn p y hcenter, sum_powersetCard_normSq_tilt hn p y hcenter]
  unfold gsym
  have hd :
      (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      γ * (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) * normSq (y i)) +
      γ * (∑ i : Fin m, p i * (∑ r ∈ Finset.range n,
          (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) * normSq (y i)) =
        ∑ i : Fin m, p i *
          ((∑ r ∈ Finset.range n,
              (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (esym p (n - 1 - r) + γ * Tsym p (n - 1 - r)) * (p i) ^ r) +
            γ * ∑ r ∈ Finset.range n,
              (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ (r + 1)) *
          normSq (y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
        (esym p (n - 1 - r) + γ * Tsym p (n - 1 - r)) * (p i) ^ r) =
      (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * esym p (n - 1 - r) * (p i) ^ r) +
      γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Tsym p (n - 1 - r) * (p i) ^ r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [h1]; ring
  have hc :
      (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
      γ * (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * Tsym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) =
        ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * (esym p (n - a - b) + γ * Tsym p (n - a - b)) *
            innerProd (vecPow p y a) (vecPow p y b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  linarith

/-! ### Section 4D: Centered Expansions & Explicit Remainder Bounds (Lemma 2.3(2–3)) -/

private lemma choose_mul_fact_le_pow : ∀ (k a : ℕ), Nat.choose a k * Nat.factorial k ≤ a ^ k := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    have hch := Nat.choose_succ_right_eq a k
    rw [Nat.factorial_succ, pow_succ']
    calc Nat.choose a (k + 1) * ((k + 1) * Nat.factorial k)
        = (Nat.choose a (k + 1) * (k + 1)) * Nat.factorial k := by ring
      _ = (Nat.choose a k * (a - k)) * Nat.factorial k := by rw [hch]
      _ = (a - k) * (Nat.choose a k * Nat.factorial k) := by ring
      _ ≤ a * a ^ k := Nat.mul_le_mul (Nat.sub_le a k) (ih a)

private lemma hm_ge_n {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    n ≤ m ∧ 3 ≤ m ∧ 1 ≤ m := by
  have h1 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
  omega

private lemma geom_sum1_k_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  cases N with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) =
        r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hpull]
    calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * r ^ k
        ≤ r * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left (geom_sum1_le hr0 hr1 M) hr0
      _ = r / (1 - r) ^ 2 := by ring

private lemma geom_sum2_k_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k ≤ r * (1 + r) / (1 - r) ^ 3 := by
  cases N with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) =
        r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hpull]
    calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k
        ≤ r * ((1 + r) / (1 - r) ^ 3) := mul_le_mul_of_nonneg_left (geom_sum2_le hr0 hr1 M) hr0
      _ = r * (1 + r) / (1 - r) ^ 3 := by ring

private lemma geom_sum3_k_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 3 * r ^ k ≤ r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  cases N with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul, add_zero]
    have hpull : ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ (k + 1) =
        r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hpull]
    calc r * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ k
        ≤ r * ((1 + 4 * r + r ^ 2) / (1 - r) ^ 4) := mul_le_mul_of_nonneg_left (geom_sum3_le hr0 hr1 M) hr0
      _ = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by ring

private lemma choose_div_pow_le_inv_fact {a m k : ℕ} (ham : a ≤ m) (hm : 1 ≤ m) :
    (Nat.choose a k : ℝ) / (m : ℝ) ^ k ≤ 1 / (Nat.factorial k : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (by exact_mod_cast hm) k
  have hf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ hm_pos hf_pos, one_mul]
  have hnat : Nat.choose a k * Nat.factorial k ≤ m ^ k :=
    le_trans (choose_mul_fact_le_pow k a) (Nat.pow_le_pow_left ham k)
  exact_mod_cast hnat

private lemma fact_le_pow_mul_fact {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Nat.factorial b : ℝ) ≤ (n : ℝ) ^ (b - a) * (Nat.factorial a : ℝ) := by
  have hnat : Nat.factorial b ≤ n ^ (b - a) * Nat.factorial a := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction t with
    | zero => simp
    | succ t iht =>
      have hle : a + t ≤ n := by omega
      have hstep := iht (by omega) hle
      rw [show a + (t + 1) = (a + t) + 1 by omega, Nat.factorial_succ, pow_succ']
      calc (a + t + 1) * Nat.factorial (a + t)
          ≤ n * (n ^ t * Nat.factorial a) := Nat.mul_le_mul hbn hstep
        _ = n * n ^ t * Nat.factorial a := by ring
  exact_mod_cast hnat

private lemma esymOn_erase_le {m : ℕ} (s : Finset (Fin m)) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : Fin m) (k : ℕ) :
    esymOn (s.erase i) p k ≤ esymOn s p k := by
  unfold esymOn
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => Finset.prod_nonneg (fun j _ => hp j))
  intro S hS
  rw [Finset.mem_powersetCard] at hS ⊢
  exact ⟨Finset.Subset.trans hS.1 (Finset.erase_subset i s), hS.2⟩

private lemma fact_mul_esym_le_one {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∀ k : ℕ, (Nat.factorial k : ℝ) * esym p k ≤ 1 := by
  intro k
  induction k with
  | zero => simp [esym, esymOn_zero]
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * esym p (k + 1) ≤ esym p k := by
      have h1 := sum_powersetCard_mem (Finset.univ : Finset (Fin m)) p (fun _ => 1) k
      have hlhs : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
          (∑ _i ∈ S, (1 : ℝ)) * ∏ x ∈ S, p x = ((k + 1 : ℕ) : ℝ) * esym p (k + 1) := by
        unfold esym esymOn
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul, mul_one]
      rw [hlhs] at h1
      rw [h1]
      calc ∑ i : Fin m, 1 * p i * esymOn (Finset.univ.erase i) p k
          ≤ ∑ i : Fin m, p i * esym p k := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (esymOn_erase_le Finset.univ p hp i k) (hp i)
        _ = (∑ i : Fin m, p i) * esym p k := (Finset.sum_mul _ _ _).symm
        _ = esym p k := by rw [hp_sum, one_mul]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hf_nn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := by positivity
    calc ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) * esym p (k + 1)
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * esym p (k + 1)) := by ring
      _ ≤ (Nat.factorial k : ℝ) * esym p k := mul_le_mul_of_nonneg_left hstep hf_nn
      _ ≤ 1 := ih

private noncomputable def e0 (m k : ℕ) : ℝ :=
  (Nat.choose m k : ℝ) / (m : ℝ) ^ k

private noncomputable def c2 (m k : ℕ) : ℝ :=
  if 2 ≤ k then (Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2) else 0

private noncomputable def T0 (m k : ℕ) : ℝ :=
  if 1 ≤ k then (Nat.choose (m - 1) (k - 1) : ℝ) / (m : ℝ) ^ k else 0

private noncomputable def t2 (m k : ℕ) : ℝ :=
  (if 1 ≤ k then (Nat.choose (m - 3) (k - 1) : ℝ) / (m : ℝ) ^ (k - 1) else 0) -
  (if 3 ≤ k then (1 / 2 : ℝ) * (Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 2) else 0)

private noncomputable def g0 (γ : ℝ) (m k : ℕ) : ℝ := e0 m k + γ * T0 m k
private noncomputable def g2 (γ : ℝ) (m k : ℕ) : ℝ := -(1 / 2 : ℝ) * c2 m k + γ * t2 m k

private noncomputable def deltaVec {m : ℕ} (p : Fin m → ℝ) : Fin m → ℝ :=
  fun i => p i - 1 / (m : ℝ)

private noncomputable def Delta2 {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  powSum (deltaVec p) 2

private noncomputable def Re {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  esym p k - e0 m k + (1 / 2 : ℝ) * c2 m k * Delta2 p

private noncomputable def RS {m : ℕ} (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 3 r, (Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * powSum (deltaVec p) j

private noncomputable def RT {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  Tsym p k - T0 m k - t2 m k * Delta2 p

private noncomputable def Rg {m : ℕ} (γ : ℝ) (p : Fin m → ℝ) (k : ℕ) : ℝ :=
  Re p k + γ * RT p k

private lemma deltaVec_sum_zero {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp_sum : ∑ i : Fin m, p i = 1) :
    ∑ i : Fin m, deltaVec p i = 0 := by
  unfold deltaVec
  rw [Finset.sum_sub_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hm_ne]
  ring

private lemma Delta2_nonneg {m : ℕ} (p : Fin m → ℝ) : 0 ≤ Delta2 p := by
  unfold Delta2 powSum
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

private lemma esym_zero_one {m : ℕ} (p : Fin m → ℝ) (hp_sum : ∑ i : Fin m, p i = 1) :
    esym p 0 = 1 ∧ esym p 1 = 1 := by
  constructor
  · simp [esym, esymOn_zero]
  · unfold esym esymOn
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp [hp_sum]

private lemma e0_zero_one {m : ℕ} (hm : 1 ≤ m) : e0 m 0 = 1 ∧ e0 m 1 = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  constructor
  · simp [e0]
  · simp [e0, hm_ne]

private lemma Re_eq_sum {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) :
    Re p k = ∑ j ∈ Finset.Icc 3 k,
      (Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j := by
  have hδ_sum : ∑ i : Fin m, deltaVec p i = 0 := deltaVec_sum_zero hm p hp_sum
  have hδ_eq : ∀ i, p i = 1 / (m : ℝ) + deltaVec p i := fun i => by unfold deltaVec; ring
  have hexp := esym_centered_expansion p (deltaVec p) (1 / (m : ℝ)) hδ_eq k
  have he0 : esym (deltaVec p) 0 = 1 := by simp [esym, esymOn_zero]
  have he1 : esym (deltaVec p) 1 = 0 := by
    unfold esym esymOn; rw [Finset.powersetCard_one, Finset.sum_map]; simp [hδ_sum]
  have he2 : esym (deltaVec p) 2 = -(1 / 2 : ℝ) * Delta2 p := by
    have hn2 := newton_esym (deltaVec p) 2
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at hn2
    have hσ1 : powSum (deltaVec p) 1 = 0 := by simp [powSum, hδ_sum]
    simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, he1, he0, hσ1, mul_zero,
      zero_add, mul_one] at hn2
    norm_num at hn2
    unfold Delta2; linarith
  have hdiv : ∀ j : ℕ, (Nat.choose (m - j) (k - j) : ℝ) * (1 / (m : ℝ)) ^ (k - j) * esym (deltaVec p) j =
      (Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j := by
    intro j; rw [one_div, inv_pow, div_eq_mul_inv]
  simp_rw [hdiv] at hexp
  unfold Re e0 c2
  rcases k with _ | _ | _ | k'
  · simp [hexp, he0]
  · rw [hexp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [he0, he1]
  · rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [he0, he1, he2]
  · have hsplit :
        ∑ j ∈ Finset.range (k' + 3 + 1),
            (Nat.choose (m - j) (k' + 3 - j) : ℝ) / (m : ℝ) ^ (k' + 3 - j) * esym (deltaVec p) j =
          (Nat.choose m (k' + 3) : ℝ) / (m : ℝ) ^ (k' + 3) * esym (deltaVec p) 0 +
          (Nat.choose (m - 1) (k' + 2) : ℝ) / (m : ℝ) ^ (k' + 2) * esym (deltaVec p) 1 +
          (Nat.choose (m - 2) (k' + 1) : ℝ) / (m : ℝ) ^ (k' + 1) * esym (deltaVec p) 2 +
          ∑ j ∈ Finset.Icc 3 (k' + 3),
            (Nat.choose (m - j) (k' + 3 - j) : ℝ) / (m : ℝ) ^ (k' + 3 - j) * esym (deltaVec p) j := by
      have h0 : Finset.range (k' + 3 + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 (k' + 3) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (k' + 3)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
      rw [h0, Finset.sum_union hdisj]
      rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton]
      simp only [Nat.sub_zero, show k' + 3 - 1 = k' + 2 by omega, show k' + 3 - 2 = k' + 1 by omega]
      ring
    rw [hexp, hsplit, he0, he1, he2]
    have hge2 : 2 ≤ k' + 3 := by omega
    simp only [hge2, ↓reduceIte, show k' + 3 - 2 = k' + 1 by omega]
    ring

private lemma powSum_centered_expansion {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp_sum : ∑ i : Fin m, p i = 1) {r : ℕ} (hr : 2 ≤ r) :
    powSum p r = 1 / (m : ℝ) ^ (r - 1) + (Nat.choose r 2 : ℝ) / (m : ℝ) ^ (r - 2) * Delta2 p + RS p r := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hδ_sum : ∑ i : Fin m, deltaVec p i = 0 := deltaVec_sum_zero hm p hp_sum
  have h1 : powSum p r = ∑ j ∈ Finset.range (r + 1),
      (Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * powSum (deltaVec p) j := by
    unfold powSum
    have hexp : ∀ i : Fin m, (p i) ^ r = ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * (deltaVec p i) ^ j := by
      intro i
      have hp_eq : p i = deltaVec p i + 1 / (m : ℝ) := by unfold deltaVec; ring
      rw [hp_eq, add_pow]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [one_div, inv_pow, div_eq_mul_inv]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  rw [h1]
  have hsplit : Finset.range (r + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 r := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 r) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  have hσ0 : powSum (deltaVec p) 0 = (m : ℝ) := by
    simp [powSum]
  have hσ1 : powSum (deltaVec p) 1 = 0 := by
    simp [powSum, hδ_sum]
  have h0_term : (Nat.choose r 0 : ℝ) / (m : ℝ) ^ (r - 0) * powSum (deltaVec p) 0 = 1 / (m : ℝ) ^ (r - 1) := by
    rw [hσ0, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    have hrpow : (m : ℝ) ^ r = (m : ℝ) ^ (r - 1) * (m : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [hrpow]
    field_simp [hm_ne]
  rw [h0_term, hσ1, mul_zero, zero_add]
  unfold Delta2 RS; ring

private lemma abs_powSum_delta_le {m : ℕ} (p : Fin m → ℝ) (A : ℝ)
    (hA_nn : 0 ≤ A) (hδ_abs : ∀ i, |deltaVec p i| ≤ A) {j : ℕ} (hj : 2 ≤ j) :
    |powSum (deltaVec p) j| ≤ A ^ (j - 2) * Delta2 p := by
  unfold powSum Delta2
  calc |∑ i : Fin m, (deltaVec p i) ^ j|
      ≤ ∑ i : Fin m, |(deltaVec p i) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |deltaVec p i| ^ (j - 2) * (deltaVec p i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_pow, ← sq_abs (deltaVec p i), ← pow_add, Nat.sub_add_cancel hj]
    _ ≤ ∑ i : Fin m, A ^ (j - 2) * (deltaVec p i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hδ_abs i) _) (sq_nonneg _))
    _ = A ^ (j - 2) * ∑ i : Fin m, (deltaVec p i) ^ 2 := (Finset.mul_sum _ _ _).symm

private lemma abs_RS_bounds {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (A : ℝ)
    (hA_nn : 0 ≤ A) (hinv_le : 1 / (m : ℝ) ≤ A) (hδ_abs : ∀ i, |deltaVec p i| ≤ A) :
    RS p 2 = 0 ∧
    |RS p 3| ≤ A * Delta2 p ∧
    |RS p 4| ≤ 5 * A ^ 2 * Delta2 p ∧
    (∀ r : ℕ, 5 ≤ r → |RS p r| ≤ (2 : ℝ) ^ r * A ^ (r - 2) * Delta2 p) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RS; simp
  · unfold RS
    rw [show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, div_one, one_mul]
    have h3 := abs_powSum_delta_le p A hA_nn hδ_abs (show 2 ≤ 3 by omega)
    simpa using h3
  · unfold RS
    rw [show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
    have hch3 : (Nat.choose 4 3 : ℝ) = 4 := by norm_num
    have hch4 : (Nat.choose 4 4 : ℝ) = 1 := by norm_num
    rw [hch3, hch4]
    simp only [Nat.reduceSub, pow_one, pow_zero, div_one, one_mul]
    have h3 := abs_powSum_delta_le p A hA_nn hδ_abs (show 2 ≤ 3 by omega)
    have h4 := abs_powSum_delta_le p A hA_nn hδ_abs (show 2 ≤ 4 by omega)
    simp only [Nat.reduceSub, pow_one] at h3 h4
    calc |4 / (m : ℝ) * powSum (deltaVec p) 3 + powSum (deltaVec p) 4|
        ≤ |4 / (m : ℝ) * powSum (deltaVec p) 3| + |powSum (deltaVec p) 4| := abs_add_le _ _
      _ = 4 * (1 / (m : ℝ)) * |powSum (deltaVec p) 3| + |powSum (deltaVec p) 4| := by
          rw [abs_mul, abs_of_pos (by positivity)]; ring
      _ ≤ 4 * A * (A * Delta2 p) + A ^ 2 * Delta2 p := by
          have h1 : 4 * (1 / (m : ℝ)) * |powSum (deltaVec p) 3| ≤ 4 * A * (A * Delta2 p) :=
            mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
          linarith
      _ = 5 * A ^ 2 * Delta2 p := by ring
  · intro r hr
    unfold RS
    calc |∑ j ∈ Finset.Icc 3 r, (Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * powSum (deltaVec p) j|
        ≤ ∑ j ∈ Finset.Icc 3 r, |(Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * powSum (deltaVec p) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 3 r, (Nat.choose r j : ℝ) * (A ^ (r - 2) * Delta2 p) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hσ := abs_powSum_delta_le p A hA_nn hδ_abs (by omega : 2 ≤ j)
          have hinv_pow : 1 / (m : ℝ) ^ (r - j) ≤ A ^ (r - j) := by
            rw [← one_div_pow]
            exact pow_le_pow_left₀ (by positivity) hinv_le _
          calc (Nat.choose r j : ℝ) / (m : ℝ) ^ (r - j) * |powSum (deltaVec p) j|
              = (Nat.choose r j : ℝ) * (1 / (m : ℝ) ^ (r - j)) * |powSum (deltaVec p) j| := by ring
            _ ≤ (Nat.choose r j : ℝ) * A ^ (r - j) * (A ^ (j - 2) * Delta2 p) := by
                have h1 : (Nat.choose r j : ℝ) * (1 / (m : ℝ) ^ (r - j)) ≤ (Nat.choose r j : ℝ) * A ^ (r - j) :=
                  mul_le_mul_of_nonneg_left hinv_pow (by positivity)
                exact mul_le_mul h1 hσ (abs_nonneg _) (by positivity)
            _ = (Nat.choose r j : ℝ) * (A ^ (r - 2) * Delta2 p) := by
                have hexp : r - j + (j - 2) = r - 2 := by omega
                rw [mul_assoc, ← mul_assoc (A ^ (r - j)), ← pow_add, hexp]
      _ = (∑ j ∈ Finset.Icc 3 r, (Nat.choose r j : ℝ)) * (A ^ (r - 2) * Delta2 p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ r * (A ^ (r - 2) * Delta2 p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : Finset.Icc 3 r ⊆ Finset.range (r + 1) := by
            intro j hj; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hj).2; omega
          calc ∑ j ∈ Finset.Icc 3 r, (Nat.choose r j : ℝ)
              ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = (2 : ℝ) ^ r := by exact_mod_cast Nat.sum_range_choose r
      _ = (2 : ℝ) ^ r * A ^ (r - 2) * Delta2 p := by ring

private lemma RT_eq_sum {m : ℕ} (hm : 3 ≤ m) (p : Fin m → ℝ)
    (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) :
    RT p k = ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r *
      ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
        ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
        RS p (r + 2) * esym p (k - 1 - r)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold RT
  rw [Tsym_eq_sum_powSum]
  -- Expand each term using powSum_centered_expansion and esym = e0 - (1/2) c2 Δ + Re
  have hterm : ∀ r ∈ Finset.range k,
      (-1 : ℝ) ^ r * powSum p (r + 2) * esym p (k - 1 - r) =
        (-1 : ℝ) ^ r * (1 / (m : ℝ) ^ (r + 1)) * e0 m (k - 1 - r) +
        (-1 : ℝ) ^ r * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r * e0 m (k - 1 - r) -
          (1 / 2 : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * c2 m (k - 1 - r)) * Delta2 p +
        (-1 : ℝ) ^ r * ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
          ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
          RS p (r + 2) * esym p (k - 1 - r)) := by
    intro r _
    rw [powSum_centered_expansion hm1 p hp_sum (show 2 ≤ r + 2 by omega)]
    simp only [Nat.add_sub_cancel, show r + 2 - 1 = r + 1 by omega]
    have he : esym p (k - 1 - r) = e0 m (k - 1 - r) - (1 / 2 : ℝ) * c2 m (k - 1 - r) * Delta2 p + Re p (k - 1 - r) := by
      unfold Re; ring
    rw [he]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Evaluate the T0 sum via alt_choose_conv (b = 1)
  have hT0 : ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (1 / (m : ℝ) ^ (r + 1)) * e0 m (k - 1 - r) = T0 m k := by
    cases k with
    | zero => simp [T0]
    | succ k' =>
      have hconv := alt_choose_conv 1 m k' (le_refl 1) (by omega)
      simp only [Nat.reduceAdd, add_tsub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one] at hconv
      unfold T0 e0
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      have hrew : ∀ r ∈ Finset.range (k' + 1),
          (-1 : ℝ) ^ r * (1 / (m : ℝ) ^ (r + 1)) * ((Nat.choose m (k' - r) : ℝ) / (m : ℝ) ^ (k' - r)) =
            ((-1 : ℝ) ^ r * (Nat.choose m (k' - r) : ℝ)) * ((m : ℝ) ^ (k' + 1))⁻¹ := by
        intro r hr
        have hrk : r ≤ k' := by have := Finset.mem_range.mp hr; omega
        have hpow : (m : ℝ) ^ (r + 1) * (m : ℝ) ^ (k' - r) = (m : ℝ) ^ (k' + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [← hpow, mul_inv]; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, hconv, div_eq_mul_inv]
  -- Evaluate the t2 sum via alt_choose_conv (b = 3 and b = 1)
  have ht2 : ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r *
      ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r * e0 m (k - 1 - r) -
        (1 / 2 : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * c2 m (k - 1 - r)) * Delta2 p = t2 m k * Delta2 p := by
    rw [← Finset.sum_mul]
    congr 1
    cases k with
    | zero => simp [t2]
    | succ k' =>
      simp only [mul_sub, Finset.sum_sub_distrib, Nat.add_sub_cancel]
      unfold t2
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      congr 1
      · -- First part: b = 3
        have hconv := alt_choose_conv 3 m k' (by omega) hm
        have hrew : ∀ r ∈ Finset.range (k' + 1),
            (-1 : ℝ) ^ r * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r * e0 m (k' - r)) =
              ((-1 : ℝ) ^ r * (Nat.choose m (k' - r) : ℝ) * (Nat.choose (3 + r - 1) r : ℝ)) *
                ((m : ℝ) ^ k')⁻¹ := by
          intro r hr
          have hrk : r ≤ k' := by have := Finset.mem_range.mp hr; omega
          have hch : Nat.choose (r + 2) 2 = Nat.choose (3 + r - 1) r := by
            rw [show 3 + r - 1 = 2 + r by omega, show r + 2 = 2 + r by omega]
            exact Nat.choose_symm_add
          have hpow : (m : ℝ) ^ r * (m : ℝ) ^ (k' - r) = (m : ℝ) ^ k' := by
            rw [← pow_add]; congr 1; omega
          unfold e0
          rw [hch, ← hpow, mul_inv]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, hconv, div_eq_mul_inv]
      · -- Second part: b = 1 on (m - 2)
        by_cases hk3 : 3 ≤ k' + 1
        · simp only [hk3, ↓reduceIte]
          have hconv := alt_choose_conv 1 (m - 2) (k' - 2) (le_refl 1) (by omega)
          simp only [Nat.reduceAdd, add_tsub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one,
            show m - 2 - 1 = m - 3 by omega] at hconv
          -- Terms with r > k' - 2 have k' - r < 2 so c2 m (k' - r) = 0
          have htrunc :
              ∑ r ∈ Finset.range (k' + 1),
                  (-1 : ℝ) ^ r * ((1 / 2 : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * c2 m (k' - r)) =
                ∑ r ∈ Finset.range (k' - 2 + 1),
                  (-1 : ℝ) ^ r * ((1 / 2 : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * c2 m (k' - r)) := by
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r hr hrnot => ?_)
            have hlt : ¬ (2 ≤ k' - r) := by
              rw [Finset.mem_range] at hr hrnot; omega
            unfold c2; simp [hlt]
          rw [htrunc]
          have hrew : ∀ r ∈ Finset.range (k' - 2 + 1),
              (-1 : ℝ) ^ r * ((1 / 2 : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * c2 m (k' - r)) =
                ((-1 : ℝ) ^ r * (Nat.choose (m - 2) (k' - 2 - r) : ℝ)) *
                  ((1 / 2 : ℝ) * ((m : ℝ) ^ (k' + 1 - 2))⁻¹) := by
            intro r hr
            have hrk : r ≤ k' - 2 := by have := Finset.mem_range.mp hr; omega
            have hge2 : 2 ≤ k' - r := by omega
            unfold c2; simp only [hge2, ↓reduceIte]
            have hsub1 : k' - r - 2 = k' - 2 - r := by omega
            have hpow : (m : ℝ) ^ (r + 1) * (m : ℝ) ^ (k' - 2 - r) = (m : ℝ) ^ (k' + 1 - 2) := by
              rw [← pow_add]; congr 1; omega
            rw [hsub1, ← hpow, mul_inv]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, hconv, show k' + 1 - 3 = k' - 2 by omega]
          rw [div_eq_mul_inv]; ring
        · simp only [hk3, ↓reduceIte]
          refine Finset.sum_eq_zero (fun r _ => ?_)
          have hlt : ¬ (2 ≤ k' - r) := by omega
          unfold c2; simp [hlt]
  rw [hT0, ht2]; ring

/-- Helper: bounding a sum over `Icc 3 k` by pairing `j = 2t+1` and `j = 2t+2`. -/
private lemma sum_Icc3_pair_le {k : ℕ} (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ Finset.Icc 3 k, f j ≤ ∑ t ∈ Finset.range k, (f (2 * (t + 1) + 1) + f (2 * (t + 1) + 2)) := by
  have h1 : ∑ j ∈ Finset.Icc 3 k, f j ≤ ∑ r ∈ Finset.range (2 * k), f (r + 3) := by
    have hbij : ∑ j ∈ Finset.Icc 3 k, f j = ∑ r ∈ Finset.range (k - 2), f (r + 3) := by
      refine Finset.sum_bij (fun j _ => j - 3)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun r hr => ⟨r + 3, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
          by omega⟩)
        (fun j hj => by have := (Finset.mem_Icc.mp hj).1; rw [show j - 3 + 3 = j by omega])
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => hf _)
  have h2 : ∀ N : ℕ, ∑ r ∈ Finset.range (2 * N), f (r + 3) =
      ∑ t ∈ Finset.range N, (f (2 * (t + 1) + 1) + f (2 * (t + 1) + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ihN =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ihN, Finset.sum_range_succ]
      have h1' : 2 * N + 3 = 2 * (N + 1) + 1 := by omega
      have h2' : 2 * N + 1 + 3 = 2 * (N + 1) + 2 := by omega
      rw [h1', h2']; ring
  linarith [h2 k]

private lemma case2_delta_hyps {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    0 < A ∧ A ≤ 1 / 4 ∧ 1 / (m : ℝ) ≤ A ∧
    (∀ i, |deltaVec p i| ≤ A) ∧ Delta2 p ≤ A := by
  intro A
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_le : A ≤ 1 / 4 := by
    dsimp only [A]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos hn_pos 4]
  have hinv_le : 1 / (m : ℝ) ≤ A := by
    dsimp only [A]
    rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)]
  have hδ_abs : ∀ i, |deltaVec p i| ≤ A := by
    intro i
    unfold deltaVec
    rw [abs_le]
    have hinv_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    have hpi_le : p i ≤ A := hp_max i
    constructor <;> linarith [hp i, hpi_le, hinv_le, hinv_pos]
  have hΔ_le : Delta2 p ≤ A := by
    unfold Delta2 powSum deltaVec
    have h1 : ∑ i : Fin m, (p i - 1 / (m : ℝ)) ^ 2 ≤ ∑ i : Fin m, (p i) ^ 2 := by
      have hexp : ∑ i : Fin m, (p i - 1 / (m : ℝ)) ^ 2 =
          (∑ i : Fin m, (p i) ^ 2) - 1 / (m : ℝ) := by
        have hterm : ∀ i : Fin m, (p i - 1 / (m : ℝ)) ^ 2 =
            (p i) ^ 2 - (2 / (m : ℝ)) * p i + (1 / (m : ℝ)) ^ 2 := fun i => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hm_ne]; ring
      rw [hexp]; linarith [div_pos one_pos hm_pos]
    have h2 : ∑ i : Fin m, (p i) ^ 2 ≤ A := by
      calc ∑ i : Fin m, (p i) ^ 2
          ≤ ∑ i : Fin m, A * p i := Finset.sum_le_sum (fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hp_max i) (hp i))
        _ = A * ∑ i : Fin m, p i := (Finset.mul_sum _ _ _).symm
        _ = A := by rw [hp_sum, mul_one]
    linarith
  exact ⟨hA_pos, hA_le, hinv_le, hδ_abs, hΔ_le⟩

/-- Lemma 2.3(3a) — `Re` remainder bound: `(k - 2)! * |Re p k| ≤ (4 / 100) * Δ`. -/
private lemma abs_Re_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk : k ≤ n) :
    (Nat.factorial (k - 2) : ℝ) * |Re p k| ≤ (4 / 100 : ℝ) * Delta2 p := by
  have hm1 : 1 ≤ m := by omega
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  by_cases hk3 : 3 ≤ k
  · let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    obtain ⟨hA_pos, hA_le, _, hδ_abs, hΔ_le⟩ := case2_delta_hyps hn hm p hp hp_sum hp_max
    have hδ_sum : ∑ i : Fin m, deltaVec p i = 0 := deltaVec_sum_zero hm1 p hp_sum
    have he_bd := esym_delta_bound (deltaVec p) A (le_of_lt hA_pos) hA_le hδ_abs hδ_sum hΔ_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by
      dsimp only [A]; field_simp [ne_of_gt hn_pos]
    rw [Re_eq_sum hm1 p hp_sum k]
    have hterm_le : ∀ j ∈ Finset.Icc 3 k,
        (Nat.factorial (k - 2) : ℝ) *
          |(Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j| ≤
          (1 / 2 : ℝ) * Delta2 p * ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by
      intro j hj
      have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hch := choose_div_pow_le_inv_fact (show m - j ≤ m by omega) hm1 (k := k - j)
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - j) : ℝ) := by exact_mod_cast Nat.factorial_pos (k - j)
      have hfr := fact_le_pow_mul_fact (show k - j ≤ k - 2 by omega) (show k - 2 ≤ n by omega)
      have hfr_div : (Nat.factorial (k - 2) : ℝ) * (1 / (Nat.factorial (k - j) : ℝ)) ≤ (n : ℝ) ^ (j - 2) := by
        rw [mul_one_div, div_le_iff₀ hf_pos, show k - 2 - (k - j) = j - 2 by omega] at *
        exact hfr
      have hcoef : (Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) ≤
          (n : ℝ) ^ (j - 2) :=
        le_trans (mul_le_mul_of_nonneg_left hch (by positivity)) hfr_div
      have hed := he_bd.2.2.2 j hj3
      calc (Nat.factorial (k - 2) : ℝ) *
              ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * |esym (deltaVec p) j|)
          = ((Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j))) *
              |esym (deltaVec p) j| := by ring
        _ ≤ (n : ℝ) ^ (j - 2) * ((1 / 2 : ℝ) * Delta2 p * A ^ ((j - 1) / 2)) :=
            mul_le_mul hcoef hed (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * Delta2 p * ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by ring
    have hsum1 : (Nat.factorial (k - 2) : ℝ) *
        |∑ j ∈ Finset.Icc 3 k, (Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j| ≤
        (1 / 2 : ℝ) * Delta2 p * ∑ j ∈ Finset.Icc 3 k, ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by
      calc _ ≤ (Nat.factorial (k - 2) : ℝ) *
            ∑ j ∈ Finset.Icc 3 k, |(Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ j ∈ Finset.Icc 3 k, (Nat.factorial (k - 2) : ℝ) *
              |(Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j) * esym (deltaVec p) j| :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 3 k, (1 / 2 : ℝ) * Delta2 p * ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / 2 : ℝ) * Delta2 p * ∑ j ∈ Finset.Icc 3 k, ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) :=
            (Finset.mul_sum _ _ _).symm
    have hpair := sum_Icc3_pair_le (k := k) (fun j => (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2))
      (fun j => by positivity)
    have hpair_le : ∑ t ∈ Finset.range k,
        ((n : ℝ) ^ (2 * (t + 1) + 1 - 2) * A ^ ((2 * (t + 1) + 1 - 1) / 2) +
         (n : ℝ) ^ (2 * (t + 1) + 2 - 2) * A ^ ((2 * (t + 1) + 2 - 1) / 2)) ≤
        (3 / 2 : ℝ) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (1 / 20 : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h1 : 2 * (t + 1) + 1 - 2 = 2 * t + 1 := by omega
      have h2 : (2 * (t + 1) + 1 - 1) / 2 = t + 1 := by omega
      have h3 : 2 * (t + 1) + 2 - 2 = 2 * (t + 1) := by omega
      have h4 : (2 * (t + 1) + 2 - 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3, h4]
      have heven : (n : ℝ) ^ (2 * (t + 1)) * A ^ (t + 1) = (1 / 20 : ℝ) ^ (t + 1) := by
        rw [pow_mul, ← mul_pow, hα]
      have hodd : (n : ℝ) ^ (2 * t + 1) * A ^ (t + 1) ≤ (1 / 2 : ℝ) * (1 / 20 : ℝ) ^ (t + 1) := by
        have hmul : (n : ℝ) * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) = (1 / 20 : ℝ) ^ (t + 1) := by
          rw [← mul_assoc, ← pow_succ', show 2 * t + 1 + 1 = 2 * (t + 1) by omega, heven]
        have hge : 2 * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) ≤ (n : ℝ) * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
        linarith
      have hpow20 : (1 / 20 : ℝ) ^ (t + 1) = (1 / 20 : ℝ) * (1 / 20 : ℝ) ^ t := pow_succ' _ _
      linarith [hodd, heven, hpow20]
    have hgeom := geom_sum_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) k
    have hbound : ∑ j ∈ Finset.Icc 3 k, ((n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) ≤ 3 / 38 := by
      calc _ ≤ (3 / 2 : ℝ) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (1 / 20 : ℝ) ^ t := le_trans hpair hpair_le
        _ ≤ (3 / 2 : ℝ) * (1 / 20 : ℝ) * (1 / (1 - 1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = 3 / 38 := by norm_num
    have hfinal := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (1 / 2 : ℝ) * Delta2 p by positivity)
    linarith
  · have hzero : Re p k = 0 := by
      rw [Re_eq_sum hm1 p hp_sum k]
      have hemp : Finset.Icc 3 k = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    rw [hzero, abs_zero, mul_zero]; positivity

/-- Corollary: `(k - 2)! * |esym p k - e0 m k| ≤ (55 / 100) * Δ` for all `k ≤ n`. -/
private lemma abs_esym_sub_e0_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk : k ≤ n) :
    (Nat.factorial (k - 2) : ℝ) * |esym p k - e0 m k| ≤ (55 / 100 : ℝ) * Delta2 p := by
  have hm1 : 1 ≤ m := by omega
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  by_cases hk2 : 2 ≤ k
  · have hrew : esym p k - e0 m k = -(1 / 2 : ℝ) * c2 m k * Delta2 p + Re p k := by unfold Re; ring
    rw [hrew]
    have hRe := abs_Re_le hn hm p hp hp_sum hp_max hk
    have hc2_nn : 0 ≤ c2 m k := by unfold c2; simp [hk2]; positivity
    have hc2_le : (Nat.factorial (k - 2) : ℝ) * c2 m k ≤ 1 := by
      unfold c2; simp only [hk2, ↓reduceIte]
      have hch := choose_div_pow_le_inv_fact (show m - 2 ≤ m by omega) hm1 (k := k - 2)
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 2)
      calc (Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2))
          ≤ (Nat.factorial (k - 2) : ℝ) * (1 / (Nat.factorial (k - 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
        _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
    calc (Nat.factorial (k - 2) : ℝ) * |-(1 / 2 : ℝ) * c2 m k * Delta2 p + Re p k|
        ≤ (Nat.factorial (k - 2) : ℝ) * (|-(1 / 2 : ℝ) * c2 m k * Delta2 p| + |Re p k|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = (1 / 2 : ℝ) * ((Nat.factorial (k - 2) : ℝ) * c2 m k) * Delta2 p +
            (Nat.factorial (k - 2) : ℝ) * |Re p k| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg hc2_nn, abs_of_nonneg hΔ_nn]; ring
      _ ≤ (1 / 2 : ℝ) * 1 * Delta2 p + (4 / 100 : ℝ) * Delta2 p := by
          have := mul_le_mul_of_nonneg_right hc2_le (show 0 ≤ (1 / 2 : ℝ) * Delta2 p by positivity)
          linarith
      _ ≤ (55 / 100 : ℝ) * Delta2 p := by linarith
  · have h01 : esym p k - e0 m k = 0 := by
      obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
      obtain ⟨h0, h1⟩ := e0_zero_one hm1
      rcases k with _ | _ | k'
      · linarith
      · linarith
      · omega
    rw [h01, abs_zero, mul_zero]; positivity

/-- Exact cancellation identity for `n * choose (m - j) (k - j) / m^(k - j) - choose (m - j) (k - 1 - j) / m^(k - 1 - j)`. -/
private lemma choose_cancel_id {m n k j : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hjk : j ≤ k) :
    (n : ℝ) * ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) -
      (if j ≤ k - 1 then (Nat.choose (m - j) (k - 1 - j) : ℝ) / (m : ℝ) ^ (k - 1 - j) else 0) =
      ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
        ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
          ((m : ℝ) - (k : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith
  have hmk_ne : (m : ℝ) - (k : ℝ) + 1 ≠ 0 := ne_of_gt hmk_pos
  by_cases hjlt : j ≤ k - 1
  · simp only [hjlt, ↓reduceIte]
    have hnat := Nat.choose_succ_right_eq (m - j) (k - 1 - j)
    have h1 : k - 1 - j + 1 = k - j := by omega
    have h2 : m - j - (k - 1 - j) = m - k + 1 := by omega
    rw [h1, h2] at hnat
    have hreal : (Nat.choose (m - j) (k - j) : ℝ) * ((k : ℝ) - (j : ℝ)) =
        (Nat.choose (m - j) (k - 1 - j) : ℝ) * ((m : ℝ) - (k : ℝ) + 1) := by
      have hcast : ((Nat.choose (m - j) (k - j) * (k - j) : ℕ) : ℝ) =
          ((Nat.choose (m - j) (k - 1 - j) * (m - k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hjk, Nat.cast_sub hkm] at hcast
      exact hcast
    have hpow : (m : ℝ) ^ (k - j) = (m : ℝ) ^ (k - 1 - j) * (m : ℝ) := by
      rw [← pow_succ, h1]
    have hpow_ne : (m : ℝ) ^ (k - 1 - j) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    rw [hpow]
    field_simp [hmk_ne, hpow_ne, hm_ne]
    nlinarith [hreal]
  · simp only [hjlt, ↓reduceIte, sub_zero]
    have hjk_eq : j = k := by omega
    subst hjk_eq
    have : ((n : ℝ) - (j : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((j : ℝ) - 1) =
        (n : ℝ) * ((m : ℝ) - (j : ℝ) + 1) := by ring
    rw [this, mul_div_cancel_right₀ _ hmk_ne, mul_comm]

/-- Lemma 2.3(3b) — `n * Re p k - Re p (k - 1)` bound. -/
private lemma abs_nRe_sub_Re_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.factorial (k - 2) : ℝ) * |(n : ℝ) * Re p k - Re p (k - 1)| ≤
      ((4 / 100 : ℝ) * ((n - k : ℕ) : ℝ) + 16 / 100) * Delta2 p := by
  have hm1 : 1 ≤ m := by omega
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  by_cases hk3 : 3 ≤ k
  · let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    obtain ⟨hA_pos, hA_le, _, hδ_abs, hΔ_le⟩ := case2_delta_hyps hn hm p hp hp_sum hp_max
    have hδ_sum : ∑ i : Fin m, deltaVec p i = 0 := deltaVec_sum_zero hm1 p hp_sum
    have he_bd := esym_delta_bound (deltaVec p) A (le_of_lt hA_pos) hA_le hδ_abs hδ_sum hΔ_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
    have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hkm : k ≤ m := le_trans hkn (hm_ge_n hn hm).1
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
    have hratio : (m : ℝ) / ((m : ℝ) - (k : ℝ) + 1) ≤ 1001 / 1000 := by
      rw [div_le_div_iff₀ hmk_pos (by norm_num)]
      nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
    -- Rewrite n * Re p k - Re p (k - 1) as a single sum over Icc 3 k
    have hdiff :
        (n : ℝ) * Re p k - Re p (k - 1) =
          ∑ j ∈ Finset.Icc 3 k,
            ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
              ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                ((m : ℝ) - (k : ℝ) + 1)) * esym (deltaVec p) j := by
      rw [Re_eq_sum hm1 p hp_sum k, Re_eq_sum hm1 p hp_sum (k - 1), Finset.mul_sum]
      have hsub :
          ∑ j ∈ Finset.Icc 3 (k - 1),
              (Nat.choose (m - j) (k - 1 - j) : ℝ) / (m : ℝ) ^ (k - 1 - j) * esym (deltaVec p) j =
            ∑ j ∈ Finset.Icc 3 k,
              (if j ≤ k - 1 then (Nat.choose (m - j) (k - 1 - j) : ℝ) / (m : ℝ) ^ (k - 1 - j) else 0) *
                esym (deltaVec p) j := by
        have hIcc : Finset.Icc 3 k = insert k (Finset.Icc 3 (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hk_not : k ∉ Finset.Icc 3 (k - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hk_not]
        have hlt : ¬ (k ≤ k - 1) := by omega
        simp only [hlt, ↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
        simp [hj']
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [← mul_assoc, ← sub_mul, choose_cancel_id hk1 hkm hjk]
    rw [hdiff]
    let r : ℝ := ((n - k : ℕ) : ℝ)
    have hr_eq : (n : ℝ) - (k : ℝ) = r := by dsimp only [r]; rw [Nat.cast_sub hkn]
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hterm_le : ∀ j ∈ Finset.Icc 3 k,
        (Nat.factorial (k - 2) : ℝ) *
          |((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
            ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
              ((m : ℝ) - (k : ℝ) + 1)) * esym (deltaVec p) j| ≤
          (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p *
            ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by
      intro j hj
      have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hj3R : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      have hfac_abs : |(((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
          ((m : ℝ) - (k : ℝ) + 1)| ≤ (1001 / 1000 : ℝ) * (r + (j : ℝ)) := by
        rw [hr_eq]
        have hnum_nn : 0 ≤ (r + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1) := by
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
        have hnum_le : (r + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1) ≤ (r + (j : ℝ)) * (m : ℝ) := by
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        rw [abs_of_nonneg (div_nonneg hnum_nn (le_of_lt hmk_pos))]
        calc ((r + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) - (k : ℝ) + 1)
            ≤ ((r + (j : ℝ)) * (m : ℝ)) / ((m : ℝ) - (k : ℝ) + 1) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hmk_pos)
          _ = (r + (j : ℝ)) * ((m : ℝ) / ((m : ℝ) - (k : ℝ) + 1)) := by ring
          _ ≤ (r + (j : ℝ)) * (1001 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hratio (by linarith)
          _ = (1001 / 1000 : ℝ) * (r + (j : ℝ)) := by ring
      have hch := choose_div_pow_le_inv_fact (show m - j ≤ m by omega) hm1 (k := k - j)
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - j) : ℝ) := by exact_mod_cast Nat.factorial_pos (k - j)
      have hfr := fact_le_pow_mul_fact (show k - j ≤ k - 2 by omega) (show k - 2 ≤ n by omega)
      have hcoef : (Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) ≤
          (n : ℝ) ^ (j - 2) := by
        refine le_trans (mul_le_mul_of_nonneg_left hch (by positivity)) ?_
        rw [mul_one_div, div_le_iff₀ hf_pos]
        rw [show k - 2 - (k - j) = j - 2 by omega] at hfr
        exact hfr
      have hed := he_bd.2.2.2 j hj3
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      calc (Nat.factorial (k - 2) : ℝ) *
            (((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
              |(((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                ((m : ℝ) - (k : ℝ) + 1)| * |esym (deltaVec p) j|)
          = ((Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j))) *
              (|(((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                ((m : ℝ) - (k : ℝ) + 1)| * |esym (deltaVec p) j|) := by ring
        _ ≤ (n : ℝ) ^ (j - 2) * (((1001 / 1000 : ℝ) * (r + (j : ℝ))) *
              ((1 / 2 : ℝ) * Delta2 p * A ^ ((j - 1) / 2))) := by
            refine mul_le_mul hcoef (mul_le_mul hfac_abs hed (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p *
              ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by ring
    have hsum1 :
        (Nat.factorial (k - 2) : ℝ) *
          |∑ j ∈ Finset.Icc 3 k,
            ((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
              ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                ((m : ℝ) - (k : ℝ) + 1)) * esym (deltaVec p) j| ≤
          (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p *
            ∑ j ∈ Finset.Icc 3 k, ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) := by
      calc _ ≤ (Nat.factorial (k - 2) : ℝ) *
            ∑ j ∈ Finset.Icc 3 k,
              |((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
                ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                  ((m : ℝ) - (k : ℝ) + 1)) * esym (deltaVec p) j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ j ∈ Finset.Icc 3 k, (Nat.factorial (k - 2) : ℝ) *
              |((Nat.choose (m - j) (k - j) : ℝ) / (m : ℝ) ^ (k - j)) *
                ((((n : ℝ) - (k : ℝ) + (j : ℝ)) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
                  ((m : ℝ) - (k : ℝ) + 1)) * esym (deltaVec p) j| :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 3 k, (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p *
              ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) :=
            Finset.sum_le_sum hterm_le
        _ = (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p *
              ∑ j ∈ Finset.Icc 3 k, ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) :=
            (Finset.mul_sum _ _ _).symm
    have hpair := sum_Icc3_pair_le (k := k)
      (fun j => (r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2))
      (fun j => by positivity)
    have hpair_le :
        ∑ t ∈ Finset.range k,
          ((r + ((2 * (t + 1) + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (2 * (t + 1) + 1 - 2) * A ^ ((2 * (t + 1) + 1 - 1) / 2) +
           (r + ((2 * (t + 1) + 2 : ℕ) : ℝ)) * (n : ℝ) ^ (2 * (t + 1) + 2 - 2) * A ^ ((2 * (t + 1) + 2 - 1) / 2)) ≤
          ((3 / 2 : ℝ) * r + 11 / 2) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (1 / 20 : ℝ) ^ t +
          (3 : ℝ) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (t : ℝ) * (1 / 20 : ℝ) ^ t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h1 : 2 * (t + 1) + 1 - 2 = 2 * t + 1 := by omega
      have h2 : (2 * (t + 1) + 1 - 1) / 2 = t + 1 := by omega
      have h3 : 2 * (t + 1) + 2 - 2 = 2 * (t + 1) := by omega
      have h4 : (2 * (t + 1) + 2 - 1) / 2 = t + 1 := by omega
      rw [h1, h2, h3, h4]
      have heven : (n : ℝ) ^ (2 * (t + 1)) * A ^ (t + 1) = (1 / 20 : ℝ) ^ (t + 1) := by
        rw [pow_mul, ← mul_pow, hα]
      have hodd : (n : ℝ) ^ (2 * t + 1) * A ^ (t + 1) ≤ (1 / 2 : ℝ) * (1 / 20 : ℝ) ^ (t + 1) := by
        have hmul : (n : ℝ) * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) = (1 / 20 : ℝ) ^ (t + 1) := by
          rw [← mul_assoc, ← pow_succ', show 2 * t + 1 + 1 = 2 * (t + 1) by omega, heven]
        have hge : 2 * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) ≤ (n : ℝ) * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
        linarith
      have hc1 : ((2 * (t + 1) + 1 : ℕ) : ℝ) = 2 * (t : ℝ) + 3 := by push_cast; ring
      have hc2 : ((2 * (t + 1) + 2 : ℕ) : ℝ) = 2 * (t : ℝ) + 4 := by push_cast; ring
      rw [hc1, hc2, mul_assoc (r + (2 * (t : ℝ) + 3)), mul_assoc (r + (2 * (t : ℝ) + 4)), heven]
      have hodd_mul : (r + (2 * (t : ℝ) + 3)) * ((n : ℝ) ^ (2 * t + 1) * A ^ (t + 1)) ≤
          (r + (2 * (t : ℝ) + 3)) * ((1 / 2 : ℝ) * (1 / 20 : ℝ) ^ (t + 1)) :=
        mul_le_mul_of_nonneg_left hodd (by positivity)
      have hpow20 : (1 / 20 : ℝ) ^ (t + 1) = (1 / 20 : ℝ) * (1 / 20 : ℝ) ^ t := pow_succ' _ _
      rw [hpow20] at hodd_mul ⊢
      linarith
    have hgeom0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) k
    have hgeom1 := geom_sum1_k_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) k
    have hbound : ∑ j ∈ Finset.Icc 3 k, ((r + (j : ℝ)) * (n : ℝ) ^ (j - 2) * A ^ ((j - 1) / 2)) ≤
        (3 / 38 : ℝ) * r + 215 / 722 := by
      have h1 : ((3 / 2 : ℝ) * r + 11 / 2) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (1 / 20 : ℝ) ^ t ≤
          ((3 / 2 : ℝ) * r + 11 / 2) * (1 / 20 : ℝ) * (1 / (1 - 1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom0 (by positivity)
      have h2 : (3 : ℝ) * (1 / 20 : ℝ) * ∑ t ∈ Finset.range k, (t : ℝ) * (1 / 20 : ℝ) ^ t ≤
          (3 : ℝ) * (1 / 20 : ℝ) * ((1 / 20 : ℝ) / (1 - 1 / 20 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hgeom1 (by norm_num)
      have h3 : ((3 / 2 : ℝ) * r + 11 / 2) * (1 / 20 : ℝ) * (1 / (1 - 1 / 20 : ℝ)) +
          (3 : ℝ) * (1 / 20 : ℝ) * ((1 / 20 : ℝ) / (1 - 1 / 20 : ℝ) ^ 2) =
          (3 / 38 : ℝ) * r + 215 / 722 := by ring
      linarith [hpair, hpair_le, h1, h2, h3]
    have hfinal := mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p by positivity)
    have hcmp : (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * Delta2 p * ((3 / 38 : ℝ) * r + 215 / 722) ≤
        ((4 / 100 : ℝ) * r + 16 / 100) * Delta2 p := by
      have hcoeff : (1001 / 1000 : ℝ) * (1 / 2 : ℝ) * ((3 / 38 : ℝ) * r + 215 / 722) ≤
          (4 / 100 : ℝ) * r + 16 / 100 := by linarith
      have := mul_le_mul_of_nonneg_right hcoeff hΔ_nn
      linarith
    linarith
  · have hz1 : Re p k = 0 := by
      rw [Re_eq_sum hm1 p hp_sum k, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hz2 : Re p (k - 1) = 0 := by
      rw [Re_eq_sum hm1 p hp_sum (k - 1), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [hz1, hz2, mul_zero, sub_zero, abs_zero, mul_zero]; positivity

/-- Lemma 2.3(3c) — `n * (esym p k - e0 m k) - (esym p (k - 1) - e0 m (k - 1))` bound. -/
private lemma abs_n_esym_diff_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.factorial (k - 2) : ℝ) *
      |(n : ℝ) * (esym p k - e0 m k) - (esym p (k - 1) - e0 m (k - 1))| ≤
      ((55 / 100 : ℝ) * ((n - k : ℕ) : ℝ) + 117 / 100) * Delta2 p := by
  have hm1 : 1 ≤ m := by omega
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  by_cases hk2 : 2 ≤ k
  · have hrew : (n : ℝ) * (esym p k - e0 m k) - (esym p (k - 1) - e0 m (k - 1)) =
        -(1 / 2 : ℝ) * ((n : ℝ) * c2 m k - c2 m (k - 1)) * Delta2 p +
          ((n : ℝ) * Re p k - Re p (k - 1)) := by
      unfold Re; ring
    rw [hrew]
    have hRe := abs_nRe_sub_Re_le hn hm p hp hp_sum hp_max hk1 hkn
    -- Bound (k - 2)! * |n * c2 m k - c2 m (k - 1)| via choose_cancel_id with j = 2
    have hkm : k ≤ m := le_trans hkn (hm_ge_n hn hm).1
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) + 1 := by
      have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hratio : (m : ℝ) / ((m : ℝ) - (k : ℝ) + 1) ≤ 1001 / 1000 := by
      rw [div_le_div_iff₀ hmk_pos (by norm_num)]
      nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have hc2_id : (n : ℝ) * c2 m k - c2 m (k - 1) =
        ((Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2)) *
          ((((n : ℝ) - (k : ℝ) + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
            ((m : ℝ) - (k : ℝ) + 1)) := by
      have hcid := choose_cancel_id (m := m) (n := n) (k := k) (j := 2) hk1 hkm hk2
      unfold c2
      simp only [hk2, ↓reduceIte]
      simpa only [Nat.cast_ofNat] using hcid
    let r : ℝ := ((n - k : ℕ) : ℝ)
    have hr_eq : (n : ℝ) - (k : ℝ) = r := by dsimp only [r]; rw [Nat.cast_sub hkn]
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hfac_abs : |(((n : ℝ) - (k : ℝ) + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) /
        ((m : ℝ) - (k : ℝ) + 1)| ≤ (1001 / 1000 : ℝ) * (r + 2) := by
      rw [hr_eq]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hnum_nn : 0 ≤ (r + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1) := by
        nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
      have hnum_le : (r + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1) ≤ (r + 2) * (m : ℝ) := by nlinarith
      rw [abs_of_nonneg (div_nonneg hnum_nn (le_of_lt hmk_pos))]
      calc ((r + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) - (k : ℝ) + 1)
          ≤ ((r + 2) * (m : ℝ)) / ((m : ℝ) - (k : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hmk_pos)
        _ = (r + 2) * ((m : ℝ) / ((m : ℝ) - (k : ℝ) + 1)) := by ring
        _ ≤ (r + 2) * (1001 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hratio (by linarith)
        _ = (1001 / 1000 : ℝ) * (r + 2) := by ring
    have hc2_bd : (Nat.factorial (k - 2) : ℝ) * |(n : ℝ) * c2 m k - c2 m (k - 1)| ≤
        (1001 / 1000 : ℝ) * (r + 2) := by
      rw [hc2_id, abs_mul, abs_of_nonneg (by positivity)]
      have hch := choose_div_pow_le_inv_fact (show m - 2 ≤ m by omega) hm1 (k := k - 2)
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 2)
      have h1 : (Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2)) ≤ 1 := by
        calc _ ≤ (Nat.factorial (k - 2) : ℝ) * (1 / (Nat.factorial (k - 2) : ℝ)) :=
              mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
          _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
      calc (Nat.factorial (k - 2) : ℝ) *
            (((Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2)) *
              |(((n : ℝ) - (k : ℝ) + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) - (k : ℝ) + 1)|)
          = ((Nat.factorial (k - 2) : ℝ) * ((Nat.choose (m - 2) (k - 2) : ℝ) / (m : ℝ) ^ (k - 2))) *
              |(((n : ℝ) - (k : ℝ) + 2) * (m : ℝ) - (n : ℝ) * ((k : ℝ) - 1)) / ((m : ℝ) - (k : ℝ) + 1)| := by ring
        _ ≤ 1 * ((1001 / 1000 : ℝ) * (r + 2)) := mul_le_mul h1 hfac_abs (abs_nonneg _) zero_le_one
        _ = (1001 / 1000 : ℝ) * (r + 2) := one_mul _
    calc (Nat.factorial (k - 2) : ℝ) *
          |-(1 / 2 : ℝ) * ((n : ℝ) * c2 m k - c2 m (k - 1)) * Delta2 p + ((n : ℝ) * Re p k - Re p (k - 1))|
        ≤ (Nat.factorial (k - 2) : ℝ) *
            (|-(1 / 2 : ℝ) * ((n : ℝ) * c2 m k - c2 m (k - 1)) * Delta2 p| + |(n : ℝ) * Re p k - Re p (k - 1)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = (1 / 2 : ℝ) * ((Nat.factorial (k - 2) : ℝ) * |(n : ℝ) * c2 m k - c2 m (k - 1)|) * Delta2 p +
            (Nat.factorial (k - 2) : ℝ) * |(n : ℝ) * Re p k - Re p (k - 1)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hΔ_nn]
          ring
      _ ≤ (1 / 2 : ℝ) * ((1001 / 1000 : ℝ) * (r + 2)) * Delta2 p + ((4 / 100 : ℝ) * r + 16 / 100) * Delta2 p := by
          have := mul_le_mul_of_nonneg_right hc2_bd (show 0 ≤ (1 / 2 : ℝ) * Delta2 p by positivity)
          linarith
      _ ≤ ((55 / 100 : ℝ) * r + 117 / 100) * Delta2 p := by
          have hc : (1 / 2 : ℝ) * ((1001 / 1000 : ℝ) * (r + 2)) + ((4 / 100 : ℝ) * r + 16 / 100) ≤
              (55 / 100 : ℝ) * r + 117 / 100 := by linarith
          have := mul_le_mul_of_nonneg_right hc hΔ_nn
          linarith
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
    obtain ⟨h0, h1⟩ := e0_zero_one hm1
    simp [he0, he1, h0, h1]; positivity

/-- Helper: `choose (r + 2) 2 ≤ (r + 2)^2` and `(r + 2)^2 * x^r` sum bound. -/
private lemma choose_add2_two_le (r : ℕ) : (Nat.choose (r + 2) 2 : ℝ) ≤ ((r : ℝ) + 2) ^ 2 := by
  have h : 2 * Nat.choose (r + 2) 2 = (r + 2) * (r + 1) := by
    have h1 := Nat.choose_succ_right_eq (r + 2) 1
    simp only [Nat.reduceAdd, Nat.choose_one_right, show r + 2 - 1 = r + 1 by omega] at h1
    linarith
  have hreal : 2 * (Nat.choose (r + 2) 2 : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
    exact_mod_cast h
  nlinarith

/-- Lemma 2.3(3d) — `RT` remainder bound: `(k - 1)! * |RT p k| ≤ (7 / 100) * Δ`. -/
private lemma abs_RT_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.factorial (k - 1) : ℝ) * |RT p k| ≤ (7 / 100 : ℝ) * Delta2 p := by
  have hm3 : 3 ≤ m := (hm_ge_n hn hm).2.1
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  obtain ⟨hA_pos, hA_le, hinv_le, hδ_abs, hΔ_le⟩ := case2_delta_hyps hn hm p hp hp_sum hp_max
  obtain ⟨hRS2, hRS3, hRS4, hRS5⟩ := abs_RS_bounds hm1 p A (le_of_lt hA_pos) hinv_le hδ_abs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos hn_pos 4]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith [hα]
  have hn2m : (n : ℝ) ^ 2 / (m : ℝ) ≤ 1 / 1600 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hnm : (n : ℝ) / (m : ℝ) ≤ 1 / 3200 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have h4 : (8 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    linarith
  rw [RT_eq_sum hm3 p hp_sum k]
  -- Split into three triangle-inequality sums: (a) Re, (b) esym - e0, (c) RS * esym
  have htri :
      (Nat.factorial (k - 1) : ℝ) * |∑ r ∈ Finset.range k, (-1 : ℝ) ^ r *
        ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
          ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
          RS p (r + 2) * esym p (k - 1 - r))| ≤
        (∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)|) +
        (∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) *
          Delta2 p * |esym p (k - 1 - r) - e0 m (k - 1 - r)|) +
        (∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * |RS p (r + 2)| * esym p (k - 1 - r)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc _ ≤ (Nat.factorial (k - 1) : ℝ) * ∑ r ∈ Finset.range k,
            |(-1 : ℝ) ^ r * ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
              RS p (r + 2) * esym p (k - 1 - r))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) *
            |(1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
              RS p (r + 2) * esym p (k - 1 - r)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          have he_nn : 0 ≤ esym p (k - 1 - r) := esymOn_nonneg Finset.univ p hp _
          have h1 := abs_add_le ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)))
            (RS p (r + 2) * esym p (k - 1 - r))
          have h2 := abs_add_le ((1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r))
            (((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)))
          have ha1 : |(1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r)| = (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          have ha2 : |((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r))| =
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * |esym p (k - 1 - r) - e0 m (k - 1 - r)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          have ha3 : |RS p (r + 2) * esym p (k - 1 - r)| = |RS p (r + 2)| * esym p (k - 1 - r) := by
            rw [abs_mul, abs_of_nonneg he_nn]
          have hsum_abs : |(1 / (m : ℝ) ^ (r + 1)) * Re p (k - 1 - r) +
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * (esym p (k - 1 - r) - e0 m (k - 1 - r)) +
              RS p (r + 2) * esym p (k - 1 - r)| ≤
              (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)| +
              ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p * |esym p (k - 1 - r) - e0 m (k - 1 - r)| +
              |RS p (r + 2)| * esym p (k - 1 - r) := by linarith
          have hm_le := mul_le_mul_of_nonneg_left hsum_abs (show (0 : ℝ) ≤ (Nat.factorial (k - 1) : ℝ) by positivity)
          linarith
  -- Sum (a) ≤ (1 / 1000) * Δ
  have hSa : ∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)| ≤
      (1 / 1000 : ℝ) * Delta2 p := by
    have hterm : ∀ r ∈ Finset.range k,
        (Nat.factorial (k - 1) : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)| ≤
          ((4 / 100 : ℝ) * (1 / 1600 : ℝ) * Delta2 p) * (1 / 2 : ℝ) ^ r := by
      intro r hr
      by_cases hs : 3 ≤ k - 1 - r
      · have hRe := abs_Re_le hn hm p hp hp_sum hp_max (k := k - 1 - r) (by omega)
        have hf_le := fact_le_pow_mul_fact (show k - 1 - r - 2 ≤ k - 1 by omega) (show k - 1 ≤ n by omega)
        have hsub : k - 1 - (k - 1 - r - 2) = r + 2 := by omega
        rw [hsub] at hf_le
        have h1 : (Nat.factorial (k - 1) : ℝ) * |Re p (k - 1 - r)| ≤ (n : ℝ) ^ (r + 2) * ((4 / 100 : ℝ) * Delta2 p) := by
          calc (Nat.factorial (k - 1) : ℝ) * |Re p (k - 1 - r)|
              ≤ ((n : ℝ) ^ (r + 2) * (Nat.factorial (k - 1 - r - 2) : ℝ)) * |Re p (k - 1 - r)| :=
                mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
            _ = (n : ℝ) ^ (r + 2) * ((Nat.factorial (k - 1 - r - 2) : ℝ) * |Re p (k - 1 - r)|) := by ring
            _ ≤ (n : ℝ) ^ (r + 2) * ((4 / 100 : ℝ) * Delta2 p) := mul_le_mul_of_nonneg_left hRe (by positivity)
        have hpow_le : (n : ℝ) ^ (r + 2) / (m : ℝ) ^ (r + 1) ≤ (1 / 1600 : ℝ) * (1 / 2 : ℝ) ^ r := by
          have hrew : (n : ℝ) ^ (r + 2) / (m : ℝ) ^ (r + 1) =
              ((n : ℝ) ^ 2 / (m : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ r := by
            rw [div_pow, show r + 2 = 2 + r by omega, pow_add, pow_succ']; ring
          rw [hrew]
          exact mul_le_mul hn2m (pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) / (m : ℝ) ≤ 1 / 2) r)
            (by positivity) (by norm_num)
        calc (Nat.factorial (k - 1) : ℝ) * (1 / (m : ℝ) ^ (r + 1)) * |Re p (k - 1 - r)|
            = (1 / (m : ℝ) ^ (r + 1)) * ((Nat.factorial (k - 1) : ℝ) * |Re p (k - 1 - r)|) := by ring
          _ ≤ (1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) ^ (r + 2) * ((4 / 100 : ℝ) * Delta2 p)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((n : ℝ) ^ (r + 2) / (m : ℝ) ^ (r + 1)) * ((4 / 100 : ℝ) * Delta2 p) := by ring
          _ ≤ ((1 / 1600 : ℝ) * (1 / 2 : ℝ) ^ r) * ((4 / 100 : ℝ) * Delta2 p) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = ((4 / 100 : ℝ) * (1 / 1600 : ℝ) * Delta2 p) * (1 / 2 : ℝ) ^ r := by ring
      · have hz : Re p (k - 1 - r) = 0 := by
          rw [Re_eq_sum hm1 p hp_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        rw [hz, abs_zero, mul_zero]; positivity
    calc _ ≤ ∑ r ∈ Finset.range k, ((4 / 100 : ℝ) * (1 / 1600 : ℝ) * Delta2 p) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum hterm
      _ = ((4 / 100 : ℝ) * (1 / 1600 : ℝ) * Delta2 p) * ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 / 100 : ℝ) * (1 / 1600 : ℝ) * Delta2 p) * (1 / (1 - 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le (by norm_num) (by norm_num) k) (by positivity)
      _ ≤ (1 / 1000 : ℝ) * Delta2 p := by linarith
  -- Sum (b) ≤ (30 / 1000) * Δ
  have hSb : ∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) *
      Delta2 p * |esym p (k - 1 - r) - e0 m (k - 1 - r)| ≤ (30 / 1000 : ℝ) * Delta2 p := by
    -- Split r = 0 and r ≥ 1
    rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
    have h0 : (Nat.factorial (k - 1 + 1 - 1) : ℝ) * ((Nat.choose (0 + 2) 2 : ℝ) / (m : ℝ) ^ 0) *
        Delta2 p * |esym p (k - 1 + 1 - 1 - 0) - e0 m (k - 1 + 1 - 1 - 0)| ≤ (28 / 1000 : ℝ) * Delta2 p := by
      simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, div_one, mul_one,
        Nat.add_sub_cancel, Nat.sub_zero]
      by_cases hk3 : 3 ≤ k
      · have hes := abs_esym_sub_e0_le hn hm p hp hp_sum hp_max (k := k - 1) (by omega)
        have hf_le := fact_le_pow_mul_fact (show k - 1 - 2 ≤ k - 1 by omega) (show k - 1 ≤ n by omega)
        rw [show k - 1 - (k - 1 - 2) = 2 by omega] at hf_le
        calc (Nat.factorial (k - 1) : ℝ) * Delta2 p * |esym p (k - 1) - e0 m (k - 1)|
            = Delta2 p * ((Nat.factorial (k - 1) : ℝ) * |esym p (k - 1) - e0 m (k - 1)|) := by ring
          _ ≤ A * ((n : ℝ) ^ 2 * ((Nat.factorial (k - 1 - 2) : ℝ) * |esym p (k - 1) - e0 m (k - 1)|)) := by
              refine mul_le_mul hΔ_le ?_ (by positivity) (le_of_lt hA_pos)
              calc (Nat.factorial (k - 1) : ℝ) * |esym p (k - 1) - e0 m (k - 1)|
                  ≤ ((n : ℝ) ^ 2 * (Nat.factorial (k - 1 - 2) : ℝ)) * |esym p (k - 1) - e0 m (k - 1)| :=
                    mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
                _ = _ := by ring
          _ ≤ A * ((n : ℝ) ^ 2 * ((55 / 100 : ℝ) * Delta2 p)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes (by positivity)) (le_of_lt hA_pos)
          _ = ((n : ℝ) ^ 2 * A) * (55 / 100 : ℝ) * Delta2 p := by ring
          _ ≤ (28 / 1000 : ℝ) * Delta2 p := by rw [hα]; linarith
      · obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
        obtain ⟨h0', h1'⟩ := e0_zero_one hm1
        have hzero : esym p (k - 1) - e0 m (k - 1) = 0 := by
          have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl <;> simp [he0, he1, h0', h1']
        rw [hzero, abs_zero, mul_zero]; positivity
    have htail : ∑ r ∈ Finset.range (k - 1),
        (Nat.factorial (k - 1 + 1 - 1) : ℝ) * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) *
          Delta2 p * |esym p (k - 1 + 1 - 1 - (r + 1)) - e0 m (k - 1 + 1 - 1 - (r + 1))| ≤
        (2 / 1000 : ℝ) * Delta2 p := by
      have hterm : ∀ r ∈ Finset.range (k - 1),
          (Nat.factorial (k - 1 + 1 - 1) : ℝ) * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) *
            Delta2 p * |esym p (k - 1 + 1 - 1 - (r + 1)) - e0 m (k - 1 + 1 - 1 - (r + 1))| ≤
            ((55 / 100 : ℝ) * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
              (((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r) := by
        intro r hr
        simp only [Nat.add_sub_cancel]
        by_cases hs : 2 ≤ k - 1 - (r + 1)
        · have hes := abs_esym_sub_e0_le hn hm p hp hp_sum hp_max (k := k - 1 - (r + 1)) (by omega)
          have hf_le := fact_le_pow_mul_fact (show k - 1 - (r + 1) - 2 ≤ k - 1 by omega) (show k - 1 ≤ n by omega)
          rw [show k - 1 - (k - 1 - (r + 1) - 2) = r + 3 by omega] at hf_le
          have hch := choose_add2_two_le (r + 1)
          have hch' : (Nat.choose (r + 1 + 2) 2 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by
            push_cast at hch ⊢; linarith
          have hpow : (n : ℝ) ^ (r + 3) * Delta2 p / (m : ℝ) ^ (r + 1) ≤
              (1 / 20 : ℝ) * (1 / 3200 : ℝ) * (1 / 2 : ℝ) ^ r := by
            have h1 : (n : ℝ) ^ (r + 3) * Delta2 p / (m : ℝ) ^ (r + 1) =
                ((n : ℝ) ^ 2 * Delta2 p) * ((n : ℝ) / (m : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ r := by
              rw [div_pow, show r + 3 = 2 + 1 + r by omega, pow_add, pow_add, pow_one, pow_succ']; ring
            rw [h1]
            have h2 : (n : ℝ) ^ 2 * Delta2 p ≤ 1 / 20 := by
              calc (n : ℝ) ^ 2 * Delta2 p ≤ (n : ℝ) ^ 2 * A := mul_le_mul_of_nonneg_left hΔ_le (by positivity)
                _ = 1 / 20 := hα
            have h3 : ((n : ℝ) ^ 2 * Delta2 p) * ((n : ℝ) / (m : ℝ)) ≤ (1 / 20 : ℝ) * (1 / 3200 : ℝ) :=
              mul_le_mul h2 hnm (by positivity) (by norm_num)
            exact mul_le_mul h3 (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity) (by norm_num)
          calc (Nat.factorial (k - 1) : ℝ) * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) *
                  Delta2 p * |esym p (k - 1 - (r + 1)) - e0 m (k - 1 - (r + 1))|
              ≤ ((n : ℝ) ^ (r + 3) * (Nat.factorial (k - 1 - (r + 1) - 2) : ℝ)) *
                  (((r : ℝ) + 3) ^ 2 / (m : ℝ) ^ (r + 1)) *
                  Delta2 p * |esym p (k - 1 - (r + 1)) - e0 m (k - 1 - (r + 1))| := by
                have hA1 := mul_le_mul hf_le
                  (div_le_div_of_nonneg_right hch' (show (0 : ℝ) ≤ (m : ℝ) ^ (r + 1) by positivity))
                  (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hΔ_nn) (abs_nonneg _)
            _ = (((r : ℝ) + 3) ^ 2 * ((n : ℝ) ^ (r + 3) * Delta2 p / (m : ℝ) ^ (r + 1))) *
                  ((Nat.factorial (k - 1 - (r + 1) - 2) : ℝ) * |esym p (k - 1 - (r + 1)) - e0 m (k - 1 - (r + 1))|) := by ring
            _ ≤ (((r : ℝ) + 3) ^ 2 * ((1 / 20 : ℝ) * (1 / 3200 : ℝ) * (1 / 2 : ℝ) ^ r)) *
                  ((55 / 100 : ℝ) * Delta2 p) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hes (by positivity) (by positivity)
            _ = ((55 / 100 : ℝ) * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
                  (((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r) := by ring
        · obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
          obtain ⟨h0', h1'⟩ := e0_zero_one hm1
          have hzero : esym p (k - 1 - (r + 1)) - e0 m (k - 1 - (r + 1)) = 0 := by
            have : k - 1 - (r + 1) = 0 ∨ k - 1 - (r + 1) = 1 := by omega
            rcases this with h | h <;> rw [h] <;> linarith
          rw [hzero, abs_zero, mul_zero]; positivity
      have hgeom : ∑ r ∈ Finset.range (k - 1), ((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r ≤ 36 := by
        have hexp : ∀ r : ℕ, ((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r =
            (r : ℝ) ^ 2 * (1 / 2 : ℝ) ^ r + 6 * ((r : ℝ) * (1 / 2 : ℝ) ^ r) + 9 * (1 / 2 : ℝ) ^ r := fun r => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (k - 1)
        have g1 := geom_sum1_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (k - 1)
        have g2 := geom_sum2_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (k - 1)
        norm_num at g0 g1 g2
        linarith
      calc _ ≤ ∑ r ∈ Finset.range (k - 1),
              ((55 / 100 : ℝ) * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) * (((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r) :=
            Finset.sum_le_sum hterm
        _ = ((55 / 100 : ℝ) * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
              ∑ r ∈ Finset.range (k - 1), ((r : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
        _ ≤ ((55 / 100 : ℝ) * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) * 36 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (2 / 1000 : ℝ) * Delta2 p := by linarith
    linarith
  -- Sum (c) ≤ (31 / 1000) * Δ
  have hSc : ∑ r ∈ Finset.range k, (Nat.factorial (k - 1) : ℝ) * |RS p (r + 2)| * esym p (k - 1 - r) ≤
      (31 / 1000 : ℝ) * Delta2 p := by
    have hterm_all : ∀ r ∈ Finset.range k,
        (Nat.factorial (k - 1) : ℝ) * |RS p (r + 2)| * esym p (k - 1 - r) ≤
          (n : ℝ) ^ r * |RS p (r + 2)| := by
      intro r hr
      have hrk : r ≤ k - 1 := by have := Finset.mem_range.mp hr; omega
      have hf_le := fact_le_pow_mul_fact (show k - 1 - r ≤ k - 1 by omega) (show k - 1 ≤ n by omega)
      rw [show k - 1 - (k - 1 - r) = r by omega] at hf_le
      have he_le := fact_mul_esym_le_one p hp hp_sum (k - 1 - r)
      have he_nn : 0 ≤ esym p (k - 1 - r) := esymOn_nonneg Finset.univ p hp _
      calc (Nat.factorial (k - 1) : ℝ) * |RS p (r + 2)| * esym p (k - 1 - r)
          ≤ ((n : ℝ) ^ r * (Nat.factorial (k - 1 - r) : ℝ)) * |RS p (r + 2)| * esym p (k - 1 - r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)) he_nn
        _ = (n : ℝ) ^ r * |RS p (r + 2)| * ((Nat.factorial (k - 1 - r) : ℝ) * esym p (k - 1 - r)) := by ring
        _ ≤ (n : ℝ) ^ r * |RS p (r + 2)| * 1 := mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = (n : ℝ) ^ r * |RS p (r + 2)| := mul_one _
    have hbound_r : ∀ r : ℕ, (n : ℝ) ^ r * |RS p (r + 2)| ≤
        (if r = 0 then 0 else if r = 1 then (1 / 40 : ℝ) else if r = 2 then (5 / 1600 : ℝ)
          else (4 : ℝ) * (1 / 20 : ℝ) ^ r) * Delta2 p := by
      intro r
      rcases r with _ | _ | _ | r'
      · simp [hRS2]
      · simp only [zero_add, Nat.reduceEqDiff, ↓reduceIte, pow_one]
        calc (n : ℝ) * |RS p 3| ≤ (n : ℝ) * (A * Delta2 p) := mul_le_mul_of_nonneg_left hRS3 (le_of_lt hn_pos)
          _ = ((n : ℝ) * A) * Delta2 p := by ring
          _ ≤ (1 / 40 : ℝ) * Delta2 p := mul_le_mul_of_nonneg_right hnA hΔ_nn
      · simp only [Nat.reduceEqDiff, ↓reduceIte]
        have hnA2 : (n : ℝ) ^ 2 * A ^ 2 ≤ 1 / 1600 := by
          rw [← mul_pow]; exact le_trans (pow_le_pow_left₀ (by positivity) hnA 2) (by norm_num)
        calc (n : ℝ) ^ 2 * |RS p 4| ≤ (n : ℝ) ^ 2 * (5 * A ^ 2 * Delta2 p) :=
              mul_le_mul_of_nonneg_left hRS4 (by positivity)
          _ = 5 * ((n : ℝ) ^ 2 * A ^ 2) * Delta2 p := by ring
          _ ≤ 5 * (1 / 1600 : ℝ) * Delta2 p := mul_le_mul_of_nonneg_right (by linarith) hΔ_nn
          _ = (5 / 1600 : ℝ) * Delta2 p := by ring
      · have hge5 : 5 ≤ r' + 3 + 2 := by omega
        have hrs := hRS5 (r' + 3 + 2) hge5
        simp only [Nat.add_sub_cancel, Nat.reduceEqDiff, ↓reduceIte] at hrs ⊢
        have h2nA : 2 * (n : ℝ) * A ≤ 1 / 20 := by linarith [hnA]
        calc (n : ℝ) ^ (r' + 3) * |RS p (r' + 3 + 2)|
            ≤ (n : ℝ) ^ (r' + 3) * ((2 : ℝ) ^ (r' + 3 + 2) * A ^ (r' + 3) * Delta2 p) :=
              mul_le_mul_of_nonneg_left hrs (by positivity)
          _ = 4 * (2 * (n : ℝ) * A) ^ (r' + 3) * Delta2 p := by
              rw [pow_add, mul_pow, mul_pow]; norm_num; ring
          _ ≤ 4 * (1 / 20 : ℝ) ^ (r' + 3) * Delta2 p :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2nA _) (by norm_num)) hΔ_nn
    have hsum_c : ∑ r ∈ Finset.range k,
        (if r = 0 then (0 : ℝ) else if r = 1 then 1 / 40 else if r = 2 then 5 / 1600
          else 4 * (1 / 20 : ℝ) ^ r) ≤ 31 / 1000 := by
      have hterm_le : ∀ r : ℕ,
          (if r = 0 then (0 : ℝ) else if r = 1 then 1 / 40 else if r = 2 then 5 / 1600
            else 4 * (1 / 20 : ℝ) ^ r) ≤
          (if r = 1 then 1 / 40 else 0) + (if r = 2 then 5 / 1600 else 0) +
          (if 3 ≤ r then 4 * (1 / 20 : ℝ) ^ r else 0) := by
        intro r
        rcases r with _ | _ | _ | r' <;> simp <;> positivity
      calc ∑ r ∈ Finset.range k,
              (if r = 0 then (0 : ℝ) else if r = 1 then 1 / 40 else if r = 2 then 5 / 1600
                else 4 * (1 / 20 : ℝ) ^ r)
          ≤ (∑ r ∈ Finset.range k, if r = 1 then (1 / 40 : ℝ) else 0) +
            (∑ r ∈ Finset.range k, if r = 2 then (5 / 1600 : ℝ) else 0) +
            (∑ r ∈ Finset.range k, if 3 ≤ r then (4 : ℝ) * (1 / 20 : ℝ) ^ r else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun r _ => hterm_le r)
        _ ≤ 1 / 40 + 5 / 1600 + 4 * (1 / 20 : ℝ) ^ 3 * (1 / (1 - 1 / 20 : ℝ)) := by
            have h1 : ∑ r ∈ Finset.range k, (if r = 1 then (1 / 40 : ℝ) else 0) ≤ 1 / 40 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
            have h2 : ∑ r ∈ Finset.range k, (if r = 2 then (5 / 1600 : ℝ) else 0) ≤ 5 / 1600 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
            have h3 : ∑ r ∈ Finset.range k, (if 3 ≤ r then (4 : ℝ) * (1 / 20 : ℝ) ^ r else 0) ≤
                4 * (1 / 20 : ℝ) ^ 3 * (1 / (1 - 1 / 20 : ℝ)) := by
              have hle3 : ∑ r ∈ Finset.range k, (if 3 ≤ r then (4 : ℝ) * (1 / 20 : ℝ) ^ r else 0) ≤
                  ∑ t ∈ Finset.range k, 4 * (1 / 20 : ℝ) ^ 3 * (1 / 20 : ℝ) ^ t := by
                have hfilt : ∑ r ∈ Finset.range k, (if 3 ≤ r then (4 : ℝ) * (1 / 20 : ℝ) ^ r else 0) =
                    ∑ r ∈ (Finset.range k).filter (fun r => 3 ≤ r), 4 * (1 / 20 : ℝ) ^ r := by
                  rw [Finset.sum_filter]
                rw [hfilt]
                have hbij : ∑ r ∈ (Finset.range k).filter (fun r => 3 ≤ r), 4 * (1 / 20 : ℝ) ^ r =
                    ∑ t ∈ Finset.range (k - 3), 4 * (1 / 20 : ℝ) ^ 3 * (1 / 20 : ℝ) ^ t := by
                  refine Finset.sum_bij (fun r _ => r - 3)
                    (fun r hr => Finset.mem_range.mpr (by
                      simp only [Finset.mem_filter, Finset.mem_range] at hr; omega))
                    (fun r₁ hr₁ r₂ hr₂ h => by
                      simp only [Finset.mem_filter] at hr₁ hr₂; omega)
                    (fun t ht => ⟨t + 3, by
                      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega, by omega⟩)
                    (fun r hr => by
                      simp only [Finset.mem_filter] at hr
                      rw [mul_assoc, ← pow_add, show 3 + (r - 3) = r by omega])
                rw [hbij]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun _ _ _ => by positivity)
              calc _ ≤ 4 * (1 / 20 : ℝ) ^ 3 * ∑ t ∈ Finset.range k, (1 / 20 : ℝ) ^ t := by
                    rw [Finset.mul_sum]; exact hle3
                _ ≤ 4 * (1 / 20 : ℝ) ^ 3 * (1 / (1 - 1 / 20 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (geom_sum_le (by norm_num) (by norm_num) k) (by positivity)
            linarith
        _ ≤ 31 / 1000 := by norm_num
    calc _ ≤ ∑ r ∈ Finset.range k, (n : ℝ) ^ r * |RS p (r + 2)| := Finset.sum_le_sum hterm_all
      _ ≤ ∑ r ∈ Finset.range k,
            (if r = 0 then (0 : ℝ) else if r = 1 then 1 / 40 else if r = 2 then 5 / 1600
              else 4 * (1 / 20 : ℝ) ^ r) * Delta2 p :=
          Finset.sum_le_sum (fun r _ => hbound_r r)
      _ = (∑ r ∈ Finset.range k,
            if r = 0 then (0 : ℝ) else if r = 1 then 1 / 40 else if r = 2 then 5 / 1600
              else 4 * (1 / 20 : ℝ) ^ r) * Delta2 p := (Finset.sum_mul _ _ _).symm
      _ ≤ (31 / 1000 : ℝ) * Delta2 p := mul_le_mul_of_nonneg_right hsum_c hΔ_nn
  linarith

private lemma abs_nRT_Sa {m n : ℕ} (hn : 3 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    ∑ r ∈ Finset.range (n - 1),
        (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * (1 / (m : ℝ) ^ (r + 1)) *
          |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)| ≤
      (1 / 1000 : ℝ) * Delta2 p := by
  have hn2_nat : 2 ≤ n := by omega
  have hm1 : 1 ≤ m := (hm_ge_n hn2_nat hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos hn_pos 4]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
  have hn2m : (n : ℝ) ^ 2 / (m : ℝ) ≤ 1 / 1600 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hnm : (n : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hterm : ∀ r ∈ Finset.range (n - 1),
      (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * (1 / (m : ℝ) ^ (r + 1)) *
        |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)| ≤
        (2 * (1 / 1600 : ℝ) * Delta2 p) * (((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r) := by
    intro r hr
    have hrn : r < n - 1 := Finset.mem_range.mp hr
    have h1 : n - 1 - r - 1 = n - 2 - r := by omega
    have hRe := abs_nRe_sub_Re_le hn2_nat hm p hp hp_sum hp_max (k := n - 1 - r) (by omega) (by omega)
    rw [h1, show n - (n - 1 - r) = r + 1 by omega] at hRe
    by_cases hs : 3 ≤ n - 1 - r
    · have hf_le := fact_le_pow_mul_fact (show n - 1 - r - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
      rw [show n - 2 - (n - 1 - r - 2) = r + 1 by omega] at hf_le
      have hpow : (n : ℝ) * (n : ℝ) ^ (r + 1) / (m : ℝ) ^ (r + 1) ≤ (1 / 1600 : ℝ) * (1 / 2 : ℝ) ^ r := by
        have hrew : (n : ℝ) * (n : ℝ) ^ (r + 1) / (m : ℝ) ^ (r + 1) =
            ((n : ℝ) ^ 2 / (m : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ r := by
          rw [div_pow, pow_succ', pow_succ']; ring
        rw [hrew]
        exact mul_le_mul hn2m (pow_le_pow_left₀ (by positivity) hnm r) (by positivity) (by norm_num)
      calc (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * (1 / (m : ℝ) ^ (r + 1)) *
              |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)|
          ≤ (2 * (n : ℝ) * ((n : ℝ) ^ (r + 1) * (Nat.factorial (n - 1 - r - 2) : ℝ))) * (1 / (m : ℝ) ^ (r + 1)) *
              |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)| := by
            have hA1 := mul_le_mul_of_nonneg_left hf_le (show 0 ≤ 2 * (n : ℝ) by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 (by positivity)) (abs_nonneg _)
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ (r + 1) / (m : ℝ) ^ (r + 1)) *
              ((Nat.factorial (n - 1 - r - 2) : ℝ) * |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)|) := by ring
        _ ≤ 2 * ((1 / 1600 : ℝ) * (1 / 2 : ℝ) ^ r) *
              (((4 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) + 16 / 100) * Delta2 p) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hRe (by positivity) (by positivity)
        _ = (2 * (1 / 1600 : ℝ) * Delta2 p) * (((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r) := by
            push_cast; ring
    · have hz1 : Re p (n - 1 - r) = 0 := by
        rw [Re_eq_sum hm1 p hp_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hz2 : Re p (n - 2 - r) = 0 := by
        rw [Re_eq_sum hm1 p hp_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [hz1, hz2, mul_zero, sub_zero, abs_zero, mul_zero]; positivity
  have hgeom : ∑ r ∈ Finset.range (n - 1),
      (((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r) ≤ 48 / 100 := by
    have hexp : ∀ r : ℕ, ((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r =
        (4 / 100 : ℝ) * ((r : ℝ) * (1 / 2 : ℝ) ^ r) + (20 / 100 : ℝ) * (1 / 2 : ℝ) ^ r := fun r => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 1)
    have g1 := geom_sum1_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 1)
    norm_num at g0 g1; linarith
  calc _ ≤ ∑ r ∈ Finset.range (n - 1),
          (2 * (1 / 1600 : ℝ) * Delta2 p) * (((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r) :=
        Finset.sum_le_sum hterm
    _ = (2 * (1 / 1600 : ℝ) * Delta2 p) *
          ∑ r ∈ Finset.range (n - 1), (((4 / 100 : ℝ) * ((r : ℝ) + 1) + 16 / 100) * (1 / 2 : ℝ) ^ r) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (1 / 1600 : ℝ) * Delta2 p) * (48 / 100 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (1 / 1000 : ℝ) * Delta2 p := by linarith

private lemma abs_nRT_Sb {m n : ℕ} (hn : 3 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    ∑ r ∈ Finset.range (n - 1),
        (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
          |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
            (esym p (n - 2 - r) - e0 m (n - 2 - r))| ≤
      (178 / 1000 : ℝ) * Delta2 p := by
  have hn2_nat : 2 ≤ n := by omega
  have hm1 : 1 ≤ m := (hm_ge_n hn2_nat hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  obtain ⟨hA_pos, _, _, _, hΔ_le⟩ := case2_delta_hyps hn2_nat hm p hp hp_sum hp_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos hn_pos 4]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnm : (n : ℝ) / (m : ℝ) ≤ 1 / 3200 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have h4 : (8 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    linarith
  let C : ℝ := 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)
  have hsplit :
      ∑ r ∈ Finset.range (n - 1),
          C * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
            |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))| =
        (∑ r ∈ Finset.range (n - 2),
          C * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) * Delta2 p *
            |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
              (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))|) +
        C * ((Nat.choose (0 + 2) 2 : ℝ) / (m : ℝ) ^ 0) * Delta2 p *
          |(n : ℝ) * (esym p (n - 1 - 0) - e0 m (n - 1 - 0)) - (esym p (n - 2 - 0) - e0 m (n - 2 - 0))| := by
    conv_lhs => rw [show Finset.range (n - 1) = Finset.range ((n - 2) + 1) by congr 1; omega]
    exact Finset.sum_range_succ' _ (n - 2)
  change ∑ r ∈ Finset.range (n - 1),
      C * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
        |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))| ≤ _
  rw [hsplit]
  have h0 : C * ((Nat.choose (0 + 2) 2 : ℝ) / (m : ℝ) ^ 0) * Delta2 p *
      |(n : ℝ) * (esym p (n - 1 - 0) - e0 m (n - 1 - 0)) - (esym p (n - 2 - 0) - e0 m (n - 2 - 0))| ≤
      (172 / 1000 : ℝ) * Delta2 p := by
    simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, div_one, mul_one, Nat.sub_zero]
    have hdiff0 := abs_n_esym_diff_le hn2_nat hm p hp hp_sum hp_max (k := n - 1) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, show n - (n - 1) = 1 by omega, Nat.cast_one] at hdiff0
    have hf_le := fact_le_pow_mul_fact (show n - 1 - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
    rw [show n - 2 - (n - 1 - 2) = 1 by omega, pow_one] at hf_le
    dsimp only [C]
    calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * Delta2 p *
            |(n : ℝ) * (esym p (n - 1) - e0 m (n - 1)) - (esym p (n - 2) - e0 m (n - 2))|
        ≤ (2 * (n : ℝ) * ((n : ℝ) * (Nat.factorial (n - 1 - 2) : ℝ))) * A *
            |(n : ℝ) * (esym p (n - 1) - e0 m (n - 1)) - (esym p (n - 2) - e0 m (n - 2))| := by
          have h1 : 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) ≤
              2 * (n : ℝ) * ((n : ℝ) * (Nat.factorial (n - 1 - 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
          have h2 := mul_le_mul h1 hΔ_le hΔ_nn (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = 2 * ((n : ℝ) ^ 2 * A) *
            ((Nat.factorial (n - 1 - 2) : ℝ) *
              |(n : ℝ) * (esym p (n - 1) - e0 m (n - 1)) - (esym p (n - 2) - e0 m (n - 2))|) := by ring
      _ ≤ 2 * (1 / 20 : ℝ) * (((55 / 100 : ℝ) * 1 + 117 / 100) * Delta2 p) := by
          rw [hα]; exact mul_le_mul_of_nonneg_left hdiff0 (by norm_num)
      _ = (172 / 1000 : ℝ) * Delta2 p := by ring
  have htail : ∑ r ∈ Finset.range (n - 2),
      C * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) * Delta2 p *
        |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
          (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))| ≤ (6 / 1000 : ℝ) * Delta2 p := by
    have hterm : ∀ r ∈ Finset.range (n - 2),
        C * ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) * Delta2 p *
          |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
            (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))| ≤
          (2 * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
            (((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r) := by
      intro r hr
      have hrn : r < n - 2 := Finset.mem_range.mp hr
      have hdiff_r := abs_n_esym_diff_le hn2_nat hm p hp hp_sum hp_max (k := n - 1 - (r + 1)) (by omega) (by omega)
      rw [show n - 1 - (r + 1) - 1 = n - 2 - (r + 1) by omega,
        show n - (n - 1 - (r + 1)) = r + 2 by omega] at hdiff_r
      by_cases hs : 2 ≤ n - 1 - (r + 1)
      · have hf_le := fact_le_pow_mul_fact (show n - 1 - (r + 1) - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - (r + 1) - 2) = r + 2 by omega] at hf_le
        have hch := choose_add2_two_le (r + 1)
        have hch' : (Nat.choose (r + 1 + 2) 2 : ℝ) ≤ ((r : ℝ) + 3) ^ 2 := by push_cast at hch ⊢; linarith
        have hpow : (n : ℝ) * (n : ℝ) ^ (r + 2) * Delta2 p / (m : ℝ) ^ (r + 1) ≤
            (1 / 20 : ℝ) * (1 / 3200 : ℝ) * (1 / 2 : ℝ) ^ r := by
          have h1 : (n : ℝ) * (n : ℝ) ^ (r + 2) * Delta2 p / (m : ℝ) ^ (r + 1) =
              ((n : ℝ) ^ 2 * Delta2 p) * ((n : ℝ) / (m : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ r := by
            rw [div_pow, show r + 2 = 1 + 1 + r by omega, pow_add, pow_add, pow_one, pow_succ']; ring
          rw [h1]
          have h2 : (n : ℝ) ^ 2 * Delta2 p ≤ 1 / 20 := by
            calc (n : ℝ) ^ 2 * Delta2 p ≤ (n : ℝ) ^ 2 * A := mul_le_mul_of_nonneg_left hΔ_le (by positivity)
              _ = 1 / 20 := hα
          exact mul_le_mul (mul_le_mul h2 hnm (by positivity) (by norm_num))
            (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity) (by norm_num)
        dsimp only [C]
        calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) *
                ((Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1)) * Delta2 p *
                |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
                  (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))|
            ≤ 2 * (n : ℝ) * ((n : ℝ) ^ (r + 2) * (Nat.factorial (n - 1 - (r + 1) - 2) : ℝ)) *
                (((r : ℝ) + 3) ^ 2 / (m : ℝ) ^ (r + 1)) * Delta2 p *
                |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
                  (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))| := by
              have h1 : 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) ≤
                  2 * (n : ℝ) * ((n : ℝ) ^ (r + 2) * (Nat.factorial (n - 1 - (r + 1) - 2) : ℝ)) :=
                mul_le_mul_of_nonneg_left hf_le (by positivity)
              have h2 : (Nat.choose (r + 1 + 2) 2 : ℝ) / (m : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 3) ^ 2 / (m : ℝ) ^ (r + 1) :=
                div_le_div_of_nonneg_right hch' (by positivity)
              have hA1 := mul_le_mul h1 h2 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hΔ_nn) (abs_nonneg _)
          _ = 2 * (((r : ℝ) + 3) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (r + 2) * Delta2 p / (m : ℝ) ^ (r + 1))) *
                ((Nat.factorial (n - 1 - (r + 1) - 2) : ℝ) *
                  |(n : ℝ) * (esym p (n - 1 - (r + 1)) - e0 m (n - 1 - (r + 1))) -
                    (esym p (n - 2 - (r + 1)) - e0 m (n - 2 - (r + 1)))|) := by ring
          _ ≤ 2 * (((r : ℝ) + 3) ^ 2 * ((1 / 20 : ℝ) * (1 / 3200 : ℝ) * (1 / 2 : ℝ) ^ r)) *
                (((55 / 100 : ℝ) * ((r + 2 : ℕ) : ℝ) + 117 / 100) * Delta2 p) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num))
                hdiff_r (by positivity) (by positivity)
          _ = (2 * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
                (((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r) := by
              push_cast; ring
      · obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
        obtain ⟨h0', h1'⟩ := e0_zero_one hm1
        have h1 : n - 1 - (r + 1) = 1 := by omega
        have h2 : n - 2 - (r + 1) = 0 := by omega
        rw [h1, h2, he0, he1, h0', h1']
        simp; positivity
    have hgeom176 : ∑ r ∈ Finset.range (n - 2),
        (((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r) ≤ 176 := by
      have hle : ∀ r : ℕ, ((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r ≤
          (r : ℝ) ^ 3 * (1 / 2 : ℝ) ^ r + 9 * ((r : ℝ) ^ 2 * (1 / 2 : ℝ) ^ r) +
            27 * ((r : ℝ) * (1 / 2 : ℝ) ^ r) + 21 * (1 / 2 : ℝ) ^ r := by
        intro r
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hpoly : ((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) ≤
            (r : ℝ) ^ 3 + 9 * (r : ℝ) ^ 2 + 27 * (r : ℝ) + 21 := by nlinarith
        have := mul_le_mul_of_nonneg_right hpoly (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity)
        linarith
      calc ∑ r ∈ Finset.range (n - 2), _
          ≤ (∑ r ∈ Finset.range (n - 2), (r : ℝ) ^ 3 * (1 / 2 : ℝ) ^ r) +
            9 * (∑ r ∈ Finset.range (n - 2), (r : ℝ) ^ 2 * (1 / 2 : ℝ) ^ r) +
            27 * (∑ r ∈ Finset.range (n - 2), (r : ℝ) * (1 / 2 : ℝ) ^ r) +
            21 * (∑ r ∈ Finset.range (n - 2), (1 / 2 : ℝ) ^ r) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun r _ => by linarith [hle r])
        _ ≤ 26 + 9 * 6 + 27 * 2 + 21 * 2 := by
            have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 2)
            have g1 := geom_sum1_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 2)
            have g2 := geom_sum2_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 2)
            have g3 := geom_sum3_k_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (n - 2)
            norm_num at g0 g1 g2 g3; linarith
        _ = 176 := by norm_num
    calc _ ≤ ∑ r ∈ Finset.range (n - 2),
            (2 * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
              (((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r) :=
          Finset.sum_le_sum hterm
      _ = (2 * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) *
            ∑ r ∈ Finset.range (n - 2),
              (((r : ℝ) + 3) ^ 2 * ((55 / 100 : ℝ) * ((r : ℝ) + 2) + 117 / 100) * (1 / 2 : ℝ) ^ r) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (1 / 20 : ℝ) * (1 / 3200 : ℝ) * Delta2 p) * 176 := mul_le_mul_of_nonneg_left hgeom176 (by positivity)
      _ ≤ (6 / 1000 : ℝ) * Delta2 p := by linarith
  linarith

private lemma abs_nRT_Sc_last {m n : ℕ} (hn : 3 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    (∑ r ∈ Finset.range (n - 1),
        (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * |RS p (r + 2)| *
          |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)|) +
      (2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)) * (n : ℝ) * |RS p (n + 1)| ≤
      (120 / 1000 : ℝ) * Delta2 p := by
  have hn2_nat : 2 ≤ n := by omega
  have hm1 : 1 ≤ m := (hm_ge_n hn2_nat hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  obtain ⟨hA_pos, _, hinv_le, hδ_abs, _⟩ := case2_delta_hyps hn2_nat hm p hp hp_sum hp_max
  obtain ⟨hRS2, hRS3, hRS4, hRS5⟩ := abs_RS_bounds hm1 p A (le_of_lt hA_pos) hinv_le hδ_abs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith [hα]
  let C : ℝ := 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)
  have hdiff_esym : ∀ s : ℕ, 1 ≤ s → s ≤ n - 1 →
      (Nat.factorial s : ℝ) * |(n : ℝ) * esym p s - esym p (s - 1)| ≤ (n : ℝ) := by
    intro s hs1 hsn
    have ha_nn : 0 ≤ (n : ℝ) * esym p s := mul_nonneg (le_of_lt hn_pos) (esymOn_nonneg Finset.univ p hp s)
    have hb_nn : 0 ≤ esym p (s - 1) := esymOn_nonneg Finset.univ p hp (s - 1)
    have ha_le : (Nat.factorial s : ℝ) * ((n : ℝ) * esym p s) ≤ (n : ℝ) := by
      calc (Nat.factorial s : ℝ) * ((n : ℝ) * esym p s)
          = (n : ℝ) * ((Nat.factorial s : ℝ) * esym p s) := by ring
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (fact_mul_esym_le_one p hp hp_sum s) (le_of_lt hn_pos)
        _ = (n : ℝ) := mul_one _
    have hb_le : (Nat.factorial s : ℝ) * esym p (s - 1) ≤ (n : ℝ) := by
      have hf : (Nat.factorial s : ℝ) = (s : ℝ) * (Nat.factorial (s - 1) : ℝ) := by
        rw [show s = (s - 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hsR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s ≤ n)
      calc (Nat.factorial s : ℝ) * esym p (s - 1)
          = (s : ℝ) * ((Nat.factorial (s - 1) : ℝ) * esym p (s - 1)) := by rw [hf]; ring
        _ ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left (fact_mul_esym_le_one p hp hp_sum (s - 1)) (by positivity)
        _ = (s : ℝ) := mul_one _
        _ ≤ (n : ℝ) := hsR
    have hfac_nn : (0 : ℝ) ≤ (Nat.factorial s : ℝ) := by positivity
    rw [← abs_of_nonneg hfac_nn, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have hSc : ∑ r ∈ Finset.range (n - 1), C * |RS p (r + 2)| *
      |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)| ≤ (116 / 1000 : ℝ) * Delta2 p := by
    have hterm : ∀ r ∈ Finset.range (n - 1),
        C * |RS p (r + 2)| * |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)| ≤
          (if r = 0 then (0 : ℝ) else if r = 1 then 100 / 1000 else if r = 2 then 13 / 1000
            else (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1)) * Delta2 p := by
      intro r hr
      have hrn : r < n - 1 := Finset.mem_range.mp hr
      have hde := hdiff_esym (n - 1 - r) (by omega) (by omega)
      rw [show n - 1 - r - 1 = n - 2 - r by omega] at hde
      rcases r with _ | _ | _ | r'
      · simp [hRS2]
      · simp only [zero_add, Nat.reduceEqDiff, ↓reduceIte]
        dsimp only [C]
        calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * |RS p 3| *
                |(n : ℝ) * esym p (n - 1 - 1) - esym p (n - 2 - 1)|
            = 2 * (n : ℝ) * |RS p 3| *
                ((Nat.factorial (n - 1 - 1) : ℝ) * |(n : ℝ) * esym p (n - 1 - 1) - esym p (n - 2 - 1)|) := by
              rw [show n - 1 - 1 = n - 2 by omega]; ring
          _ ≤ 2 * (n : ℝ) * (A * Delta2 p) * (n : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRS3 (by positivity)) hde (by positivity) (by positivity)
          _ = 2 * ((n : ℝ) ^ 2 * A) * Delta2 p := by ring
          _ = (100 / 1000 : ℝ) * Delta2 p := by rw [hα]; ring
      · simp only [zero_add, Nat.reduceEqDiff, ↓reduceIte]
        have hf_le := fact_le_pow_mul_fact (show n - 1 - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - 2) = 1 by omega, pow_one] at hf_le
        dsimp only [C]
        calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * |RS p 4| *
                |(n : ℝ) * esym p (n - 1 - 2) - esym p (n - 2 - 2)|
            ≤ 2 * (n : ℝ) * ((n : ℝ) * (Nat.factorial (n - 1 - 2) : ℝ)) * (5 * A ^ 2 * Delta2 p) *
                |(n : ℝ) * esym p (n - 1 - 2) - esym p (n - 2 - 2)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hf_le (by positivity)) hRS4 (abs_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = 10 * ((n : ℝ) ^ 2 * A) * A * Delta2 p *
                ((Nat.factorial (n - 1 - 2) : ℝ) * |(n : ℝ) * esym p (n - 1 - 2) - esym p (n - 2 - 2)|) := by ring
          _ ≤ 10 * (1 / 20 : ℝ) * A * Delta2 p * (n : ℝ) := by
              rw [hα]; exact mul_le_mul_of_nonneg_left hde (by positivity)
          _ = (1 / 2 : ℝ) * ((n : ℝ) * A) * Delta2 p := by ring
          _ ≤ (13 / 1000 : ℝ) * Delta2 p := by
              have : (1 / 2 : ℝ) * ((n : ℝ) * A) ≤ 13 / 1000 := by linarith [hnA]
              exact mul_le_mul_of_nonneg_right this hΔ_nn
      · simp only [Nat.reduceEqDiff, ↓reduceIte]
        have hf_le := fact_le_pow_mul_fact (show n - 1 - (r' + 3) ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - (r' + 3)) = r' + 2 by omega] at hf_le
        have hrs := hRS5 (r' + 3 + 2) (by omega)
        simp only [Nat.add_sub_cancel] at hrs
        have h2nA : 2 * (n : ℝ) * A ≤ 1 / 20 := by linarith [hnA]
        dsimp only [C]
        calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * |RS p (r' + 3 + 2)| *
                |(n : ℝ) * esym p (n - 1 - (r' + 3)) - esym p (n - 2 - (r' + 3))|
            ≤ 2 * (n : ℝ) * ((n : ℝ) ^ (r' + 2) * (Nat.factorial (n - 1 - (r' + 3)) : ℝ)) *
                ((2 : ℝ) ^ (r' + 3 + 2) * A ^ (r' + 3) * Delta2 p) *
                |(n : ℝ) * esym p (n - 1 - (r' + 3)) - esym p (n - 2 - (r' + 3))| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hf_le (by positivity)) hrs (abs_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = 2 * (n : ℝ) * (n : ℝ) ^ (r' + 2) * (2 : ℝ) ^ (r' + 3 + 2) * A ^ (r' + 3) * Delta2 p *
                ((Nat.factorial (n - 1 - (r' + 3)) : ℝ) *
                  |(n : ℝ) * esym p (n - 1 - (r' + 3)) - esym p (n - 2 - (r' + 3))|) := by ring
          _ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (r' + 2) * (2 : ℝ) ^ (r' + 3 + 2) * A ^ (r' + 3) * Delta2 p * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hde (by positivity)
          _ = 16 * ((n : ℝ) ^ 2 * A) * (2 * (n : ℝ) * A) ^ (r' + 2) * Delta2 p := by
              rw [show r' + 3 + 2 = (r' + 2) + 3 by omega, show r' + 3 = (r' + 2) + 1 by omega,
                pow_add, pow_succ, mul_pow, mul_pow]; norm_num; ring
          _ ≤ (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r' + 2) * Delta2 p := by
              rw [hα]
              have := pow_le_pow_left₀ (by positivity) h2nA (r' + 2)
              have h1 : 16 * (1 / 20 : ℝ) * (2 * (n : ℝ) * A) ^ (r' + 2) ≤ (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r' + 2) := by
                linarith
              exact mul_le_mul_of_nonneg_right h1 hΔ_nn
          _ = (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r' + 3 - 1) * Delta2 p := by rw [show r' + 3 - 1 = r' + 2 by omega]
    have hsum_c : ∑ r ∈ Finset.range (n - 1),
        (if r = 0 then (0 : ℝ) else if r = 1 then 100 / 1000 else if r = 2 then 13 / 1000
          else (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1)) ≤ 116 / 1000 := by
      have hle : ∀ r : ℕ,
          (if r = 0 then (0 : ℝ) else if r = 1 then 100 / 1000 else if r = 2 then 13 / 1000
            else (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1)) ≤
          (if r = 1 then 100 / 1000 else 0) + (if r = 2 then 13 / 1000 else 0) +
          (if 3 ≤ r then (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1) else 0) := by
        intro r; rcases r with _ | _ | _ | r' <;> simp <;> positivity
      calc ∑ r ∈ Finset.range (n - 1), _
          ≤ (∑ r ∈ Finset.range (n - 1), if r = 1 then (100 / 1000 : ℝ) else 0) +
            (∑ r ∈ Finset.range (n - 1), if r = 2 then (13 / 1000 : ℝ) else 0) +
            (∑ r ∈ Finset.range (n - 1), if 3 ≤ r then (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1) else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun r _ => hle r)
        _ ≤ 100 / 1000 + 13 / 1000 + (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ 2 * (1 / (1 - 1 / 20 : ℝ)) := by
            have h1 : ∑ r ∈ Finset.range (n - 1), (if r = 1 then (100 / 1000 : ℝ) else 0) ≤ 100 / 1000 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
            have h2 : ∑ r ∈ Finset.range (n - 1), (if r = 2 then (13 / 1000 : ℝ) else 0) ≤ 13 / 1000 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
            have h3 : ∑ r ∈ Finset.range (n - 1),
                (if 3 ≤ r then (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1) else 0) ≤
                (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ 2 * (1 / (1 - 1 / 20 : ℝ)) := by
              rw [← Finset.sum_filter]
              have hbij : ∑ r ∈ (Finset.range (n - 1)).filter (fun r => 3 ≤ r),
                    (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1) =
                  ∑ t ∈ Finset.range (n - 4), (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ 2 * (1 / 20 : ℝ) ^ t := by
                refine Finset.sum_bij (fun r _ => r - 3)
                  (fun r hr => Finset.mem_range.mpr (by simp only [Finset.mem_filter, Finset.mem_range] at hr; omega))
                  (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_filter] at hr₁ hr₂; omega)
                  (fun t ht => ⟨t + 3, by simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega, by omega⟩)
                  (fun r hr => by
                    simp only [Finset.mem_filter] at hr
                    rw [mul_assoc, ← pow_add, show 2 + (r - 3) = r - 1 by omega])
              rw [hbij, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (geom_sum_le (by norm_num) (by norm_num) _) (by positivity)
            linarith
        _ ≤ 116 / 1000 := by norm_num
    calc _ ≤ ∑ r ∈ Finset.range (n - 1),
            (if r = 0 then (0 : ℝ) else if r = 1 then 100 / 1000 else if r = 2 then 13 / 1000
              else (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1)) * Delta2 p := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (n - 1),
            if r = 0 then (0 : ℝ) else if r = 1 then 100 / 1000 else if r = 2 then 13 / 1000
              else (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ (r - 1)) * Delta2 p := (Finset.sum_mul _ _ _).symm
      _ ≤ (116 / 1000 : ℝ) * Delta2 p := mul_le_mul_of_nonneg_right hsum_c hΔ_nn
  have hSlast : C * (n : ℝ) * |RS p (n + 1)| ≤ (4 / 1000 : ℝ) * Delta2 p := by
    by_cases hn3_eq : n = 3
    · subst hn3_eq
      dsimp only [C, A] at hRS4 ⊢
      norm_num at hRS4 ⊢
      linarith
    · have hn4 : 4 ≤ n := by omega
      have hrs := hRS5 (n + 1) (by omega)
      rw [show n + 1 - 2 = n - 1 by omega] at hrs
      have hf_le := fact_le_pow_mul_fact (show 0 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hf_le
      have h2nA : 2 * (n : ℝ) * A ≤ 1 / 20 := by linarith [hnA]
      dsimp only [C]
      calc 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * (n : ℝ) * |RS p (n + 1)|
          ≤ 2 * (n : ℝ) * (n : ℝ) ^ (n - 2) * (n : ℝ) * ((2 : ℝ) ^ (n + 1) * A ^ (n - 1) * Delta2 p) := by
            have h1 : 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * (n : ℝ) ≤
                2 * (n : ℝ) * (n : ℝ) ^ (n - 2) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le (by positivity)) (le_of_lt hn_pos)
            exact mul_le_mul h1 hrs (abs_nonneg _) (by positivity)
        _ = 16 * ((n : ℝ) ^ 2 * A) * (2 * (n : ℝ) * A) ^ (n - 2) * Delta2 p := by
            rw [show n + 1 = (n - 2) + 3 by omega, show n - 1 = (n - 2) + 1 by omega,
              pow_add, pow_succ, mul_pow, mul_pow]; norm_num; ring
        _ ≤ (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ 2 * Delta2 p := by
            rw [hα]
            have hpow : (2 * (n : ℝ) * A) ^ (n - 2) ≤ (1 / 20 : ℝ) ^ 2 := by
              calc (2 * (n : ℝ) * A) ^ (n - 2) ≤ (1 / 20 : ℝ) ^ (n - 2) :=
                    pow_le_pow_left₀ (by positivity) h2nA _
                _ ≤ (1 / 20 : ℝ) ^ 2 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ n - 2)
            have : 16 * (1 / 20 : ℝ) * (2 * (n : ℝ) * A) ^ (n - 2) ≤ (8 / 10 : ℝ) * (1 / 20 : ℝ) ^ 2 := by
              linarith
            exact mul_le_mul_of_nonneg_right this hΔ_nn
        _ ≤ (4 / 1000 : ℝ) * Delta2 p := by linarith
  linarith

/-- Lemma 2.3(3e) — `2 * n * (n - 2)! * |n * RT p n - RT p (n - 1)| ≤ (31 / 100) * Δ`. -/
private lemma abs_nRT_sub_RT_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * |(n : ℝ) * RT p n - RT p (n - 1)| ≤
      (31 / 100 : ℝ) * Delta2 p := by
  have hm3 : 3 ≤ m := (hm_ge_n hn hm).2.1
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    let A : ℝ := 1 / (20 * (2 : ℝ) ^ 2)
    obtain ⟨hA_pos, _, hinv_le, hδ_abs, _⟩ := case2_delta_hyps hn hm p hp hp_sum hp_max
    obtain ⟨hRS2, hRS3, _, _⟩ := abs_RS_bounds hm1 p A (le_of_lt hA_pos) hinv_le hδ_abs
    rw [RT_eq_sum hm3 p hp_sum 2, RT_eq_sum hm3 p hp_sum 1]
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
    obtain ⟨he0, he1⟩ := esym_zero_one p hp_sum
    obtain ⟨h0, h1⟩ := e0_zero_one hm1
    have hRe0 : Re p 0 = 0 := by rw [Re_eq_sum hm1 p hp_sum 0]; simp
    have hRe1 : Re p 1 = 0 := by rw [Re_eq_sum hm1 p hp_sum 1]; simp
    simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, hRe0, hRe1, he0, he1, h0, h1, sub_self,
      mul_zero, add_zero, zero_add, hRS2, Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_one, sub_zero, neg_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [A] at hRS3
    have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
    norm_num at hRS3 ⊢
    linarith
  have hn3 : 3 ≤ n := by omega
  have hdiff :
      (n : ℝ) * RT p n - RT p (n - 1) =
        (∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r *
          ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
            ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
              ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
            RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)))) +
        (-1 : ℝ) ^ (n - 1) * (n : ℝ) * RS p (n + 1) := by
    rw [RT_eq_sum hm3 p hp_sum n, RT_eq_sum hm3 p hp_sum (n - 1)]
    conv_lhs => arg 1; arg 2; rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
    obtain ⟨he0, _⟩ := esym_zero_one p hp_sum
    obtain ⟨h0, _⟩ := e0_zero_one hm1
    have hRe0 : Re p 0 = 0 := by rw [Re_eq_sum hm1 p hp_sum 0]; simp
    have hlast : (n - 1 + 1 - 1 - (n - 1)) = 0 := by omega
    have hlast2 : n - 1 + 2 = n + 1 := by omega
    rw [hlast, hlast2, hRe0, he0, h0, sub_self, mul_zero, mul_zero, zero_add, zero_add, mul_one,
      mul_add, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      have h1 : n - 1 + 1 - 1 - r = n - 1 - r := by omega
      have h2 : n - 1 - 1 - r = n - 2 - r := by omega
      rw [h1, h2]; ring
    · ring
  rw [hdiff]
  let C : ℝ := 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have htri :
      C * |(∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r *
          ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
            ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
              ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
            RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)))) +
        (-1 : ℝ) ^ (n - 1) * (n : ℝ) * RS p (n + 1)| ≤
        (∑ r ∈ Finset.range (n - 1), C * (1 / (m : ℝ) ^ (r + 1)) *
          |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)|) +
        (∑ r ∈ Finset.range (n - 1), C * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
          |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))|) +
        (∑ r ∈ Finset.range (n - 1), C * |RS p (r + 2)| *
          |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)|) +
        C * (n : ℝ) * |RS p (n + 1)| := by
    have h1 := abs_add_le
      (∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r *
        ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
          ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
            ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
              (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
          RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r))))
      ((-1 : ℝ) ^ (n - 1) * (n : ℝ) * RS p (n + 1))
    have hlast_abs : |(-1 : ℝ) ^ (n - 1) * (n : ℝ) * RS p (n + 1)| = (n : ℝ) * |RS p (n + 1)| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn_pos]
    have hsum_tri :
        C * |∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r *
          ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
            ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
              ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
            RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)))| ≤
          (∑ r ∈ Finset.range (n - 1), C * (1 / (m : ℝ) ^ (r + 1)) *
            |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)|) +
          (∑ r ∈ Finset.range (n - 1), C * ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
            |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))|) +
          (∑ r ∈ Finset.range (n - 1), C * |RS p (r + 2)| *
            |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc _ ≤ C * ∑ r ∈ Finset.range (n - 1),
              |(-1 : ℝ) ^ r *
                ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
                  ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                    ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                      (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
                  RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC_nn
        _ = ∑ r ∈ Finset.range (n - 1), C *
              |(1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
                ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                  ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                    (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
                RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r))| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            have ht1 := abs_add_le
              ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
                ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                  ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                    (esym p (n - 2 - r) - e0 m (n - 2 - r))))
              (RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)))
            have ht2 := abs_add_le
              ((1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)))
              (((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                  (esym p (n - 2 - r) - e0 m (n - 2 - r))))
            have ha1 : |(1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r))| =
                (1 / (m : ℝ) ^ (r + 1)) * |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have ha2 : |((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r)))| =
                ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                  |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have ha3 : |RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r))| =
                |RS p (r + 2)| * |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)| := abs_mul _ _
            have hsum_abs :
                |(1 / (m : ℝ) ^ (r + 1)) * ((n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)) +
                  ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                    ((n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) -
                      (esym p (n - 2 - r) - e0 m (n - 2 - r))) +
                  RS p (r + 2) * ((n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r))| ≤
                (1 / (m : ℝ) ^ (r + 1)) * |(n : ℝ) * Re p (n - 1 - r) - Re p (n - 2 - r)| +
                ((Nat.choose (r + 2) 2 : ℝ) / (m : ℝ) ^ r) * Delta2 p *
                  |(n : ℝ) * (esym p (n - 1 - r) - e0 m (n - 1 - r)) - (esym p (n - 2 - r) - e0 m (n - 2 - r))| +
                |RS p (r + 2)| * |(n : ℝ) * esym p (n - 1 - r) - esym p (n - 2 - r)| := by linarith
            have hle := mul_le_mul_of_nonneg_left hsum_abs hC_nn
            linarith
    have hmul1 := mul_le_mul_of_nonneg_left h1 hC_nn
    rw [hlast_abs] at hmul1
    linarith
  have hSa := abs_nRT_Sa hn3 hm p hp hp_sum hp_max
  have hSb := abs_nRT_Sb hn3 hm p hp hp_sum hp_max
  have hSc := abs_nRT_Sc_last hn3 hm p hp hp_sum hp_max
  dsimp only [C] at htri
  linarith

/-! ### Section 4E: Pieces A & B — Exact Closed Forms `Phi0 ≥ 0` and `(n - 2)! * Phi2 ≥ 99/100` (Lemmas 2.4–2.5) -/

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, f i / c = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv]
  exact (Finset.sum_mul _ _ _).symm

private lemma Tsym_nonneg {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    0 ≤ Tsym p k := by
  unfold Tsym TsymOn
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (Finset.sum_nonneg (fun a _ => hp a))
    (Finset.prod_nonneg (fun i _ => hp i)))

private lemma choose_step_top {a b : ℕ} (hb : b ≤ a) :
    ((a + 1 - b : ℕ) : ℝ) * (Nat.choose (a + 1) b : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.choose a b : ℝ) := by
  cases b with
  | zero => simp
  | succ b' =>
    have h1 := Nat.choose_succ_succ a b'
    have h2 := Nat.choose_succ_right_eq a b'
    have hnat : (a + 1 - (b' + 1)) * Nat.choose (a + 1) (b' + 1) = (a + 1) * Nat.choose a (b' + 1) := by
      have hsub : a + 1 - (b' + 1) = a - b' := by omega
      rw [hsub, h1, mul_add]
      have h3 : (a - b') * Nat.choose a b' = Nat.choose a (b' + 1) * (b' + 1) := by
        rw [mul_comm]; exact h2.symm
      rw [h3]
      have h4 : (b' + 1) + (a - b') = a + 1 := by omega
      calc Nat.choose a (b' + 1) * (b' + 1) + (a - b') * Nat.choose a (b' + 1)
          = ((b' + 1) + (a - b')) * Nat.choose a (b' + 1) := by ring
        _ = (a + 1) * Nat.choose a (b' + 1) := by rw [h4]
    exact_mod_cast hnat

private lemma choose_step_bot {a b : ℕ} :
    ((b + 1 : ℕ) : ℝ) * (Nat.choose a (b + 1) : ℝ) = ((a - b : ℕ) : ℝ) * (Nat.choose a b : ℝ) := by
  have h := Nat.choose_succ_right_eq a b
  have hnat : (b + 1) * Nat.choose a (b + 1) = (a - b) * Nat.choose a b := by linarith
  exact_mod_cast hnat

/-- Explicit polynomial forms of `choose (b + r - 1) r` for `b = 2, 3, 4, 5`. -/
private lemma choose_b2 (r : ℕ) : (Nat.choose (2 + r - 1) r : ℝ) = (r : ℝ) + 1 := by
  have h : Nat.choose (2 + r - 1) r = r + 1 := by
    rw [show 2 + r - 1 = r + 1 by omega, Nat.choose_succ_self_right]
  rw [h]; push_cast; ring

private lemma choose_b3 (r : ℕ) :
    (Nat.choose (3 + r - 1) r : ℝ) = ((r : ℝ) + 1) * ((r : ℝ) + 2) / 2 := by
  have h1 : Nat.choose (3 + r - 1) r = Nat.choose (r + 2) 2 := by
    rw [show 3 + r - 1 = 2 + r by omega, show r + 2 = 2 + r by omega]
    exact (Nat.choose_symm_add (a := 2) (b := r)).symm
  have h2 := Nat.choose_succ_right_eq (r + 2) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right, show r + 2 - 1 = r + 1 by omega] at h2
  have h3 : (Nat.choose (3 + r - 1) r : ℝ) * 2 = ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
    rw [h1]; exact_mod_cast h2
  linarith

private lemma choose_b4 (r : ℕ) :
    (Nat.choose (4 + r - 1) r : ℝ) = ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) / 6 := by
  have h1 : Nat.choose (4 + r - 1) r = Nat.choose (r + 3) 3 := by
    rw [show 4 + r - 1 = 3 + r by omega, show r + 3 = 3 + r by omega]
    exact (Nat.choose_symm_add (a := 3) (b := r)).symm
  have h2 := Nat.choose_succ_right_eq (r + 3) 2
  have h3 := Nat.choose_succ_right_eq (r + 3) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right, show r + 3 - 2 = r + 1 by omega,
    show r + 3 - 1 = r + 2 by omega] at h2 h3
  have h4 : (Nat.choose (4 + r - 1) r : ℝ) * 6 = ((r : ℝ) + 3) * ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
    rw [h1]
    have hnat : Nat.choose (r + 3) 3 * 6 = (r + 3) * (r + 2) * (r + 1) := by
      calc Nat.choose (r + 3) 3 * 6 = (Nat.choose (r + 3) 3 * 3) * 2 := by ring
        _ = (Nat.choose (r + 3) 2 * (r + 1)) * 2 := by rw [h2]
        _ = (Nat.choose (r + 3) 2 * 2) * (r + 1) := by ring
        _ = ((r + 3) * (r + 2)) * (r + 1) := by rw [h3]
    exact_mod_cast hnat
  linarith

private lemma choose_b5 (r : ℕ) :
    (Nat.choose (5 + r - 1) r : ℝ) =
      ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((r : ℝ) + 4) / 24 := by
  have h1 : Nat.choose (5 + r - 1) r = Nat.choose (r + 4) 4 := by
    rw [show 5 + r - 1 = 4 + r by omega, show r + 4 = 4 + r by omega]
    exact (Nat.choose_symm_add (a := 4) (b := r)).symm
  have h2 := Nat.choose_succ_right_eq (r + 4) 3
  have h3 := Nat.choose_succ_right_eq (r + 4) 2
  have h4 := Nat.choose_succ_right_eq (r + 4) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right, show r + 4 - 3 = r + 1 by omega,
    show r + 4 - 2 = r + 2 by omega, show r + 4 - 1 = r + 3 by omega] at h2 h3 h4
  have h5 : (Nat.choose (5 + r - 1) r : ℝ) * 24 =
      ((r : ℝ) + 4) * ((r : ℝ) + 3) * ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
    rw [h1]
    have hnat : Nat.choose (r + 4) 4 * 24 = (r + 4) * (r + 3) * (r + 2) * (r + 1) := by
      calc Nat.choose (r + 4) 4 * 24 = (Nat.choose (r + 4) 4 * 4) * 6 := by ring
        _ = (Nat.choose (r + 4) 3 * (r + 1)) * 6 := by rw [h2]
        _ = (Nat.choose (r + 4) 3 * 3) * 2 * (r + 1) := by ring
        _ = (Nat.choose (r + 4) 2 * (r + 2)) * 2 * (r + 1) := by rw [h3]
        _ = (Nat.choose (r + 4) 2 * 2) * (r + 2) * (r + 1) := by ring
        _ = ((r + 4) * (r + 3)) * (r + 2) * (r + 1) := by rw [h4]
    exact_mod_cast hnat
  linarith

/-- Polynomial alternating binomial convolutions for `P(r) = r+1`, `(r+1)^2`, `(r+1)(r+2)`,
`(r+1)^3`, `(r+1)(r+2)(r+3)/2`, and `(r+2)^3(r+1)/2`. -/
private lemma alt_conv_p1 {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose a (k - r) : ℝ) =
      (Nat.choose (a - 2) k : ℝ) := by
  have h := alt_choose_conv 2 a k (by omega) ha
  rw [← h]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b2]; ring)

private lemma alt_conv_sq {a : ℕ} (ha : 3 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (Nat.choose a (k - r) : ℝ) =
      2 * (Nat.choose (a - 3) k : ℝ) - (Nat.choose (a - 2) k : ℝ) := by
  have h2 := alt_choose_conv 2 a k (by omega) (by omega)
  have h3 := alt_choose_conv 3 a k (by omega) ha
  rw [← h2, ← h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b2, choose_b3]; ring)

private lemma alt_conv_p12 {a : ℕ} (ha : 3 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2)) * (Nat.choose a (k - r) : ℝ) =
      2 * (Nat.choose (a - 3) k : ℝ) := by
  have h3 := alt_choose_conv 3 a k (by omega) ha
  rw [← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b3]; ring)

private lemma alt_conv_cube {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((r : ℝ) + 1) ^ 3 * (Nat.choose a (k - r) : ℝ) =
      6 * (Nat.choose (a - 4) k : ℝ) - 6 * (Nat.choose (a - 3) k : ℝ) + (Nat.choose (a - 2) k : ℝ) := by
  have h2 := alt_choose_conv 2 a k (by omega) (by omega)
  have h3 := alt_choose_conv 3 a k (by omega) (by omega)
  have h4 := alt_choose_conv 4 a k (by omega) ha
  rw [← h2, ← h3, ← h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b2, choose_b3, choose_b4]; ring)

private lemma alt_conv_p123 {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) / 2) * (Nat.choose a (k - r) : ℝ) =
      3 * (Nat.choose (a - 4) k : ℝ) := by
  have h4 := alt_choose_conv 4 a k (by omega) ha
  rw [← h4, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b4]; ring)

private lemma alt_conv_c2e {a : ℕ} (ha : 5 ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (((r : ℝ) + 2) ^ 3 * ((r : ℝ) + 1) / 2) * (Nat.choose a (k - r) : ℝ) =
      12 * (Nat.choose (a - 5) k : ℝ) - 9 * (Nat.choose (a - 4) k : ℝ) + (Nat.choose (a - 3) k : ℝ) := by
  have h3 := alt_choose_conv 3 a k (by omega) (by omega)
  have h4 := alt_choose_conv 4 a k (by omega) (by omega)
  have h5 := alt_choose_conv 5 a k (by omega) ha
  rw [← h3, ← h4, ← h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => by rw [choose_b3, choose_b4, choose_b5]; ring)

/-- Bernoulli's inequality on a finite product `∏ (1 - f t) ≥ 1 - ∑ f t`. -/
private lemma bernoulli_prod_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hs := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg (fun x hx => (hf x (Finset.mem_insert_of_mem hx)).1)
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 - f a by linarith)
    nlinarith

private lemma choose_fact_div_pow_eq_prod {m : ℕ} (hm : 5 ≤ m) (k : ℕ) (hk : k ≤ m - 5) :
    (Nat.factorial k : ℝ) * (Nat.choose (m - 5) k : ℝ) / (m : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 - ((5 + j : ℕ) : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep := choose_step_bot (a := m - 5) (b := k)
    have hsub : ((m - 5 - k : ℕ) : ℝ) = (m : ℝ) - ((5 + k : ℕ) : ℝ) := by
      have : 5 + k ≤ m := by omega
      rw [show m - 5 - k = m - (5 + k) by omega, Nat.cast_sub this]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) * (Nat.choose (m - 5) (k + 1) : ℝ) / ((m : ℝ) ^ k * (m : ℝ))
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.choose (m - 5) (k + 1) : ℝ)) / ((m : ℝ) ^ k * (m : ℝ)) := by ring
      _ = (Nat.factorial k : ℝ) * (((m - 5 - k : ℕ) : ℝ) * (Nat.choose (m - 5) k : ℝ)) / ((m : ℝ) ^ k * (m : ℝ)) := by
          rw [hstep]
      _ = (Nat.factorial k : ℝ) * (Nat.choose (m - 5) k : ℝ) / (m : ℝ) ^ k * (1 - ((5 + k : ℕ) : ℝ) / (m : ℝ)) := by
          rw [hsub]; field_simp [hm_ne]

private lemma choose_m5_prod_ge {m n k : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) (hk : k ≤ n - 1) :
    (99 / 100 : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.choose (m - 5) k : ℝ) / (m : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos hn_pos 4]
  have hm5 : 5 ≤ m := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  have hkm5 : k ≤ m - 5 := by
    have h1 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
    have h2 : 16 ≤ n ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    omega
  rw [choose_fact_div_pow_eq_prod hm5 k hkm5]
  have hbern := bernoulli_prod_le (Finset.range k) (fun j => ((5 + j : ℕ) : ℝ) / (m : ℝ)) (fun j hj => by
    have hjk : j < k := Finset.mem_range.mp hj
    have hle : 5 + j ≤ m := by omega
    constructor
    · positivity
    · rw [div_le_one hm_pos]; exact_mod_cast hle)
  have hsum : ∑ j ∈ Finset.range k, ((5 + j : ℕ) : ℝ) / (m : ℝ) ≤ 1 / 100 := by
    have hle : ∀ j ∈ Finset.range k, ((5 + j : ℕ) : ℝ) / (m : ℝ) ≤ (3 * (n : ℝ)) / (m : ℝ) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos)
      have : 5 + j ≤ 3 * n := by omega
      exact_mod_cast this
    calc ∑ j ∈ Finset.range k, ((5 + j : ℕ) : ℝ) / (m : ℝ)
        ≤ ∑ _j ∈ Finset.range k, (3 * (n : ℝ)) / (m : ℝ) := Finset.sum_le_sum hle
      _ = (k : ℝ) * ((3 * (n : ℝ)) / (m : ℝ)) := by simp
      _ ≤ (n : ℝ) * ((3 * (n : ℝ)) / (m : ℝ)) := by
          have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
          exact mul_le_mul_of_nonneg_right hkR (by positivity)
      _ = (3 * (n : ℝ) ^ 2) / (m : ℝ) := by ring
      _ ≤ 1 / 100 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]
          nlinarith [pow_pos hn_pos 4, sq_nonneg ((n : ℝ) ^ 2 - 4)]
  linarith

/-- Explicit definitions of the four diagonal-margin pieces `Phi0`, `Phi2`, `Phi2_delta`, `Phi_rem`. -/
private noncomputable def rhoN2 (m n : ℕ) : ℝ :=
  (((m : ℝ) - (n : ℝ)) * (n : ℝ)) / ((m : ℝ) - 1)

private noncomputable def gammaStar (m n : ℕ) : ℝ :=
  (2 * (m : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 2 * (n : ℝ) ^ 2)

private noncomputable def Phi0 (m n : ℕ) (γ x : ℝ) : ℝ :=
  rhoN2 m n * g0 γ m n -
    (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * x ^ r) -
    γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) * x ^ (r + 1))

private noncomputable def Phi2 (m n : ℕ) (γ : ℝ) : ℝ :=
  rhoN2 m n * g2 γ m n -
    (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) / (m : ℝ) ^ r) +
    (γ / 2) * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ (r + 1))

private noncomputable def Phi2_delta (m n : ℕ) (γ x : ℝ) : ℝ :=
  -(∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) * (x ^ r - 1 / (m : ℝ) ^ r)) +
    (γ / 2) * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
      (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1)))

private noncomputable def Phi_rem {m : ℕ} (n : ℕ) (γ : ℝ) (p : Fin m → ℝ) (x : ℝ) : ℝ :=
  rhoN2 m n * Rg γ p n -
    (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Rg γ p (n - 1 - r) * x ^ r) -
    γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1))

/-- Exact 4-piece identity for the diagonal margin `Phi_i(p)`. -/
private lemma Phi_four_piece_decomp {m : ℕ} (n : ℕ) (γ : ℝ) (p : Fin m → ℝ) (x : ℝ) :
    rhoN2 m n * gsym γ p n -
      ((∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * gsym γ p (n - 1 - r) * x ^ r) +
        γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * x ^ (r + 1))) =
      Phi0 m n γ x + Phi2 m n γ * Delta2 p + Phi2_delta m n γ x * Delta2 p + Phi_rem n γ p x := by
  unfold Phi0 Phi2 Phi2_delta Phi_rem
  have hg : ∀ k, gsym γ p k = g0 γ m k + g2 γ m k * Delta2 p + Rg γ p k := by
    intro k; unfold gsym g0 g2 Rg Re RT; ring
  have he : ∀ k, esym p k = e0 m k - (1 / 2 : ℝ) * c2 m k * Delta2 p + Re p k := by
    intro k; unfold Re; ring
  rw [hg n]
  have hs1 :
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * gsym γ p (n - 1 - r) * x ^ r =
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * x ^ r) +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) / (m : ℝ) ^ r) * Delta2 p +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) * (x ^ r - 1 / (m : ℝ) ^ r)) *
          Delta2 p +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Rg γ p (n - 1 - r) * x ^ r) := by
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => by rw [hg (n - 1 - r)]; ring)
  have hs2 :
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) * x ^ (r + 1) =
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) * x ^ (r + 1)) -
        (1 / 2 : ℝ) * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) /
          (m : ℝ) ^ (r + 1)) * Delta2 p -
        (1 / 2 : ℝ) * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
          (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1))) * Delta2 p +
        (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => by rw [he (n - 1 - r)]; ring)
  rw [hs1, hs2]; ring

/-- Helper: expressing `choose (m - j) (n - s)` in terms of `B = choose (m - 5) (n - 2)`. -/
private lemma choose_rel_m5 {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    let B : ℝ := (Nat.choose (m - 5) (n - 2) : ℝ)
    let M : ℝ := (m : ℝ)
    let N : ℝ := (n : ℝ)
    (M - 1 ≠ 0 ∧ M - 2 ≠ 0 ∧ M - 3 ≠ 0 ∧ M - 4 ≠ 0 ∧
     M - N ≠ 0 ∧ M - N - 1 ≠ 0 ∧ M - N - 2 ≠ 0 ∧ M - N - 3 ≠ 0 ∧
     M - 2 * N ^ 2 ≠ 0 ∧ N ≠ 0 ∧ N - 1 ≠ 0) ∧
    (Nat.choose (m - 5) (n - 1) : ℝ) = ((M - N - 3) / (N - 1)) * B ∧
    (if 3 ≤ n then (Nat.choose (m - 5) (n - 3) : ℝ) else 0) = ((N - 2) / (M - N - 2)) * B ∧
    (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) =
      (((N - 2) * (N - 3)) / ((M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose (m - 4) (n - 1) : ℝ) = ((M - 4) / (N - 1)) * B ∧
    (Nat.choose (m - 4) (n - 2) : ℝ) = ((M - 4) / (M - N - 2)) * B ∧
    (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) =
      (((M - 4) * (N - 2)) / ((M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose (m - 3) (n - 1) : ℝ) = (((M - 4) * (M - 3)) / ((N - 1) * (M - N - 2))) * B ∧
    (Nat.choose (m - 3) (n - 2) : ℝ) = (((M - 4) * (M - 3)) / ((M - N - 2) * (M - N - 1))) * B ∧
    (if 3 ≤ n then (Nat.choose (m - 3) (n - 3) : ℝ) else 0) =
      (((M - 4) * (M - 3) * (N - 2)) / ((M - N) * (M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose (m - 2) (n - 1) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2)) / ((N - 1) * (M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose (m - 2) (n - 2) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2)) / ((M - N) * (M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose (m - 1) (n - 1) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2) * (M - 1)) / ((M - N) * (N - 1) * (M - N - 2) * (M - N - 1))) * B ∧
    (Nat.choose m n : ℝ) =
      ((M * (M - 4) * (M - 3) * (M - 2) * (M - 1)) /
        (N * (M - N) * (N - 1) * (M - N - 2) * (M - N - 1))) * B := by
  intro B M N
  have hn2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hm_ge : (400 : ℝ) * N ^ 4 + 1 ≤ M := by dsimp only [M, N]; exact_mod_cast hm
  have hm_big : n + 10 ≤ m := by
    have h1 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
    have h2 : 16 ≤ n ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    omega
  have hne : M - 1 ≠ 0 ∧ M - 2 ≠ 0 ∧ M - 3 ≠ 0 ∧ M - 4 ≠ 0 ∧
      M - N ≠ 0 ∧ M - N - 1 ≠ 0 ∧ M - N - 2 ≠ 0 ∧ M - N - 3 ≠ 0 ∧
      M - 2 * N ^ 2 ≠ 0 ∧ N ≠ 0 ∧ N - 1 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (N ^ 2 - 4)]
  have dM1 : M - 1 ≠ 0 := hne.1
  have dM2 : M - 2 ≠ 0 := hne.2.1
  have dM3 : M - 3 ≠ 0 := hne.2.2.1
  have dM4 : M - 4 ≠ 0 := hne.2.2.2.1
  have dMN : M - N ≠ 0 := hne.2.2.2.2.1
  have dMN1 : M - N - 1 ≠ 0 := hne.2.2.2.2.2.1
  have dMN2 : M - N - 2 ≠ 0 := hne.2.2.2.2.2.2.1
  have dMN3 : M - N - 3 ≠ 0 := hne.2.2.2.2.2.2.2.1
  have dN0 : N ≠ 0 := hne.2.2.2.2.2.2.2.2.2.1
  have dN1 : N - 1 ≠ 0 := hne.2.2.2.2.2.2.2.2.2.2
  have h51 : (Nat.choose (m - 5) (n - 1) : ℝ) = ((M - N - 3) / (N - 1)) * B := by
    have hs := choose_step_bot (a := m - 5) (b := n - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show m - 5 - (n - 2) = m - n - 3 by omega] at hs
    have hc1 : ((n - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp [N]
    have hc2 : ((m - n - 3 : ℕ) : ℝ) = M - N - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    rw [hc1, hc2] at hs
    field_simp [dN1]; dsimp only [B]; linarith
  have h53 : (if 3 ≤ n then (Nat.choose (m - 5) (n - 3) : ℝ) else 0) = ((N - 2) / (M - N - 2)) * B := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte]
      have hs := choose_step_bot (a := m - 5) (b := n - 3)
      rw [show n - 3 + 1 = n - 2 by omega, show m - 5 - (n - 3) = m - n - 2 by omega] at hs
      have hc1 : ((n - 2 : ℕ) : ℝ) = N - 2 := by rw [Nat.cast_sub (by omega)]; simp [N]
      have hc2 : ((m - n - 2 : ℕ) : ℝ) = M - N - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
      rw [hc1, hc2] at hs
      field_simp [dMN2]; dsimp only [B]; linarith
    · simp only [hn3, ↓reduceIte]
      have : n = 2 := by omega
      subst this; dsimp only [N]; norm_num
  have h54 : (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) =
      (((N - 2) * (N - 3)) / ((M - N - 2) * (M - N - 1))) * B := by
    by_cases hn4 : 4 ≤ n
    · simp only [hn4, ↓reduceIte]
      have hn3 : 3 ≤ n := by omega
      simp only [hn3, ↓reduceIte] at h53
      have hs := choose_step_bot (a := m - 5) (b := n - 4)
      rw [show n - 4 + 1 = n - 3 by omega, show m - 5 - (n - 4) = m - n - 1 by omega] at hs
      have hc1 : ((n - 3 : ℕ) : ℝ) = N - 3 := by rw [Nat.cast_sub (by omega)]; simp [N]
      have hc2 : ((m - n - 1 : ℕ) : ℝ) = M - N - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
      rw [hc1, hc2, h53] at hs
      field_simp [dMN2, dMN1] at hs ⊢; linarith
    · simp only [hn4, ↓reduceIte]
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> dsimp only [N] <;> norm_num
  have h41 : (Nat.choose (m - 4) (n - 1) : ℝ) = ((M - 4) / (N - 1)) * B := by
    have hs := choose_step_top (a := m - 5) (b := n - 1) (by omega)
    rw [show m - 5 + 1 = m - 4 by omega, show m - 4 - (n - 1) = m - n - 3 by omega] at hs
    have hc1 : ((m - n - 3 : ℕ) : ℝ) = M - N - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    have hc2 : ((m - 4 : ℕ) : ℝ) = M - 4 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h51] at hs
    field_simp [dMN3, dN1] at hs ⊢; linarith
  have h42 : (Nat.choose (m - 4) (n - 2) : ℝ) = ((M - 4) / (M - N - 2)) * B := by
    have hs := choose_step_top (a := m - 5) (b := n - 2) (by omega)
    rw [show m - 5 + 1 = m - 4 by omega, show m - 4 - (n - 2) = m - n - 2 by omega] at hs
    have hc1 : ((m - n - 2 : ℕ) : ℝ) = M - N - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    have hc2 : ((m - 4 : ℕ) : ℝ) = M - 4 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2] at hs
    field_simp [dMN2]; dsimp only [B]; linarith
  have h43 : (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) =
      (((M - 4) * (N - 2)) / ((M - N - 2) * (M - N - 1))) * B := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte] at h53 ⊢
      have hs := choose_step_top (a := m - 5) (b := n - 3) (by omega)
      rw [show m - 5 + 1 = m - 4 by omega, show m - 4 - (n - 3) = m - n - 1 by omega] at hs
      have hc1 : ((m - n - 1 : ℕ) : ℝ) = M - N - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
      have hc2 : ((m - 4 : ℕ) : ℝ) = M - 4 := by rw [Nat.cast_sub (by omega)]; simp [M]
      rw [hc1, hc2, h53] at hs
      field_simp [dMN2, dMN1] at hs ⊢; linarith
    · simp only [hn3, ↓reduceIte]
      have : n = 2 := by omega
      subst this; dsimp only [N]; norm_num
  have h31 : (Nat.choose (m - 3) (n - 1) : ℝ) = (((M - 4) * (M - 3)) / ((N - 1) * (M - N - 2))) * B := by
    have hs := choose_step_top (a := m - 4) (b := n - 1) (by omega)
    rw [show m - 4 + 1 = m - 3 by omega, show m - 3 - (n - 1) = m - n - 2 by omega] at hs
    have hc1 : ((m - n - 2 : ℕ) : ℝ) = M - N - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    have hc2 : ((m - 3 : ℕ) : ℝ) = M - 3 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h41] at hs
    field_simp [dMN2, dN1] at hs ⊢; linarith
  have h32 : (Nat.choose (m - 3) (n - 2) : ℝ) = (((M - 4) * (M - 3)) / ((M - N - 2) * (M - N - 1))) * B := by
    have hs := choose_step_top (a := m - 4) (b := n - 2) (by omega)
    rw [show m - 4 + 1 = m - 3 by omega, show m - 3 - (n - 2) = m - n - 1 by omega] at hs
    have hc1 : ((m - n - 1 : ℕ) : ℝ) = M - N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    have hc2 : ((m - 3 : ℕ) : ℝ) = M - 3 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h42] at hs
    field_simp [dMN2, dMN1] at hs ⊢; linarith
  have h33 : (if 3 ≤ n then (Nat.choose (m - 3) (n - 3) : ℝ) else 0) =
      (((M - 4) * (M - 3) * (N - 2)) / ((M - N) * (M - N - 2) * (M - N - 1))) * B := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte] at h43 ⊢
      have hs := choose_step_top (a := m - 4) (b := n - 3) (by omega)
      rw [show m - 4 + 1 = m - 3 by omega, show m - 3 - (n - 3) = m - n by omega] at hs
      have hc1 : ((m - n : ℕ) : ℝ) = M - N := by rw [Nat.cast_sub (by omega)]
      have hc2 : ((m - 3 : ℕ) : ℝ) = M - 3 := by rw [Nat.cast_sub (by omega)]; simp [M]
      rw [hc1, hc2, h43] at hs
      field_simp [dMN, dMN2, dMN1] at hs ⊢; linarith
    · simp only [hn3, ↓reduceIte]
      have : n = 2 := by omega
      subst this; dsimp only [N]; norm_num
  have h21 : (Nat.choose (m - 2) (n - 1) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2)) / ((N - 1) * (M - N - 2) * (M - N - 1))) * B := by
    have hs := choose_step_top (a := m - 3) (b := n - 1) (by omega)
    rw [show m - 3 + 1 = m - 2 by omega, show m - 2 - (n - 1) = m - n - 1 by omega] at hs
    have hc1 : ((m - n - 1 : ℕ) : ℝ) = M - N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [M, N]
    have hc2 : ((m - 2 : ℕ) : ℝ) = M - 2 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h31] at hs
    field_simp [dN1, dMN2, dMN1] at hs ⊢; linarith
  have h22 : (Nat.choose (m - 2) (n - 2) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2)) / ((M - N) * (M - N - 2) * (M - N - 1))) * B := by
    have hs := choose_step_top (a := m - 3) (b := n - 2) (by omega)
    rw [show m - 3 + 1 = m - 2 by omega, show m - 2 - (n - 2) = m - n by omega] at hs
    have hc1 : ((m - n : ℕ) : ℝ) = M - N := by rw [Nat.cast_sub (by omega)]
    have hc2 : ((m - 2 : ℕ) : ℝ) = M - 2 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h32] at hs
    field_simp [dMN, dMN2, dMN1] at hs ⊢; linarith
  have h11 : (Nat.choose (m - 1) (n - 1) : ℝ) =
      (((M - 4) * (M - 3) * (M - 2) * (M - 1)) / ((M - N) * (N - 1) * (M - N - 2) * (M - N - 1))) * B := by
    have hs := choose_step_top (a := m - 2) (b := n - 1) (by omega)
    rw [show m - 2 + 1 = m - 1 by omega, show m - 1 - (n - 1) = m - n by omega] at hs
    have hc1 : ((m - n : ℕ) : ℝ) = M - N := by rw [Nat.cast_sub (by omega)]
    have hc2 : ((m - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub (by omega)]; simp [M]
    rw [hc1, hc2, h21] at hs
    field_simp [dMN, dN1, dMN2, dMN1] at hs ⊢; linarith
  have h00 : (Nat.choose m n : ℝ) =
      ((M * (M - 4) * (M - 3) * (M - 2) * (M - 1)) /
        (N * (M - N) * (N - 1) * (M - N - 2) * (M - N - 1))) * B := by
    have hs := choose_step_bot (a := m - 1) (b := n - 1)
    have ht := choose_step_top (a := m - 1) (b := n) (by omega)
    rw [show n - 1 + 1 = n by omega, show m - 1 - (n - 1) = m - n by omega] at hs
    rw [show m - 1 + 1 = m by omega] at ht
    have hcomb : (n : ℝ) * (Nat.choose m n : ℝ) = (m : ℝ) * (Nat.choose (m - 1) (n - 1) : ℝ) := by
      have hnat : n * Nat.choose m n = m * Nat.choose (m - 1) (n - 1) := by
        have h1 : (m - n) * Nat.choose m n = m * Nat.choose (m - 1) n := by exact_mod_cast ht
        have h2 : n * Nat.choose (m - 1) n = (m - n) * Nat.choose (m - 1) (n - 1) := by exact_mod_cast hs
        have h3 : (m - n) * (n * Nat.choose m n) = (m - n) * (m * Nat.choose (m - 1) (n - 1)) := by
          calc (m - n) * (n * Nat.choose m n) = n * ((m - n) * Nat.choose m n) := by ring
            _ = n * (m * Nat.choose (m - 1) n) := by rw [h1]
            _ = m * (n * Nat.choose (m - 1) n) := by ring
            _ = m * ((m - n) * Nat.choose (m - 1) (n - 1)) := by rw [h2]
            _ = (m - n) * (m * Nat.choose (m - 1) (n - 1)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - n) h3
      exact_mod_cast hnat
    rw [h11] at hcomb
    field_simp [dN0, dMN, dN1, dMN2, dMN1] at hcomb ⊢; dsimp only [M, N] at hcomb ⊢; linarith
  exact ⟨hne, h51, h53, h54, h41, h42, h43, h31, h32, h33, h21, h22, h11, h00⟩

/-- Exact Taylor coefficients `c_k^{(0)}` of `Phi0 m n γ (1 / m + δ)`. -/
private noncomputable def c0Coeff (m n : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then rhoN2 m n * g0 γ m n else 0) -
    (∑ r ∈ Finset.Icc k (n - 1),
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) * g0 γ m (n - 1 - r) / (m : ℝ) ^ (r - k)) -
    γ * (∑ r ∈ Finset.Icc (k - 1) (n - 1),
      (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) k : ℝ) * e0 m (n - 1 - r) /
        (m : ℝ) ^ (r + 1 - k))

private lemma Phi0_taylor_expansion {m n : ℕ} (hn : 2 ≤ n) (γ δ : ℝ) :
    Phi0 m n γ (1 / (m : ℝ) + δ) = ∑ k ∈ Finset.range (n + 1), c0Coeff m n γ k * δ ^ k := by
  unfold Phi0 c0Coeff
  have h1 :
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * (1 / (m : ℝ) + δ) ^ r =
        ∑ k ∈ Finset.range (n + 1),
          (∑ r ∈ Finset.Icc k (n - 1),
            (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) * g0 γ m (n - 1 - r) /
              (m : ℝ) ^ (r - k)) * δ ^ k := by
    have hexp : ∀ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * (1 / (m : ℝ) + δ) ^ r =
          ∑ k ∈ Finset.range (n + 1),
            (if k ≤ r then (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) * g0 γ m (n - 1 - r) /
              (m : ℝ) ^ (r - k) * δ ^ k else 0) := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      rw [add_comm (1 / (m : ℝ)) δ, add_pow δ (1 / (m : ℝ)) r, Finset.mul_sum]
      trans ∑ k ∈ Finset.range (r + 1),
          (if k ≤ r then (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) * g0 γ m (n - 1 - r) /
            (m : ℝ) ^ (r - k) * δ ^ k else 0)
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
        simp only [hkr, ↓reduceIte, one_div, inv_pow, div_eq_mul_inv]; ring
      · refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hknot => ?_)
        have : ¬ (k ≤ r) := by rw [Finset.mem_range] at hknot; omega
        simp [this]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have h2 :
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
          (1 / (m : ℝ) + δ) ^ (r + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (∑ r ∈ Finset.Icc (k - 1) (n - 1),
            (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) k : ℝ) * e0 m (n - 1 - r) /
              (m : ℝ) ^ (r + 1 - k)) * δ ^ k := by
    have hexp : ∀ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) * (1 / (m : ℝ) + δ) ^ (r + 1) =
          ∑ k ∈ Finset.range (n + 1),
            (if k ≤ r + 1 then (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) k : ℝ) *
              e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k) * δ ^ k else 0) := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      rw [add_comm (1 / (m : ℝ)) δ, add_pow δ (1 / (m : ℝ)) (r + 1), Finset.mul_sum]
      trans ∑ k ∈ Finset.range (r + 2),
          (if k ≤ r + 1 then (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) k : ℝ) *
            e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k) * δ ^ k else 0)
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkr : k ≤ r + 1 := by have := Finset.mem_range.mp hk; omega
        simp only [hkr, ↓reduceIte, one_div, inv_pow, div_eq_mul_inv]; ring
      · refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hknot => ?_)
        have : ¬ (k ≤ r + 1) := by rw [Finset.mem_range] at hknot; omega
        simp [this]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have h0 : rhoN2 m n * g0 γ m n =
      ∑ k ∈ Finset.range (n + 1), (if k = 0 then rhoN2 m n * g0 γ m n else 0) * δ ^ k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, pow_zero, mul_one]
  conv_lhs => rw [h0, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

/-- Exact closed form: `c_0^{(0)} = 0` for any `γ` (regular-simplex exactness at `p_i = 1 / m`). -/
private lemma Phi0_c0_eq_zero {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) (γ : ℝ) :
    c0Coeff m n γ 0 = 0 := by
  have hm5 : 5 ≤ m := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm_ne
  unfold c0Coeff g0
  simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, Nat.zero_sub]
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  -- Evaluate the three finite sums via alt_conv_p1 and alt_conv_sq
  have hS1 : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ r =
      (Nat.choose (m - 2) (n - 1) : ℝ) / (m : ℝ) ^ (n - 1) := by
    have hconv := alt_conv_p1 (a := m) (by omega) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hconv
    have hrew : ∀ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ r =
          ((-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose m (n - 1 - r) : ℝ)) / (m : ℝ) ^ (n - 1) := by
      intro r hr
      have hrn : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
      have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      unfold e0; push_cast; rw [← hpow, ← mul_div_assoc, div_div]
    rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
  have hS2 : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ r =
      (Nat.choose (m - 3) (n - 2) : ℝ) / (m : ℝ) ^ (n - 1) := by
    have hconv := alt_conv_p1 (a := m - 1) (by omega) (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show m - 1 - 2 = m - 3 by omega] at hconv
    conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega]
    rw [Finset.sum_range_succ]
    have hlast : T0 m (n - 1 - (n - 1)) = 0 := by simp [T0]
    rw [hlast, mul_zero, zero_div, add_zero]
    have hrew : ∀ r ∈ Finset.range (n - 1),
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ r =
          ((-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose (m - 1) (n - 2 - r) : ℝ)) / (m : ℝ) ^ (n - 1) := by
      intro r hr
      have hrn : r ≤ n - 2 := by have := Finset.mem_range.mp hr; omega
      have hge1 : 1 ≤ n - 1 - r := by omega
      have hsub1 : n - 1 - r - 1 = n - 2 - r := by omega
      have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      unfold T0; simp only [hge1, ↓reduceIte, hsub1]
      push_cast; rw [← hpow, ← mul_div_assoc, div_div]
    rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
  have hS3 : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1) =
      (2 * (Nat.choose (m - 3) (n - 1) : ℝ) - (Nat.choose (m - 2) (n - 1) : ℝ)) / (m : ℝ) ^ n := by
    have hconv := alt_conv_sq (a := m) (by omega) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hconv
    have hrew : ∀ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1) =
          ((-1 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (Nat.choose m (n - 1 - r) : ℝ)) / (m : ℝ) ^ n := by
      intro r hr
      have hrn : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
      have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r + 1) = (m : ℝ) ^ n := by
        rw [← pow_add]; congr 1; omega
      unfold e0; push_cast; rw [← hpow, ← mul_div_assoc, div_div]
    rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
  have hsplit : ∑ r ∈ Finset.range n,
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (e0 m (n - 1 - r) + γ * T0 m (n - 1 - r)) / (m : ℝ) ^ r =
      (Nat.choose (m - 2) (n - 1) : ℝ) / (m : ℝ) ^ (n - 1) +
      γ * ((Nat.choose (m - 3) (n - 2) : ℝ) / (m : ℝ) ^ (n - 1)) := by
    rw [← hS1, ← hS2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hsplit, hS3]
  unfold rhoN2 e0 T0
  simp only [show 1 ≤ n by omega, ↓reduceIte]
  obtain ⟨hne, _, _, _, _, _, _, h31, h32, _, h21, _, h11, h00⟩ := choose_rel_m5 hn hm
  rw [h31, h32, h21, h11, h00]
  have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hm1_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hm_ne
  rw [hpow]
  rcases hne with ⟨dM1, _, _, _, dMN, dMN1, dMN2, _, _, dN0, dN1⟩
  field_simp [hm_ne, hm1_ne, dM1, dMN, dMN1, dMN2, dN0, dN1]
  ring

/-- Exact closed form: `c_1^{(0)} = 0` at `γ = gammaStar m n`! -/
private lemma Phi0_c1_eq_zero {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    c0Coeff m n (gammaStar m n) 1 = 0 := by
  have hm5 : 5 ≤ m := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let γ : ℝ := gammaStar m n
  unfold c0Coeff g0
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, zero_sub]
  have hIcc0 : Finset.Icc 0 (n - 1) = Finset.range n := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  -- Evaluate the three sums via alt_conv_p12 and alt_conv_cube
  have hS1 : ∑ r ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) =
      -(2 * (Nat.choose (m - 3) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2)) := by
    have hbij :
        ∑ r ∈ Finset.Icc 1 (n - 1),
            (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) =
          -(∑ s ∈ Finset.range (n - 1),
            ((-1 : ℝ) ^ s * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (Nat.choose m (n - 2 - s) : ℝ)) /
              (m : ℝ) ^ (n - 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => r - 1)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun s hs => ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
        (fun r hr => by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
          have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r - 1) = (m : ℝ) ^ (n - 2) := by
            rw [← pow_add]; congr 1; omega
          have hsub1 : n - 2 - (r - 1) = n - 1 - r := by omega
          have hneg : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
            calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 1) + 1) := by congr 1; omega
              _ = -((-1 : ℝ) ^ (r - 1)) := by rw [pow_succ]; ring
          have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
          unfold e0
          rw [Nat.choose_one_right, hsub1, hneg, hc1]
          push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring)
    have hconv := alt_conv_p12 (a := m) (by omega) (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at hconv
    rw [hbij, sum_div_eq, hconv]
  have hS2 : ∑ r ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) =
      -(2 * (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 2)) := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte]
      have hbij :
          ∑ r ∈ Finset.Icc 1 (n - 1),
              (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) =
            -(∑ s ∈ Finset.range (n - 2),
              ((-1 : ℝ) ^ s * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (Nat.choose (m - 1) (n - 3 - s) : ℝ)) /
                (m : ℝ) ^ (n - 2)) := by
        have hdrop :
            ∑ r ∈ Finset.Icc 1 (n - 1),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) =
              ∑ r ∈ Finset.Icc 1 (n - 2),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 1) := by
          have hI : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp; omega)]
          have : T0 m (n - 1 - (n - 1)) = 0 := by simp [T0]
          rw [this, mul_zero, zero_div, zero_add]
        rw [hdrop, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun r _ => r - 1)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun s hs => ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
          (fun r hr => by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrn : r ≤ n - 2 := (Finset.mem_Icc.mp hr).2
            have hge1 : 1 ≤ n - 1 - r := by omega
            have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r - 1) = (m : ℝ) ^ (n - 2) := by
              rw [← pow_add]; congr 1; omega
            have hsub1 : n - 1 - r - 1 = n - 3 - (r - 1) := by omega
            have hneg : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
              calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 1) + 1) := by congr 1; omega
                _ = -((-1 : ℝ) ^ (r - 1)) := by rw [pow_succ]; ring
            have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
            unfold T0; simp only [hge1, ↓reduceIte]
            rw [Nat.choose_one_right, hsub1, hneg, hc1]
            push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring)
      have hconv := alt_conv_p12 (a := m - 1) (by omega) (n - 3)
      rw [show n - 3 + 1 = n - 2 by omega, show m - 1 - 3 = m - 4 by omega] at hconv
      rw [hbij, sum_div_eq, hconv]
    · have hn2 : n = 2 := by omega
      subst hn2; simp [T0]
  have hS3 : ∑ r ∈ Finset.Icc 0 (n - 1),
      (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 1 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ r =
      (6 * (Nat.choose (m - 4) (n - 1) : ℝ) - 6 * (Nat.choose (m - 3) (n - 1) : ℝ) +
        (Nat.choose (m - 2) (n - 1) : ℝ)) / (m : ℝ) ^ (n - 1) := by
    rw [hIcc0]
    have hconv := alt_conv_cube (a := m) (by omega) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hconv
    have hrew : ∀ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 1 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ r =
          ((-1 : ℝ) ^ r * ((r : ℝ) + 1) ^ 3 * (Nat.choose m (n - 1 - r) : ℝ)) / (m : ℝ) ^ (n - 1) := by
      intro r hr
      have hrn : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
      have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      unfold e0; rw [Nat.choose_one_right]
      push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring
    rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
  have hsplit : ∑ r ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) *
        (e0 m (n - 1 - r) + γ * T0 m (n - 1 - r)) / (m : ℝ) ^ (r - 1) =
      -(2 * (Nat.choose (m - 3) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2)) +
      γ * (-(2 * (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 2))) := by
    rw [← hS1, ← hS2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  change -((∑ r ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 1 : ℝ) *
        (e0 m (n - 1 - r) + γ * T0 m (n - 1 - r)) / (m : ℝ) ^ (r - 1))) -
    γ * (∑ r ∈ Finset.Icc 0 (n - 1),
      (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 1 : ℝ) * e0 m (n - 1 - r) /
        (m : ℝ) ^ (r + 1 - 1)) = 0
  simp only [Nat.add_sub_cancel]
  rw [hsplit, hS3]
  dsimp only [γ]; unfold gammaStar
  obtain ⟨hne, _, _, _, h41, _, h43, h31, h32, _, h21, _, _, _⟩ := choose_rel_m5 hn hm
  rw [h41, h43, h31, h32, h21]
  have hpow : (m : ℝ) ^ (n - 1) = (m : ℝ) ^ (n - 2) * (m : ℝ) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hm2_ne : (m : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hm_ne
  rw [hpow]
  rcases hne with ⟨_, _, _, _, _, dMN1, dMN2, _, dM2N2, _, dN1⟩
  field_simp [hm_ne, hm2_ne, dMN1, dMN2, dM2N2, dN1]
  ring

/-- Exact closed form and lower bound for `c_2^{(0)}`: `(n - 2)! * c0Coeff m n (gammaStar m n) 2 ≥ (7 / 2) * n`. -/
private lemma Phi0_c2_ge {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    (7 / 2 : ℝ) * (n : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) * c0Coeff m n (gammaStar m n) 2 := by
  have hm5 : 5 ≤ m := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let γ : ℝ := gammaStar m n
  -- Step 1: exact closed form of c0Coeff m n γ 2
  have hclosed : c0Coeff m n γ 2 =
      ((Nat.choose (m - 5) (n - 1) : ℝ) / (m : ℝ) ^ (n - 1)) *
        (((m : ℝ) ^ 2 * ((m : ℝ) - 4) * ((n : ℝ) - 1) * (5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) * ((m : ℝ) - (n : ℝ) - 2) *
            ((m : ℝ) - (n : ℝ) - 1))) := by
    unfold c0Coeff g0
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_sub, show (2 : ℕ) - 1 = 1 by rfl]
    -- Sum 1: e0 part (r ∈ Icc 2 (n - 1)) -> 3 * choose (m - 4) (n - 3) / m^(n - 3)
    have hS1 : ∑ r ∈ Finset.Icc 2 (n - 1),
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) =
        3 * (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 3) := by
      by_cases hn3 : 3 ≤ n
      · simp only [hn3, ↓reduceIte]
        have hbij :
            ∑ r ∈ Finset.Icc 2 (n - 1),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) =
              ∑ s ∈ Finset.range (n - 2),
                ((-1 : ℝ) ^ s * (((s : ℝ) + 1) * ((s : ℝ) + 2) * ((s : ℝ) + 3) / 2) *
                  (Nat.choose m (n - 3 - s) : ℝ)) / (m : ℝ) ^ (n - 3) := by
          refine Finset.sum_bij (fun r _ => r - 2)
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
            (fun s hs => ⟨s + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
            (fun r hr => by
              have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
              have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
              have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r - 2) = (m : ℝ) ^ (n - 3) := by
                rw [← pow_add]; congr 1; omega
              have hsub1 : n - 3 - (r - 2) = n - 1 - r := by omega
              have hsgn : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 2) := by
                calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 2) + 2) := by congr 1; omega
                  _ = (-1 : ℝ) ^ (r - 2) := by rw [pow_add]; norm_num
              have hch2 : (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
                have hnat := Nat.choose_succ_right_eq r 1
                simp only [Nat.reduceAdd, Nat.choose_one_right] at hnat
                have hcast : (Nat.choose r 2 : ℝ) * 2 = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
                rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast; linarith
              have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr2]; simp
              unfold e0; rw [hsub1, hsgn, hch2, hc2]
              push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring)
        have hconv := alt_conv_p123 (a := m) (by omega) (n - 3)
        rw [show n - 3 + 1 = n - 2 by omega] at hconv
        rw [hbij, sum_div_eq, hconv]
      · have hn2 : n = 2 := by omega
        subst hn2; simp
    -- Sum 2: T0 part (r ∈ Icc 2 (n - 1)) -> 3 * choose (m - 5) (n - 4) / m^(n - 3)
    have hS2 : ∑ r ∈ Finset.Icc 2 (n - 1),
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) =
        3 * (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) / (m : ℝ) ^ (n - 3) := by
      by_cases hn4 : 4 ≤ n
      · simp only [hn4, ↓reduceIte]
        have hdrop :
            ∑ r ∈ Finset.Icc 2 (n - 1),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) =
              ∑ r ∈ Finset.Icc 2 (n - 2),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) := by
          have hI : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp; omega)]
          have : T0 m (n - 1 - (n - 1)) = 0 := by simp [T0]
          rw [this, mul_zero, zero_div, zero_add]
        have hbij :
            ∑ r ∈ Finset.Icc 2 (n - 2),
                (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) * T0 m (n - 1 - r) / (m : ℝ) ^ (r - 2) =
              ∑ s ∈ Finset.range (n - 3),
                ((-1 : ℝ) ^ s * (((s : ℝ) + 1) * ((s : ℝ) + 2) * ((s : ℝ) + 3) / 2) *
                  (Nat.choose (m - 1) (n - 4 - s) : ℝ)) / (m : ℝ) ^ (n - 3) := by
          refine Finset.sum_bij (fun r _ => r - 2)
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
            (fun s hs => ⟨s + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
            (fun r hr => by
              have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
              have hrn : r ≤ n - 2 := (Finset.mem_Icc.mp hr).2
              have hge1 : 1 ≤ n - 1 - r := by omega
              have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r - 2) = (m : ℝ) ^ (n - 3) := by
                rw [← pow_add]; congr 1; omega
              have hsub1 : n - 1 - r - 1 = n - 4 - (r - 2) := by omega
              have hsgn : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 2) := by
                calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 2) + 2) := by congr 1; omega
                  _ = (-1 : ℝ) ^ (r - 2) := by rw [pow_add]; norm_num
              have hch2 : (Nat.choose r 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
                have hnat := Nat.choose_succ_right_eq r 1
                simp only [Nat.reduceAdd, Nat.choose_one_right] at hnat
                have hcast : (Nat.choose r 2 : ℝ) * 2 = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
                rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast; linarith
              have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr2]; simp
              unfold T0; simp only [hge1, ↓reduceIte]
              rw [hsub1, hsgn, hch2, hc2]
              push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring)
        have hconv := alt_conv_p123 (a := m - 1) (by omega) (n - 4)
        rw [show n - 4 + 1 = n - 3 by omega, show m - 1 - 4 = m - 5 by omega] at hconv
        rw [hdrop, hbij, sum_div_eq, hconv]
      · have : n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl <;> simp [T0]
    -- Sum 3: γ * ∑_{r ∈ Icc 1 (n - 1)} (-1)^r * (r + 1)^2 * choose (r + 1) 2 * e0 (n - 1 - r) / m^(r - 1)
    have hS3 : ∑ r ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 2 : ℝ) * e0 m (n - 1 - r) /
          (m : ℝ) ^ (r + 1 - 2) =
        -((12 * (Nat.choose (m - 5) (n - 2) : ℝ) - 9 * (Nat.choose (m - 4) (n - 2) : ℝ) +
          (Nat.choose (m - 3) (n - 2) : ℝ)) / (m : ℝ) ^ (n - 2)) := by
      have hbij :
          ∑ r ∈ Finset.Icc 1 (n - 1),
              (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 2 : ℝ) * e0 m (n - 1 - r) /
                (m : ℝ) ^ (r + 1 - 2) =
            -(∑ s ∈ Finset.range (n - 1),
              ((-1 : ℝ) ^ s * (((s : ℝ) + 2) ^ 3 * ((s : ℝ) + 1) / 2) * (Nat.choose m (n - 2 - s) : ℝ)) /
                (m : ℝ) ^ (n - 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun r _ => r - 1)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun s hs => ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
          (fun r hr => by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
            have hpow : (m : ℝ) ^ (n - 1 - r) * (m : ℝ) ^ (r - 1) = (m : ℝ) ^ (n - 2) := by
              rw [← pow_add]; congr 1; omega
            have hsub1 : n - 2 - (r - 1) = n - 1 - r := by omega
            have hneg : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
              calc (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 1) + 1) := by congr 1; omega
                _ = -((-1 : ℝ) ^ (r - 1)) := by rw [pow_succ]; ring
            have hch2 : (Nat.choose (r + 1) 2 : ℝ) = ((r : ℝ) + 1) * (r : ℝ) / 2 := by
              have hnat := Nat.choose_succ_right_eq (r + 1) 1
              simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.add_sub_cancel] at hnat
              have hcast : (Nat.choose (r + 1) 2 : ℝ) * 2 = ((r : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hnat
              linarith
            have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
            have hsub2 : r + 1 - 2 = r - 1 := by omega
            unfold e0; rw [hsub1, hneg, hch2, hc1, hsub2]
            push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring)
      have hconv := alt_conv_c2e (a := m) (by omega) (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega] at hconv
      rw [hbij, sum_div_eq, hconv]
    have hsplit : ∑ r ∈ Finset.Icc 2 (n - 1),
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) *
          (e0 m (n - 1 - r) + γ * T0 m (n - 1 - r)) / (m : ℝ) ^ (r - 2) =
        3 * (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 3) +
        γ * (3 * (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) / (m : ℝ) ^ (n - 3)) := by
      rw [← hS1, ← hS2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    change -(∑ r ∈ Finset.Icc 2 (n - 1),
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r 2 : ℝ) *
          (e0 m (n - 1 - r) + γ * T0 m (n - 1 - r)) / (m : ℝ) ^ (r - 2)) -
      γ * (∑ r ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) 2 : ℝ) * e0 m (n - 1 - r) /
          (m : ℝ) ^ (r + 1 - 2)) = _
    rw [hsplit, hS3]
    dsimp only [γ]; unfold gammaStar
    obtain ⟨hne, h51, _, h54, _, h42, h43, _, h32, _, _, _, _, _⟩ := choose_rel_m5 hn hm
    rw [h51, h54, h42, h43, h32]
    rcases hne with ⟨_, _, _, _, _, dMN1, dMN2, dMN3, dM2N2, _, dN1⟩
    by_cases hn2_eq : n = 2
    · subst hn2_eq
      simp only [Nat.reduceSub, pow_zero, pow_one, div_one, Nat.cast_ofNat] at dMN1 dMN2 dMN3 dM2N2 dN1 ⊢
      have hd1 : (m : ℝ) - 8 ≠ 0 := by intro h; exact dM2N2 (by linarith)
      field_simp [hm_ne, dMN1, dMN2, dMN3, dM2N2, dN1, hd1]
      apply mul_right_cancel₀ hd1
      field_simp [hd1]
      ring
    · have hn3 : 3 ≤ n := by omega
      have hpow1 : (m : ℝ) ^ (n - 2) = (m : ℝ) ^ (n - 3) * (m : ℝ) := by
        rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
      have hpow2 : (m : ℝ) ^ (n - 1) = (m : ℝ) ^ (n - 3) * (m : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hm3_ne : (m : ℝ) ^ (n - 3) ≠ 0 := pow_ne_zero _ hm_ne
      have dM2N2' : (m : ℝ) - (n : ℝ) ^ 2 * 2 ≠ 0 := by intro h; exact dM2N2 (by linarith)
      rw [hpow1, hpow2]
      field_simp [hm_ne, hm3_ne, dMN1, dMN2, dMN3, dM2N2, dM2N2', dN1]
      ring
  -- Step 2: lower bound (n - 2)! * c0Coeff m n γ 2 ≥ (7 / 2) * n
  rw [hclosed]
  have hprod := choose_m5_prod_ge hn hm (k := n - 1) (le_refl (n - 1))
  have hfac : (Nat.factorial (n - 1) : ℝ) = ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [show ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega)]; simp]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) *
      ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1) := by
    have h1 : 0 < (m : ℝ) - 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h2 : 0 < (m : ℝ) - (n : ℝ) - 3 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h3 : 0 < (m : ℝ) - (n : ℝ) - 2 := by linarith
    have h4 : 0 < (m : ℝ) - (n : ℝ) - 1 := by linarith
    positivity
  -- 4-factor inequality: (m - 2n^2)(m - n - 3)(m - n - 2)(m - n - 1) ≤ m^3 * (m - 4)
  have h4fac : ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) *
      ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1) ≤ (m : ℝ) ^ 3 * ((m : ℝ) - 4) := by
    have h1 : 0 ≤ (m : ℝ) - 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h2 : 0 ≤ (m : ℝ) - (n : ℝ) - 3 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h3 : 0 ≤ (m : ℝ) - (n : ℝ) - 2 := by linarith
    have h4 : 0 ≤ (m : ℝ) - (n : ℝ) - 1 := by linarith
    have ha : (m : ℝ) - 2 * (n : ℝ) ^ 2 ≤ (m : ℝ) - 4 := by nlinarith
    have hb : (m : ℝ) - (n : ℝ) - 3 ≤ (m : ℝ) := by linarith
    have hc : (m : ℝ) - (n : ℝ) - 2 ≤ (m : ℝ) := by linarith
    have hd : (m : ℝ) - (n : ℝ) - 1 ≤ (m : ℝ) := by linarith
    have hm4_nn : 0 ≤ (m : ℝ) - 4 := by linarith
    have hm_nn : 0 ≤ (m : ℝ) := by linarith
    have hab := mul_le_mul ha hb h2 hm4_nn
    have hcd := mul_le_mul hc hd h4 hm_nn
    have habcd := mul_le_mul hab hcd (mul_nonneg h3 h4) (mul_nonneg hm4_nn hm_nn)
    linarith
  have hrat : (36 / 10 : ℝ) * (n : ℝ) ≤
      ((m : ℝ) ^ 2 * ((m : ℝ) - 4) * (5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
        (((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) * ((m : ℝ) - (n : ℝ) - 2) *
          ((m : ℝ) - (n : ℝ) - 1)) := by
    rw [le_div_iff₀ hden_pos]
    have hlin : (36 / 10 : ℝ) * (n : ℝ) * (m : ℝ) ≤ 5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    calc (36 / 10 : ℝ) * (n : ℝ) * (((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) *
            ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1))
        ≤ (36 / 10 : ℝ) * (n : ℝ) * ((m : ℝ) ^ 3 * ((m : ℝ) - 4)) :=
          mul_le_mul_of_nonneg_left h4fac (by positivity)
      _ = (m : ℝ) ^ 2 * ((m : ℝ) - 4) * ((36 / 10 : ℝ) * (n : ℝ) * (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) - 4) * (5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlin (by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)])
  have hrew :
      (Nat.factorial (n - 2) : ℝ) * (((Nat.choose (m - 5) (n - 1) : ℝ) / (m : ℝ) ^ (n - 1)) *
        (((m : ℝ) ^ 2 * ((m : ℝ) - 4) * ((n : ℝ) - 1) * (5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) * ((m : ℝ) - (n : ℝ) - 2) *
            ((m : ℝ) - (n : ℝ) - 1)))) =
      ((Nat.factorial (n - 1) : ℝ) * (Nat.choose (m - 5) (n - 1) : ℝ) / (m : ℝ) ^ (n - 1)) *
        (((m : ℝ) ^ 2 * ((m : ℝ) - 4) * (5 * (m : ℝ) * (n : ℝ) - 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 3) * ((m : ℝ) - (n : ℝ) - 2) *
            ((m : ℝ) - (n : ℝ) - 1))) := by
    rw [hfac]; ring
  rw [hrew]
  calc (7 / 2 : ℝ) * (n : ℝ)
      ≤ (99 / 100 : ℝ) * ((36 / 10 : ℝ) * (n : ℝ)) := by nlinarith
    _ ≤ _ := mul_le_mul hprod hrat (by positivity) (by positivity)

/-- Helper: `gammaStar m n` satisfies `0 < gammaStar m n ≤ 2 * n`. -/
private lemma gammaStar_bounds {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    0 < gammaStar m n ∧ gammaStar m n ≤ 2 * (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) - 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold gammaStar
  constructor
  · positivity
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]

/-- Helper: `(k)! * g0 (gammaStar m n) m k ≤ 101 / 100`. -/
private lemma fact_mul_g0_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) (k : ℕ) (hk : k ≤ n) :
    (Nat.factorial k : ℝ) * g0 (gammaStar m n) m k ≤ 101 / 100 := by
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  obtain ⟨hγ_pos, hγ_le⟩ := gammaStar_bounds hn hm
  have he : (Nat.factorial k : ℝ) * e0 m k ≤ 1 := by
    unfold e0
    have hch := choose_div_pow_le_inv_fact (le_refl m) hm1 (k := k)
    have hf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc (Nat.factorial k : ℝ) * ((Nat.choose m k : ℝ) / (m : ℝ) ^ k)
        ≤ (Nat.factorial k : ℝ) * (1 / (Nat.factorial k : ℝ)) := mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
      _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
  have hT : (Nat.factorial k : ℝ) * T0 m k ≤ (n : ℝ) / (m : ℝ) := by
    unfold T0
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      have hch := choose_div_pow_le_inv_fact (show m - 1 ≤ m by omega) hm1 (k := k - 1)
      have hf_eq : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
      have hpow : (m : ℝ) ^ k = (m : ℝ) ^ (k - 1) * (m : ℝ) := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      calc (Nat.factorial k : ℝ) * ((Nat.choose (m - 1) (k - 1) : ℝ) / (m : ℝ) ^ k)
          = ((k : ℝ) / (m : ℝ)) * ((Nat.factorial (k - 1) : ℝ) *
              ((Nat.choose (m - 1) (k - 1) : ℝ) / (m : ℝ) ^ (k - 1))) := by rw [hf_eq, hpow]; ring
        _ ≤ ((k : ℝ) / (m : ℝ)) * ((Nat.factorial (k - 1) : ℝ) * (1 / (Nat.factorial (k - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)) (by positivity)
        _ = (k : ℝ) / (m : ℝ) := by rw [mul_one_div_cancel (ne_of_gt hf_pos), mul_one]
        _ ≤ (n : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hkR (le_of_lt hm_pos)
    · simp only [hk1, ↓reduceIte, mul_zero]; positivity
  have hγT : (Nat.factorial k : ℝ) * (gammaStar m n * T0 m k) ≤ 1 / 100 := by
    calc (Nat.factorial k : ℝ) * (gammaStar m n * T0 m k)
        = gammaStar m n * ((Nat.factorial k : ℝ) * T0 m k) := by ring
      _ ≤ (2 * (n : ℝ)) * ((n : ℝ) / (m : ℝ)) :=
          mul_le_mul hγ_le hT (by unfold T0; split_ifs <;> positivity) (by positivity)
      _ = (2 * (n : ℝ) ^ 2) / (m : ℝ) := by ring
      _ ≤ 1 / 100 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]
          nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  unfold g0; rw [mul_add]; linarith

/-- Tail bound for `Phi0`: `(n - 2)! * ∑_{k=3}^n |c0Coeff m n γ k| * A^(k - 2) ≤ n`. -/
private lemma Phi0_tail_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    (Nat.factorial (n - 2) : ℝ) * ∑ k ∈ Finset.Icc 3 n, |c0Coeff m n (gammaStar m n) k| * A ^ (k - 2) ≤
      (n : ℝ) := by
  intro A
  let γ : ℝ := gammaStar m n
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  obtain ⟨hγ_pos, hγ_le⟩ := gammaStar_bounds hn hm
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith
  have hinv_mA : 1 / ((m : ℝ) * A) ≤ 1 / 80 := by
    dsimp only [A]
    have hrew : 1 / ((m : ℝ) * (1 / (20 * (n : ℝ) ^ 2))) = (20 * (n : ℝ) ^ 2) / (m : ℝ) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos]
    rw [hrew, div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  -- Helper: ∑_{k ∈ Icc 3 s} choose s k / m^(s - k) * A^(k - 2) ≤ A^(s - 2) * (81 / 80)^s
  have hbinom_tail : ∀ s : ℕ, 3 ≤ s →
      ∑ k ∈ Finset.Icc 3 s, (Nat.choose s k : ℝ) / (m : ℝ) ^ (s - k) * A ^ (k - 2) ≤
        A ^ (s - 2) * (81 / 80 : ℝ) ^ s := by
    intro s hs
    have hle1 : ∑ k ∈ Finset.Icc 3 s, (Nat.choose s k : ℝ) / (m : ℝ) ^ (s - k) * A ^ (k - 2) ≤
        A ^ (s - 2) * ∑ k ∈ Finset.range (s + 1), (Nat.choose s k : ℝ) * (1 / ((m : ℝ) * A)) ^ (s - k) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 3 s,
          (Nat.choose s k : ℝ) / (m : ℝ) ^ (s - k) * A ^ (k - 2) =
            A ^ (s - 2) * ((Nat.choose s k : ℝ) * (1 / ((m : ℝ) * A)) ^ (s - k)) := by
        intro k hk
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
        have hpow : A ^ (s - 2) = A ^ (k - 2) * A ^ (s - k) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, one_div, mul_inv, mul_pow, inv_pow, inv_pow, div_eq_mul_inv]
        have hA_ne : A ^ (s - k) ≠ 0 := pow_ne_zero _ (ne_of_gt hA_pos)
        field_simp [hA_ne]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hk).2; omega
    have hsum_pow : ∑ k ∈ Finset.range (s + 1), (Nat.choose s k : ℝ) * (1 / ((m : ℝ) * A)) ^ (s - k) =
        (1 + 1 / ((m : ℝ) * A)) ^ s := by
      rw [add_pow]
      refine Finset.sum_congr rfl (fun k _ => by rw [one_pow, one_mul]; ring)
    calc _ ≤ A ^ (s - 2) * (1 + 1 / ((m : ℝ) * A)) ^ s := hsum_pow ▸ hle1
      _ ≤ A ^ (s - 2) * (81 / 80 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) s) (by positivity)
  -- Split |c0Coeff m n γ k| into Sum 1 (g0 part) and Sum 2 (γ * e0 part), swap sums over k and r
  have htri :
      ∑ k ∈ Finset.Icc 3 n, |c0Coeff m n γ k| * A ^ (k - 2) ≤
        (∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
          (∑ k ∈ Finset.Icc 3 r, (Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2))) +
        γ * (∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
          (∑ k ∈ Finset.Icc 3 (r + 1), (Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2))) := by
    have hstep1 : ∀ k ∈ Finset.Icc 3 n,
        |c0Coeff m n γ k| * A ^ (k - 2) ≤
          (∑ r ∈ Finset.Icc k (n - 1),
            ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2))) +
          γ * (∑ r ∈ Finset.Icc (k - 1) (n - 1),
            (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
              ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2))) := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 : |c0Coeff m n γ k| ≤
          |∑ r ∈ Finset.Icc k (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) *
            g0 γ m (n - 1 - r) / (m : ℝ) ^ (r - k)| +
          γ * |∑ r ∈ Finset.Icc (k - 1) (n - 1), (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) *
            (Nat.choose (r + 1) k : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k)| := by
        unfold c0Coeff
        simp only [show k ≠ 0 by omega, ↓reduceIte, zero_sub]
        have hsub := abs_sub
          (-(∑ r ∈ Finset.Icc k (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) *
            g0 γ m (n - 1 - r) / (m : ℝ) ^ (r - k)))
          (γ * ∑ r ∈ Finset.Icc (k - 1) (n - 1), (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) *
            (Nat.choose (r + 1) k : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k))
        rw [abs_neg, abs_mul, abs_of_pos hγ_pos] at hsub
        exact hsub
      have ha : |∑ r ∈ Finset.Icc k (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) *
            g0 γ m (n - 1 - r) / (m : ℝ) ^ (r - k)| ≤
          ∑ r ∈ Finset.Icc k (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
            ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k)) := by
        calc _ ≤ ∑ r ∈ Finset.Icc k (n - 1),
              |(-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) * g0 γ m (n - 1 - r) / (m : ℝ) ^ (r - k)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have hg0_nn : 0 ≤ g0 γ m (n - 1 - r) := by unfold g0 e0 T0; split_ifs <;> positivity
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg hg0_nn,
              abs_of_nonneg (by positivity)]
            ring
      have hb : |∑ r ∈ Finset.Icc (k - 1) (n - 1), (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) *
            (Nat.choose (r + 1) k : ℝ) * e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k)| ≤
          ∑ r ∈ Finset.Icc (k - 1) (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
            ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k)) := by
        calc _ ≤ ∑ r ∈ Finset.Icc (k - 1) (n - 1),
              |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * (Nat.choose (r + 1) k : ℝ) *
                e0 m (n - 1 - r) / (m : ℝ) ^ (r + 1 - k)| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have he0_nn : 0 ≤ e0 m (n - 1 - r) := by unfold e0; positivity
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg he0_nn,
              abs_of_nonneg (by positivity)]
            ring
      have hcomb : |c0Coeff m n γ k| ≤
          (∑ r ∈ Finset.Icc k (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
            ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k))) +
          γ * (∑ r ∈ Finset.Icc (k - 1) (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
            ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k))) := by
        have := mul_le_mul_of_nonneg_left hb (le_of_lt hγ_pos); linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ A ^ (k - 2) by positivity)
      rw [add_mul, mul_assoc γ, Finset.sum_mul, Finset.sum_mul] at hmul
      have hrew1 : ∀ r ∈ Finset.Icc k (n - 1),
          ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k)) * A ^ (k - 2) =
          ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2)) :=
        fun r _ => by ring
      have hrew2 : ∀ r ∈ Finset.Icc (k - 1) (n - 1),
          (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) * ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k)) *
            A ^ (k - 2) =
          (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
            ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2)) :=
        fun r _ => by ring
      rw [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2] at hmul
      exact hmul
    -- Swap sums over (k, r)
    have hsw1 :
        ∑ k ∈ Finset.Icc 3 n, ∑ r ∈ Finset.Icc k (n - 1),
            ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2)) =
          ∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
            ∑ k ∈ Finset.Icc 3 r, (Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢; omega)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
          exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩)
        (fun _ _ => rfl)
    have hsw2 :
        ∑ k ∈ Finset.Icc 3 n, ∑ r ∈ Finset.Icc (k - 1) (n - 1),
            (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
              ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2)) =
          ∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
            ∑ k ∈ Finset.Icc 3 (r + 1), (Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢; omega)
        (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun y hy => by
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
          exact ⟨⟨y.2, y.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩)
        (fun _ _ => rfl)
    calc _ ≤ ∑ k ∈ Finset.Icc 3 n,
            ((∑ r ∈ Finset.Icc k (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
              ((Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2))) +
            γ * (∑ r ∈ Finset.Icc (k - 1) (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
              ((Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2)))) :=
          Finset.sum_le_sum hstep1
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsw1, hsw2]
  -- Bound both swapped sums with qA = (1/40) * (81/80) = 81/3200 ≤ 1/30
  let qA : ℝ := 1 / 30
  have hqA_ge : (n : ℝ) * A * (81 / 80 : ℝ) ≤ qA := by dsimp only [qA]; linarith
  have hP1 : (Nat.factorial (n - 2) : ℝ) *
      ∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
        (∑ k ∈ Finset.Icc 3 r, (Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2)) ≤
      (20 / 100 : ℝ) * (n : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.Icc 3 (n - 1),
        (Nat.factorial (n - 2) : ℝ) * (((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
          (∑ k ∈ Finset.Icc 3 r, (Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2))) ≤
          ((101 / 100 : ℝ) * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * (((r + 1 : ℕ) : ℝ) * qA ^ (r - 2)) := by
      intro r hr
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
      have hf_le := fact_le_pow_mul_fact (show n - 1 - r ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
      rw [show n - 2 - (n - 1 - r) = r - 1 by omega] at hf_le
      have hg0_bd := fact_mul_g0_le hn hm (n - 1 - r) (by omega)
      have hbt := hbinom_tail r hr3
      have hg0_nn : 0 ≤ g0 γ m (n - 1 - r) := by unfold g0 e0 T0; split_ifs <;> positivity
      have hpow_q : (n : ℝ) ^ (r - 2) * A ^ (r - 2) * (81 / 80 : ℝ) ^ (r - 2) ≤ qA ^ (r - 2) := by
        rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hqA_ge _
      calc (Nat.factorial (n - 2) : ℝ) * (((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) *
              (∑ k ∈ Finset.Icc 3 r, (Nat.choose r k : ℝ) / (m : ℝ) ^ (r - k) * A ^ (k - 2)))
          ≤ ((n : ℝ) ^ (r - 1) * (Nat.factorial (n - 1 - r) : ℝ)) *
              (((r + 1 : ℕ) : ℝ) * g0 γ m (n - 1 - r) * (A ^ (r - 2) * (81 / 80 : ℝ) ^ r)) := by
            exact mul_le_mul hf_le (mul_le_mul_of_nonneg_left hbt (by positivity)) (by positivity) (by positivity)
        _ = ((Nat.factorial (n - 1 - r) : ℝ) * g0 γ m (n - 1 - r)) *
              ((81 / 80 : ℝ) ^ 2 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) *
                ((n : ℝ) ^ (r - 2) * A ^ (r - 2) * (81 / 80 : ℝ) ^ (r - 2))) := by
            have h1 : (n : ℝ) ^ (r - 1) = (n : ℝ) * (n : ℝ) ^ (r - 2) := by
              rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
            have h2 : (81 / 80 : ℝ) ^ r = (81 / 80 : ℝ) ^ 2 * (81 / 80 : ℝ) ^ (r - 2) := by
              rw [← pow_add, show 2 + (r - 2) = r by omega]
            rw [h1, h2]; ring
        _ ≤ (101 / 100 : ℝ) * ((81 / 80 : ℝ) ^ 2 * (n : ℝ) * ((r + 1 : ℕ) : ℝ) * qA ^ (r - 2)) :=
            mul_le_mul hg0_bd (mul_le_mul_of_nonneg_left hpow_q (by positivity)) (by positivity) (by norm_num)
        _ = ((101 / 100 : ℝ) * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * (((r + 1 : ℕ) : ℝ) * qA ^ (r - 2)) := by ring
    have hsum_q : ∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * qA ^ (r - 2) ≤ 15 / 100 := by
      have hbij : ∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * qA ^ (r - 2) =
          qA * ∑ t ∈ Finset.range (n - 3), (((t + 4 : ℕ) : ℝ) * qA ^ t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r - 3)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun t ht => ⟨t + 3, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
          (fun r hr => by
            have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
            rw [show r - 3 + 4 = r + 1 by omega, show r - 2 = (r - 3) + 1 by omega, pow_succ']; ring)
      rw [hbij]
      have hexp : ∑ t ∈ Finset.range (n - 3), (((t + 4 : ℕ) : ℝ) * qA ^ t) =
          (∑ t ∈ Finset.range (n - 3), ((t + 1 : ℕ) : ℝ) * qA ^ t) +
          3 * ∑ t ∈ Finset.range (n - 3), qA ^ t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
      rw [hexp]
      have g0 := geom_sum_le (show 0 ≤ qA by dsimp only [qA]; norm_num) (show qA < 1 by dsimp only [qA]; norm_num) (n - 3)
      have g1 := geom_sum1_le (show 0 ≤ qA by dsimp only [qA]; norm_num) (show qA < 1 by dsimp only [qA]; norm_num) (n - 3)
      dsimp only [qA] at g0 g1 ⊢; norm_num at g0 g1 ⊢; linarith
    calc _ ≤ ∑ r ∈ Finset.Icc 3 (n - 1),
            ((101 / 100 : ℝ) * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * (((r + 1 : ℕ) : ℝ) * qA ^ (r - 2)) :=
          Finset.sum_le_sum hterm
      _ = ((101 / 100 : ℝ) * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) *
            ∑ r ∈ Finset.Icc 3 (n - 1), ((r + 1 : ℕ) : ℝ) * qA ^ (r - 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((101 / 100 : ℝ) * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * (15 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_q (by positivity)
      _ ≤ (20 / 100 : ℝ) * (n : ℝ) := by linarith
  have hP2 : (Nat.factorial (n - 2) : ℝ) * (γ *
      ∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
        (∑ k ∈ Finset.Icc 3 (r + 1), (Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2))) ≤
      (80 / 100 : ℝ) * (n : ℝ) := by
    rw [← mul_assoc, Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.Icc 2 (n - 1),
        ((Nat.factorial (n - 2) : ℝ) * γ) * ((((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
          (∑ k ∈ Finset.Icc 3 (r + 1), (Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2))) ≤
          (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * ((((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1)) := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
      have hf_le := fact_le_pow_mul_fact (show n - 1 - r ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
      rw [show n - 2 - (n - 1 - r) = r - 1 by omega] at hf_le
      have he0_bd : (Nat.factorial (n - 1 - r) : ℝ) * e0 m (n - 1 - r) ≤ 1 := by
        unfold e0
        have hch := choose_div_pow_le_inv_fact (le_refl m) hm1 (k := n - 1 - r)
        have hf_pos : (0 : ℝ) < (Nat.factorial (n - 1 - r) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        calc _ ≤ (Nat.factorial (n - 1 - r) : ℝ) * (1 / (Nat.factorial (n - 1 - r) : ℝ)) :=
              mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
          _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
      have hbt := hbinom_tail (r + 1) (by omega)
      rw [show r + 1 - 2 = r - 1 by omega] at hbt
      have he0_nn : 0 ≤ e0 m (n - 1 - r) := by unfold e0; positivity
      have hpow_q : (n : ℝ) ^ (r - 1) * A ^ (r - 1) * (81 / 80 : ℝ) ^ (r - 1) ≤ qA ^ (r - 1) := by
        rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hqA_ge _
      calc ((Nat.factorial (n - 2) : ℝ) * γ) * ((((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) *
              (∑ k ∈ Finset.Icc 3 (r + 1), (Nat.choose (r + 1) k : ℝ) / (m : ℝ) ^ (r + 1 - k) * A ^ (k - 2)))
          ≤ (((n : ℝ) ^ (r - 1) * (Nat.factorial (n - 1 - r) : ℝ)) * (2 * (n : ℝ))) *
              ((((r + 1) ^ 2 : ℕ) : ℝ) * e0 m (n - 1 - r) * (A ^ (r - 1) * (81 / 80 : ℝ) ^ (r + 1))) :=
            mul_le_mul (mul_le_mul hf_le hγ_le (le_of_lt hγ_pos) (by positivity))
              (mul_le_mul_of_nonneg_left hbt (by positivity)) (by positivity) (by positivity)
        _ = ((Nat.factorial (n - 1 - r) : ℝ) * e0 m (n - 1 - r)) *
              (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ) * (((r + 1) ^ 2 : ℕ) : ℝ) *
                ((n : ℝ) ^ (r - 1) * A ^ (r - 1) * (81 / 80 : ℝ) ^ (r - 1))) := by
            have h2 : (81 / 80 : ℝ) ^ (r + 1) = (81 / 80 : ℝ) ^ 2 * (81 / 80 : ℝ) ^ (r - 1) := by
              rw [← pow_add, show 2 + (r - 1) = r + 1 by omega]
            rw [h2]; ring
        _ ≤ 1 * (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ) * (((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1)) :=
            mul_le_mul he0_bd (mul_le_mul_of_nonneg_left hpow_q (by positivity)) (by positivity) zero_le_one
        _ = (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * ((((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1)) := by ring
    have hsum_q : ∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1) ≤ 35 / 100 := by
      have hbij : ∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1) =
          qA * ∑ t ∈ Finset.range (n - 2), (((t + 3 : ℕ) : ℝ) ^ 2 * qA ^ t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r - 2)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun t ht => ⟨t + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
          (fun r hr => by
            have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
            rw [show r - 2 + 3 = r + 1 by omega, show r - 1 = (r - 2) + 1 by omega, pow_succ']; push_cast; ring)
      rw [hbij]
      have hexp : ∑ t ∈ Finset.range (n - 2), (((t + 3 : ℕ) : ℝ) ^ 2 * qA ^ t) =
          (∑ t ∈ Finset.range (n - 2), ((t + 1 : ℕ) : ℝ) ^ 2 * qA ^ t) +
          4 * (∑ t ∈ Finset.range (n - 2), ((t + 1 : ℕ) : ℝ) * qA ^ t) +
          4 * ∑ t ∈ Finset.range (n - 2), qA ^ t := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
      rw [hexp]
      have g0 := geom_sum_le (show 0 ≤ qA by dsimp only [qA]; norm_num) (show qA < 1 by dsimp only [qA]; norm_num) (n - 2)
      have g1 := geom_sum1_le (show 0 ≤ qA by dsimp only [qA]; norm_num) (show qA < 1 by dsimp only [qA]; norm_num) (n - 2)
      have g2 := geom_sum2_le (show 0 ≤ qA by dsimp only [qA]; norm_num) (show qA < 1 by dsimp only [qA]; norm_num) (n - 2)
      dsimp only [qA] at g0 g1 g2 ⊢; norm_num at g0 g1 g2 ⊢; linarith
    calc _ ≤ ∑ r ∈ Finset.Icc 2 (n - 1),
            (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * ((((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1)) :=
          Finset.sum_le_sum hterm
      _ = (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) *
            ∑ r ∈ Finset.Icc 2 (n - 1), (((r + 1) ^ 2 : ℕ) : ℝ) * qA ^ (r - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (81 / 80 : ℝ) ^ 2 * (n : ℝ)) * (35 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_q (by positivity)
      _ ≤ (80 / 100 : ℝ) * (n : ℝ) := by linarith
  have hmul_tri := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
  rw [mul_add] at hmul_tri
  linarith

/-- Lemma 2.4 (Piece A) — `0 ≤ Phi0 m n (gammaStar m n) x` for all `x ∈ [0, 1 / (20 * n^2)]`. -/
private lemma Phi0_nonneg {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxA : x ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    0 ≤ Phi0 m n (gammaStar m n) x := by
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let δ : ℝ := x - 1 / (m : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hinv_le : 1 / (m : ℝ) ≤ A := by
    dsimp only [A]; rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hδ_abs : |δ| ≤ A := by
    dsimp only [δ]; rw [abs_le]
    have hinv_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    have hxA' : x ≤ A := hxA
    constructor <;> linarith
  have hx_eq : x = 1 / (m : ℝ) + δ := by dsimp only [δ]; ring
  rw [hx_eq, Phi0_taylor_expansion hn (gammaStar m n) δ]
  have hsplit : Finset.range (n + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 n := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, Phi0_c0_eq_zero hn hm, Phi0_c1_eq_zero hn hm]
  simp only [zero_mul, zero_add]
  have htail_abs :
      |∑ k ∈ Finset.Icc 3 n, c0Coeff m n (gammaStar m n) k * δ ^ k| ≤
        (∑ k ∈ Finset.Icc 3 n, |c0Coeff m n (gammaStar m n) k| * A ^ (k - 2)) * δ ^ 2 := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ k ∈ Finset.Icc 3 n, |c0Coeff m n (gammaStar m n) k * δ ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [abs_mul, abs_pow, show |δ| ^ k = |δ| ^ (k - 2) * δ ^ 2 by
            rw [← sq_abs δ, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]]
          have hpow := pow_le_pow_left₀ (abs_nonneg δ) hδ_abs (k - 2)
          have h1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg (c0Coeff m n (gammaStar m n) k))
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
          linarith
  have hc2 := Phi0_c2_ge hn hm
  have htl := Phi0_tail_le hn hm
  have hf_pos : (0 : ℝ) < (Nat.factorial (n - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 2)
  have hdiff_nn : 0 ≤ c0Coeff m n (gammaStar m n) 2 -
      ∑ k ∈ Finset.Icc 3 n, |c0Coeff m n (gammaStar m n) k| * A ^ (k - 2) := by
    have : 0 ≤ (Nat.factorial (n - 2) : ℝ) * (c0Coeff m n (gammaStar m n) 2 -
        ∑ k ∈ Finset.Icc 3 n, |c0Coeff m n (gammaStar m n) k| * A ^ (k - 2)) := by
      rw [mul_sub]; linarith
    exact nonneg_of_mul_nonneg_right this hf_pos
  have hge := mul_le_mul_of_nonneg_right hdiff_nn (sq_nonneg δ)
  have habs_neg := neg_abs_le (∑ k ∈ Finset.Icc 3 n, c0Coeff m n (gammaStar m n) k * δ ^ k)
  linarith

/-- Exact closed form for `Phi2 m n (gammaStar m n)`. -/
private lemma Phi2_closed_form {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    Phi2 m n (gammaStar m n) =
      ((Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2)) *
        ((((m : ℝ) - 4) * ((m : ℝ) ^ 3 - 4 * (m : ℝ) ^ 2 * (n : ℝ) - 3 * (m : ℝ) ^ 2 +
            4 * (m : ℝ) * (n : ℝ) ^ 2 + 7 * (m : ℝ) * (n : ℝ) + 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1))) := by
  have hm5 : 5 ≤ m := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let γ : ℝ := gammaStar m n
  unfold Phi2 g2
  have hSc : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ r =
      (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 3) := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte]
      have htrunc : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ r =
          ∑ r ∈ Finset.range (n - 2), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ r := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r hr hrnot => ?_)
        have hlt : ¬ (2 ≤ n - 1 - r) := by rw [Finset.mem_range] at hr hrnot; omega
        unfold c2; simp [hlt]
      have hconv := alt_conv_p1 (a := m - 2) (by omega) (n - 3)
      rw [show n - 3 + 1 = n - 2 by omega, show m - 2 - 2 = m - 4 by omega] at hconv
      rw [htrunc]
      have hrew : ∀ r ∈ Finset.range (n - 2),
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ r =
            ((-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose (m - 2) (n - 3 - r) : ℝ)) / (m : ℝ) ^ (n - 3) := by
        intro r hr
        have hrn : r ≤ n - 3 := by have := Finset.mem_range.mp hr; omega
        have hge2 : 2 ≤ n - 1 - r := by omega
        have hsub : n - 1 - r - 2 = n - 3 - r := by omega
        have hpow : (m : ℝ) ^ (n - 3 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 3) := by
          rw [← pow_add]; congr 1; omega
        unfold c2; simp only [hge2, ↓reduceIte, hsub]
        push_cast; rw [← hpow, ← mul_div_assoc, div_div]
      rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
    · have hn2 : n = 2 := by omega
      subst hn2
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [c2]
  have hSt : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * t2 m (n - 1 - r) / (m : ℝ) ^ r =
      (Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2) -
      (1 / 2 : ℝ) * (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) / (m : ℝ) ^ (n - 3) := by
    have hpart1 : ∑ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
          (if 1 ≤ n - 1 - r then (Nat.choose (m - 3) (n - 1 - r - 1) : ℝ) / (m : ℝ) ^ (n - 1 - r - 1) else 0) /
          (m : ℝ) ^ r = (Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2) := by
      have htrunc :
          ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            (if 1 ≤ n - 1 - r then (Nat.choose (m - 3) (n - 1 - r - 1) : ℝ) / (m : ℝ) ^ (n - 1 - r - 1) else 0) /
            (m : ℝ) ^ r =
          ∑ r ∈ Finset.range (n - 1), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            (if 1 ≤ n - 1 - r then (Nat.choose (m - 3) (n - 1 - r - 1) : ℝ) / (m : ℝ) ^ (n - 1 - r - 1) else 0) /
            (m : ℝ) ^ r := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r hr hrnot => ?_)
        have hlt : ¬ (1 ≤ n - 1 - r) := by rw [Finset.mem_range] at hr hrnot; omega
        simp [hlt]
      have hconv := alt_conv_p1 (a := m - 3) (by omega) (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega, show m - 3 - 2 = m - 5 by omega] at hconv
      rw [htrunc]
      have hrew : ∀ r ∈ Finset.range (n - 1),
          (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
            (if 1 ≤ n - 1 - r then (Nat.choose (m - 3) (n - 1 - r - 1) : ℝ) / (m : ℝ) ^ (n - 1 - r - 1) else 0) /
            (m : ℝ) ^ r =
          ((-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose (m - 3) (n - 2 - r) : ℝ)) / (m : ℝ) ^ (n - 2) := by
        intro r hr
        have hrn : r ≤ n - 2 := by have := Finset.mem_range.mp hr; omega
        have hge1 : 1 ≤ n - 1 - r := by omega
        have hsub : n - 1 - r - 1 = n - 2 - r := by omega
        have hpow : (m : ℝ) ^ (n - 2 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 2) := by
          rw [← pow_add]; congr 1; omega
        simp only [hge1, ↓reduceIte, hsub]
        push_cast; rw [← hpow, ← mul_div_assoc, div_div]
      rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
    have hpart2 : ∑ r ∈ Finset.range n,
        (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
          (if 3 ≤ n - 1 - r then (1 / 2 : ℝ) * (Nat.choose (m - 3) (n - 1 - r - 3) : ℝ) /
            (m : ℝ) ^ (n - 1 - r - 2) else 0) / (m : ℝ) ^ r =
        (1 / 2 : ℝ) * (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) / (m : ℝ) ^ (n - 3) := by
      by_cases hn4 : 4 ≤ n
      · simp only [hn4, ↓reduceIte]
        have htrunc :
            ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
              (if 3 ≤ n - 1 - r then (1 / 2 : ℝ) * (Nat.choose (m - 3) (n - 1 - r - 3) : ℝ) /
                (m : ℝ) ^ (n - 1 - r - 2) else 0) / (m : ℝ) ^ r =
            ∑ r ∈ Finset.range (n - 3), (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
              (if 3 ≤ n - 1 - r then (1 / 2 : ℝ) * (Nat.choose (m - 3) (n - 1 - r - 3) : ℝ) /
                (m : ℝ) ^ (n - 1 - r - 2) else 0) / (m : ℝ) ^ r := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r hr hrnot => ?_)
          have hlt : ¬ (3 ≤ n - 1 - r) := by rw [Finset.mem_range] at hr hrnot; omega
          simp [hlt]
        have hconv := alt_conv_p1 (a := m - 3) (by omega) (n - 4)
        rw [show n - 4 + 1 = n - 3 by omega, show m - 3 - 2 = m - 5 by omega] at hconv
        rw [htrunc]
        have hrew : ∀ r ∈ Finset.range (n - 3),
            (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) *
              (if 3 ≤ n - 1 - r then (1 / 2 : ℝ) * (Nat.choose (m - 3) (n - 1 - r - 3) : ℝ) /
                (m : ℝ) ^ (n - 1 - r - 2) else 0) / (m : ℝ) ^ r =
            ((-1 : ℝ) ^ r * ((r : ℝ) + 1) * (Nat.choose (m - 3) (n - 4 - r) : ℝ)) *
              ((1 / 2 : ℝ) / (m : ℝ) ^ (n - 3)) := by
          intro r hr
          have hrn : r ≤ n - 4 := by have := Finset.mem_range.mp hr; omega
          have hge3 : 3 ≤ n - 1 - r := by omega
          have hsub1 : n - 1 - r - 3 = n - 4 - r := by omega
          have hsub2 : n - 1 - r - 2 = n - 3 - r := by omega
          have hpow : (m : ℝ) ^ (n - 3 - r) * (m : ℝ) ^ r = (m : ℝ) ^ (n - 3) := by
            rw [← pow_add]; congr 1; omega
          simp only [hge3, ↓reduceIte, hsub1, hsub2]
          push_cast; rw [← hpow, ← mul_div_assoc, div_div]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, hconv]; ring
      · simp only [hn4, ↓reduceIte, mul_zero, zero_div]
        refine Finset.sum_eq_zero (fun r _ => ?_)
        have hlt : ¬ (3 ≤ n - 1 - r) := by omega
        simp [hlt]
    rw [← hpart1, ← hpart2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => by unfold t2; ring)
  have hSc2 : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ (r + 1) =
      (2 * (if 3 ≤ n then (Nat.choose (m - 5) (n - 3) : ℝ) else 0) -
        (if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0)) / (m : ℝ) ^ (n - 2) := by
    by_cases hn3 : 3 ≤ n
    · simp only [hn3, ↓reduceIte]
      have htrunc : ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ (r + 1) =
          ∑ r ∈ Finset.range (n - 2), (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ (r + 1) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r hr hrnot => ?_)
        have hlt : ¬ (2 ≤ n - 1 - r) := by rw [Finset.mem_range] at hr hrnot; omega
        unfold c2; simp [hlt]
      have hconv := alt_conv_sq (a := m - 2) (by omega) (n - 3)
      rw [show n - 3 + 1 = n - 2 by omega, show m - 2 - 3 = m - 5 by omega,
        show m - 2 - 2 = m - 4 by omega] at hconv
      rw [htrunc]
      have hrew : ∀ r ∈ Finset.range (n - 2),
          (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) / (m : ℝ) ^ (r + 1) =
            ((-1 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (Nat.choose (m - 2) (n - 3 - r) : ℝ)) / (m : ℝ) ^ (n - 2) := by
        intro r hr
        have hrn : r ≤ n - 3 := by have := Finset.mem_range.mp hr; omega
        have hge2 : 2 ≤ n - 1 - r := by omega
        have hsub : n - 1 - r - 2 = n - 3 - r := by omega
        have hpow : (m : ℝ) ^ (n - 3 - r) * (m : ℝ) ^ (r + 1) = (m : ℝ) ^ (n - 2) := by
          rw [← pow_add]; congr 1; omega
        unfold c2; simp only [hge2, ↓reduceIte, hsub]
        push_cast; rw [← hpow, ← mul_div_assoc, div_div]
      rw [Finset.sum_congr rfl hrew, sum_div_eq, hconv]
    · have hn2 : n = 2 := by omega
      subst hn2
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [c2]
  have hsplit : ∑ r ∈ Finset.range n,
      (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * c2 m (n - 1 - r) + γ * t2 m (n - 1 - r)) / (m : ℝ) ^ r =
      -(1 / 2 : ℝ) * ((if 3 ≤ n then (Nat.choose (m - 4) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 3)) +
      γ * ((Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2) -
        (1 / 2 : ℝ) * (if 4 ≤ n then (Nat.choose (m - 5) (n - 4) : ℝ) else 0) / (m : ℝ) ^ (n - 3)) := by
    rw [← hSc, ← hSt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hsplit, hSc2]
  dsimp only [γ]; unfold rhoN2 gammaStar c2 t2
  simp only [hn, show 1 ≤ n by omega, ↓reduceIte]
  have hmul_if : (if 3 ≤ n then (1 / 2 : ℝ) * (Nat.choose (m - 3) (n - 3) : ℝ) / (m : ℝ) ^ (n - 2) else 0) =
      (1 / 2 : ℝ) * (if 3 ≤ n then (Nat.choose (m - 3) (n - 3) : ℝ) else 0) / (m : ℝ) ^ (n - 2) := by
    split_ifs <;> ring
  rw [hmul_if]
  obtain ⟨hne, _, h53, h54, _, _, h43, h31, _, h33, _, h22, _, _⟩ := choose_rel_m5 hn hm
  rw [h53, h54, h43, h31, h33, h22]
  rcases hne with ⟨dM1, _, _, _, dMN, dMN1, dMN2, _, dM2N2, _, dN1⟩
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    simp only [Nat.reduceSub, pow_zero, pow_one, div_one, Nat.cast_ofNat, Nat.choose_zero_right] at dM1 dMN dMN1 dMN2 dM2N2 dN1 ⊢
    have hm8 : (m : ℝ) - 8 ≠ 0 := by intro h; exact dM2N2 (by linarith)
    have h28 : (2 : ℝ) * 2 ^ 2 = 8 := by norm_num
    rw [h28]
    field_simp [hm_ne, dM1, dMN, dMN1, dMN2, hm8]
    ring
  · have hn3 : 3 ≤ n := by omega
    have hpow1 : (m : ℝ) ^ (n - 2) = (m : ℝ) ^ (n - 3) * (m : ℝ) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    have hpow2 : (m : ℝ) ^ (n - 1) = (m : ℝ) ^ (n - 3) * (m : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hm3_ne : (m : ℝ) ^ (n - 3) ≠ 0 := pow_ne_zero _ hm_ne
    have dM2N2' : (m : ℝ) - (n : ℝ) ^ 2 * 2 ≠ 0 := by intro h; exact dM2N2 (by linarith)
    rw [hpow1, hpow2]
    field_simp [hm_ne, hm3_ne, dM1, dMN, dMN1, dMN2, dM2N2, dM2N2', dN1]
    ring

/-- Lemma 2.5 (Piece B) — Lower bound `(n - 2)! * Phi2 m n (gammaStar m n) ≥ 99 / 100`. -/
private lemma Phi2_ge {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) :
    (99 / 100 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) * Phi2 m n (gammaStar m n) := by
  rw [Phi2_closed_form hn hm]
  have hprod := choose_m5_prod_ge hn hm (k := n - 2) (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) *
      ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1) := by
    have h1 : 0 < (m : ℝ) - 1 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h2 : 0 < (m : ℝ) - 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h3 : 0 < (m : ℝ) - (n : ℝ) - 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h4 : 0 < (m : ℝ) - (n : ℝ) - 1 := by linarith
    positivity
  have hrat_ge_one : (1 : ℝ) ≤
      (((m : ℝ) - 4) * ((m : ℝ) ^ 3 - 4 * (m : ℝ) ^ 2 * (n : ℝ) - 3 * (m : ℝ) ^ 2 +
          4 * (m : ℝ) * (n : ℝ) ^ 2 + 7 * (m : ℝ) * (n : ℝ) + 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
        (((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1)) := by
    rw [one_le_div hden_pos]
    -- Group rat - den by powers of m:
    -- m^3*(2n^2 - 2n - 3) + m^2*(-4n^3 - 5n^2 + 18n + 9) + m*(n+1)*(2n^3 + 8n^2 - 19n - 6) - 2n^2*(n-2)*(n+5) ≥ 0
    have hident :
        ((m : ℝ) - 4) * ((m : ℝ) ^ 3 - 4 * (m : ℝ) ^ 2 * (n : ℝ) - 3 * (m : ℝ) ^ 2 +
            4 * (m : ℝ) * (n : ℝ) ^ 2 + 7 * (m : ℝ) * (n : ℝ) + 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2) -
          ((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1) =
        (m : ℝ) ^ 2 * ((m : ℝ) * (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 3) -
            (4 * (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2 - 18 * (n : ℝ) - 9)) +
        (m : ℝ) * (((n : ℝ) + 1) * (2 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 19 * (n : ℝ) - 6)) -
        2 * (n : ℝ) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) + 5) := by ring
    have hc3 : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 3 := by nlinarith
    have hc2 : 4 * (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2 - 18 * (n : ℝ) - 9 ≤ 6 * (n : ℝ) ^ 3 := by nlinarith
    have hc1 : 0 ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 19 * (n : ℝ) - 6) := by
      have : 0 ≤ 2 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 19 * (n : ℝ) - 6 := by
        have hfact : 2 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 19 * (n : ℝ) - 6 =
            ((n : ℝ) - 2) * (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 5) + 4 := by ring
        rw [hfact]; nlinarith
      positivity
    have hlead : 90 * (n : ℝ) ^ 6 ≤ (m : ℝ) * (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 3) -
        (4 * (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2 - 18 * (n : ℝ) - 9) := by
      have h1 : 100 * (n : ℝ) ^ 6 ≤ (m : ℝ) * (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 3) := by
        have hpos : 0 ≤ (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
        have ha : (m : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ 2) ≤ (m : ℝ) * (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 3) :=
          mul_le_mul_of_nonneg_left hc3 hpos
        have hb : 100 * (n : ℝ) ^ 6 ≤ (m : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ 2) := by
          have : 400 * (n : ℝ) ^ 4 ≤ (m : ℝ) := by linarith
          have hn2_nn : 0 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right this hn2_nn
          linarith
        linarith
      have h2 : 6 * (n : ℝ) ^ 3 ≤ 10 * (n : ℝ) ^ 6 := by
        have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
        nlinarith
      linarith
    have hconst : 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) + 5) ≤ (m : ℝ) ^ 2 * (90 * (n : ℝ) ^ 6) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
      have h1 : 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) + 5) ≤ 90 * (n : ℝ) ^ 6 := by
        have h3 : ((n : ℝ) - 2) * ((n : ℝ) + 5) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have h4 : 2 * (n : ℝ) ^ 2 * (((n : ℝ) - 2) * ((n : ℝ) + 5)) ≤ 4 * (n : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
          linarith
        have h5 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
        nlinarith
      have h2 : 90 * (n : ℝ) ^ 6 ≤ (m : ℝ) ^ 2 * (90 * (n : ℝ) ^ 6) := by
        have := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ 90 * (n : ℝ) ^ 6 by positivity)
        linarith
      linarith
    have hm_nn : 0 ≤ (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    have h1 := mul_le_mul_of_nonneg_left hlead (sq_nonneg (m : ℝ))
    have h2 : 0 ≤ (m : ℝ) * (((n : ℝ) + 1) * (2 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 19 * (n : ℝ) - 6)) :=
      mul_nonneg hm_nn hc1
    linarith only [hident, h1, h2, hconst]
  have hrew :
      (Nat.factorial (n - 2) : ℝ) * (((Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2)) *
        ((((m : ℝ) - 4) * ((m : ℝ) ^ 3 - 4 * (m : ℝ) ^ 2 * (n : ℝ) - 3 * (m : ℝ) ^ 2 +
            4 * (m : ℝ) * (n : ℝ) ^ 2 + 7 * (m : ℝ) * (n : ℝ) + 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1)))) =
      ((Nat.factorial (n - 2) : ℝ) * (Nat.choose (m - 5) (n - 2) : ℝ) / (m : ℝ) ^ (n - 2)) *
        ((((m : ℝ) - 4) * ((m : ℝ) ^ 3 - 4 * (m : ℝ) ^ 2 * (n : ℝ) - 3 * (m : ℝ) ^ 2 +
            4 * (m : ℝ) * (n : ℝ) ^ 2 + 7 * (m : ℝ) * (n : ℝ) + 2 * (m : ℝ) - 6 * (n : ℝ) ^ 2)) /
          (((m : ℝ) - 1) * ((m : ℝ) - 2 * (n : ℝ) ^ 2) * ((m : ℝ) - (n : ℝ) - 2) * ((m : ℝ) - (n : ℝ) - 1))) := by
    ring
  rw [hrew]
  calc (99 / 100 : ℝ) = (99 / 100 : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul hprod hrat_ge_one zero_le_one (by positivity)

/-! ### Section 4F: Pieces C, D, E — Remainder & Cross-Term Bounds (Lemmas 2.6–2.7) -/

private lemma abs_pow_sub_inv_pow_le {x m A : ℝ} (hx0 : 0 ≤ x) (hxA : x ≤ A)
    (hm_pos : 0 < m) (hinv : 1 / m ≤ A) (s : ℕ) :
    |x ^ s - 1 / m ^ s| ≤ A ^ s := by
  have ha0 : 0 ≤ x ^ s := pow_nonneg hx0 s
  have haA : x ^ s ≤ A ^ s := pow_le_pow_left₀ hx0 hxA s
  have hb0 : 0 ≤ 1 / m ^ s := by positivity
  have hbA : 1 / m ^ s ≤ A ^ s := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv s
  rw [abs_le]; constructor <;> linarith

/-- Lemma 2.6(1) (Piece C) — `(n - 2)! * |Phi2_delta m n (gammaStar m n) x| ≤ 34 / 100`. -/
private lemma Phi2_delta_abs_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxA : x ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    (Nat.factorial (n - 2) : ℝ) * |Phi2_delta m n (gammaStar m n) x| ≤ 34 / 100 := by
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let γ : ℝ := gammaStar m n
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hinv_le : 1 / (m : ℝ) ≤ A := by
    dsimp only [A]; rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith
  obtain ⟨hγ_pos, hγ_le⟩ := gammaStar_bounds hn hm
  -- Bounds on c2 and |t2|
  have hc2_bd : ∀ k : ℕ, (Nat.factorial (k - 2) : ℝ) * c2 m k ≤ 1 := by
    intro k; unfold c2
    by_cases hk2 : 2 ≤ k
    · simp only [hk2, ↓reduceIte]
      have hch := choose_div_pow_le_inv_fact (show m - 2 ≤ m by omega) hm1 (k := k - 2)
      have hf_pos : (0 : ℝ) < (Nat.factorial (k - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      calc _ ≤ (Nat.factorial (k - 2) : ℝ) * (1 / (Nat.factorial (k - 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
        _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
    · simp only [hk2, ↓reduceIte, mul_zero]; norm_num
  have ht2_bd : ∀ k : ℕ, k ≤ n → (Nat.factorial (k - 1) : ℝ) * |t2 m k| ≤ 1 := by
    intro k hk; unfold t2
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      have ha_nn : 0 ≤ (Nat.choose (m - 3) (k - 1) : ℝ) / (m : ℝ) ^ (k - 1) := by positivity
      have hb_nn : 0 ≤ (if 3 ≤ k then (1 / 2 : ℝ) * (Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 2) else 0) := by
        split_ifs <;> positivity
      have ha_le : (Nat.factorial (k - 1) : ℝ) * ((Nat.choose (m - 3) (k - 1) : ℝ) / (m : ℝ) ^ (k - 1)) ≤ 1 := by
        have hch := choose_div_pow_le_inv_fact (show m - 3 ≤ m by omega) hm1 (k := k - 1)
        have hf_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        calc _ ≤ (Nat.factorial (k - 1) : ℝ) * (1 / (Nat.factorial (k - 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
          _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
      have hb_le : (Nat.factorial (k - 1) : ℝ) *
          (if 3 ≤ k then (1 / 2 : ℝ) * (Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 2) else 0) ≤ 1 := by
        by_cases hk3 : 3 ≤ k
        · simp only [hk3, ↓reduceIte]
          have hch := choose_div_pow_le_inv_fact (show m - 3 ≤ m by omega) hm1 (k := k - 3)
          have hf_pos : (0 : ℝ) < (Nat.factorial (k - 3) : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hf_le := fact_le_pow_mul_fact (show k - 3 ≤ k - 1 by omega) (show k - 1 ≤ n by omega)
          rw [show k - 1 - (k - 3) = 2 by omega] at hf_le
          have hpow : (m : ℝ) ^ (k - 2) = (m : ℝ) ^ (k - 3) * (m : ℝ) := by
            rw [← pow_succ, show k - 3 + 1 = k - 2 by omega]
          have h1 : (Nat.factorial (k - 3) : ℝ) * ((Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 3)) ≤ 1 := by
            calc _ ≤ (Nat.factorial (k - 3) : ℝ) * (1 / (Nat.factorial (k - 3) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hch (le_of_lt hf_pos)
              _ = 1 := mul_one_div_cancel (ne_of_gt hf_pos)
          calc (Nat.factorial (k - 1) : ℝ) * ((1 / 2 : ℝ) * (Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 2))
              ≤ ((n : ℝ) ^ 2 * (Nat.factorial (k - 3) : ℝ)) *
                  ((1 / 2 : ℝ) * (Nat.choose (m - 3) (k - 3) : ℝ) / ((m : ℝ) ^ (k - 3) * (m : ℝ))) := by
                rw [hpow]; exact mul_le_mul_of_nonneg_right hf_le (by positivity)
            _ = ((n : ℝ) ^ 2 / (2 * (m : ℝ))) *
                  ((Nat.factorial (k - 3) : ℝ) * ((Nat.choose (m - 3) (k - 3) : ℝ) / (m : ℝ) ^ (k - 3))) := by ring
            _ ≤ ((n : ℝ) ^ 2 / (2 * (m : ℝ))) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 1 := by
                rw [mul_one, div_le_one (by positivity)]
                nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
        · simp only [hk3, ↓reduceIte, mul_zero]; norm_num
      have hf_nn : (0 : ℝ) ≤ (Nat.factorial (k - 1) : ℝ) := by positivity
      rw [← abs_of_nonneg hf_nn, ← abs_mul, abs_le]
      constructor <;> nlinarith
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  -- Bound (n - 2)! * |g2 γ m (n - 1 - r)| ≤ (5 / 2) * n^(r + 1) for 1 ≤ r ≤ n - 1
  have hg2_bd : ∀ r : ℕ, 1 ≤ r → r ≤ n - 1 →
      (Nat.factorial (n - 2) : ℝ) * |g2 γ m (n - 1 - r)| ≤ (5 / 2 : ℝ) * (n : ℝ) ^ (r + 1) := by
    intro r hr1 hrn
    unfold g2
    have hc : (Nat.factorial (n - 2) : ℝ) * ((1 / 2 : ℝ) * c2 m (n - 1 - r)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (r + 1) := by
      by_cases hk2 : 2 ≤ n - 1 - r
      · have hf_le := fact_le_pow_mul_fact (show n - 1 - r - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - r - 2) = r + 1 by omega] at hf_le
        have hc2_nn : 0 ≤ c2 m (n - 1 - r) := by unfold c2; split_ifs <;> positivity
        calc _ ≤ ((n : ℝ) ^ (r + 1) * (Nat.factorial (n - 1 - r - 2) : ℝ)) * ((1 / 2 : ℝ) * c2 m (n - 1 - r)) :=
              mul_le_mul_of_nonneg_right hf_le (by positivity)
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (r + 1) * ((Nat.factorial (n - 1 - r - 2) : ℝ) * c2 m (n - 1 - r)) := by ring
          _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (r + 1) * 1 := mul_le_mul_of_nonneg_left (hc2_bd _) (by positivity)
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (r + 1) := mul_one _
      · unfold c2; simp only [hk2, ↓reduceIte, mul_zero]; positivity
    have ht : (Nat.factorial (n - 2) : ℝ) * (γ * |t2 m (n - 1 - r)|) ≤ 2 * (n : ℝ) ^ (r + 1) := by
      by_cases hk1 : 1 ≤ n - 1 - r
      · have hf_le := fact_le_pow_mul_fact (show n - 1 - r - 1 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - r - 1) = r by omega] at hf_le
        calc _ ≤ ((n : ℝ) ^ r * (Nat.factorial (n - 1 - r - 1) : ℝ)) * ((2 * (n : ℝ)) * |t2 m (n - 1 - r)|) :=
              mul_le_mul hf_le (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)) (by positivity) (by positivity)
          _ = 2 * (n : ℝ) ^ (r + 1) * ((Nat.factorial (n - 1 - r - 1) : ℝ) * |t2 m (n - 1 - r)|) := by
              rw [pow_succ]; ring
          _ ≤ 2 * (n : ℝ) ^ (r + 1) * 1 := mul_le_mul_of_nonneg_left (ht2_bd _ (by omega)) (by positivity)
          _ = 2 * (n : ℝ) ^ (r + 1) := mul_one _
      · have hz : n - 1 - r = 0 := by omega
        rw [hz]; unfold t2; simp
    have htri := abs_add_le (-(1 / 2 : ℝ) * c2 m (n - 1 - r)) (γ * t2 m (n - 1 - r))
    have hc2_nn : 0 ≤ c2 m (n - 1 - r) := by unfold c2; split_ifs <;> positivity
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hc2_nn,
      abs_mul, abs_of_pos hγ_pos] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
    linarith
  -- Bound Sum 1 of Phi2_delta ≤ 27 / 100
  have hS1 : (Nat.factorial (n - 2) : ℝ) *
      |∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) *
        (x ^ r - 1 / (m : ℝ) ^ r)| ≤ 27 / 100 := by
    have hdrop0 :
        ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) *
            (x ^ r - 1 / (m : ℝ) ^ r) =
          ∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * g2 γ m (n - 1 - (t + 1)) *
            (x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1)) := by
      conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, div_one, sub_self, mul_zero, add_zero]
    rw [hdrop0]
    have hterm : ∀ t ∈ Finset.range (n - 1),
        (Nat.factorial (n - 2) : ℝ) *
          |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * g2 γ m (n - 1 - (t + 1)) *
            (x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1))| ≤
          (1 / 8 : ℝ) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) := by
      intro t ht
      have htn : t < n - 1 := Finset.mem_range.mp ht
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
      have hg := hg2_bd (t + 1) (by omega) (by omega)
      have hp := abs_pow_sub_inv_pow_le hx0 hxA hm_pos hinv_le (t + 1)
      calc (Nat.factorial (n - 2) : ℝ) *
              (((t + 2 : ℕ) : ℝ) * |g2 γ m (n - 1 - (t + 1))| * |x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1)|)
          = ((t + 2 : ℕ) : ℝ) * ((Nat.factorial (n - 2) : ℝ) * |g2 γ m (n - 1 - (t + 1))|) *
              |x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1)| := by ring
        _ ≤ ((t + 2 : ℕ) : ℝ) * ((5 / 2 : ℝ) * (n : ℝ) ^ (t + 2)) * A ^ (t + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hp (abs_nonneg _) (by positivity)
        _ = (5 / 2 : ℝ) * ((n : ℝ) ^ 2 * A) * ((t + 2 : ℕ) : ℝ) * ((n : ℝ) * A) ^ t := by
            rw [show t + 2 = 2 + t by omega, pow_add, pow_succ', mul_pow]; ring
        _ ≤ (1 / 8 : ℝ) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) := by
            rw [hα]
            have hpow := pow_le_pow_left₀ (by positivity) hnA t
            have h1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (5 / 2 : ℝ) * (1 / 20 : ℝ) * ((t + 2 : ℕ) : ℝ) by positivity)
            linarith
    have hgeom : ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t ≤ 21 / 10 := by
      have hexp : ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t =
          (∑ t ∈ Finset.range (n - 1), ((t : ℝ) + 1) * (1 / 40 : ℝ) ^ t) +
          ∑ t ∈ Finset.range (n - 1), (1 / 40 : ℝ) ^ t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
      rw [hexp]
      have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 1)
      have g1 := geom_sum1_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 1)
      norm_num at g0 g1; linarith
    calc _ ≤ (Nat.factorial (n - 2) : ℝ) * ∑ t ∈ Finset.range (n - 1),
            |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * g2 γ m (n - 1 - (t + 1)) *
              (x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ t ∈ Finset.range (n - 1), (Nat.factorial (n - 2) : ℝ) *
            |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * g2 γ m (n - 1 - (t + 1)) *
              (x ^ (t + 1) - 1 / (m : ℝ) ^ (t + 1))| := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range (n - 1), (1 / 8 : ℝ) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) :=
          Finset.sum_le_sum hterm
      _ = (1 / 8 : ℝ) * ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 8 : ℝ) * (21 / 10 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ ≤ 27 / 100 := by norm_num
  -- Bound Sum 2 of Phi2_delta ≤ 7 / 100
  have hS2 : (Nat.factorial (n - 2) : ℝ) * ((γ / 2) *
      |∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
        (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1))|) ≤ 7 / 100 := by
    have hterm : ∀ r ∈ Finset.range n,
        (Nat.factorial (n - 2) : ℝ) * (γ / 2) *
          |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
            (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1))| ≤
          (1 / 20 : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) := by
      intro r hr
      by_cases hk2 : 2 ≤ n - 1 - r
      · have hf_le := fact_le_pow_mul_fact (show n - 1 - r - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - r - 2) = r + 1 by omega] at hf_le
        have hc2_nn : 0 ≤ c2 m (n - 1 - r) := by unfold c2; split_ifs <;> positivity
        have hp := abs_pow_sub_inv_pow_le hx0 hxA hm_pos hinv_le (r + 1)
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg hc2_nn]
        calc (Nat.factorial (n - 2) : ℝ) * (γ / 2) *
                ((((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) * |x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1)|)
            ≤ ((n : ℝ) ^ (r + 1) * (Nat.factorial (n - 1 - r - 2) : ℝ)) * (n : ℝ) *
                ((((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) * A ^ (r + 1)) := by
              have h1 := mul_le_mul hf_le (show γ / 2 ≤ (n : ℝ) by linarith) (by positivity) (by positivity)
              have h2 : (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) * |x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1)| ≤
                  (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) * A ^ (r + 1) :=
                mul_le_mul_of_nonneg_left hp (by positivity)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((Nat.factorial (n - 1 - r - 2) : ℝ) * c2 m (n - 1 - r)) *
                (((n : ℝ) ^ 2 * A) * (((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) * A) ^ r)) := by
              rw [pow_succ', pow_succ', mul_pow]; push_cast; ring
          _ ≤ 1 * ((1 / 20 : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r)) := by
              rw [hα]
              have hpow := pow_le_pow_left₀ (by positivity) hnA r
              exact mul_le_mul (hc2_bd _) (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)) (by positivity) zero_le_one
          _ = (1 / 20 : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) := one_mul _
      · unfold c2; simp only [hk2, ↓reduceIte, mul_zero, zero_mul, abs_zero]; positivity
    have g2 := geom_sum2_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) n
    calc _ ≤ (Nat.factorial (n - 2) : ℝ) * (γ / 2) * ∑ r ∈ Finset.range n,
            |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
              (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1))| := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ r ∈ Finset.range n, (Nat.factorial (n - 2) : ℝ) * (γ / 2) *
            |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
              (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1))| := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.range n, (1 / 20 : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) :=
          Finset.sum_le_sum hterm
      _ = (1 / 20 : ℝ) * ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 20 : ℝ) * ((1 + 1 / 40 : ℝ) / (1 - 1 / 40 : ℝ) ^ 3) := mul_le_mul_of_nonneg_left g2 (by norm_num)
      _ ≤ 7 / 100 := by norm_num
  unfold Phi2_delta
  have htri := abs_add_le
    (-(∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * g2 γ m (n - 1 - r) * (x ^ r - 1 / (m : ℝ) ^ r)))
    ((γ / 2) * ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * c2 m (n - 1 - r) *
      (x ^ (r + 1) - 1 / (m : ℝ) ^ (r + 1)))
  rw [abs_neg, abs_mul, abs_of_pos (show 0 < γ / 2 by linarith)] at htri
  have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
  linarith

/-- Lemma 2.6(2) (Piece D) — `(n - 2)! * |Phi_rem n (gammaStar m n) p x| ≤ (50 / 100) * Delta2 p`. -/
private lemma Phi_rem_abs_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {x : ℝ} (hx0 : 0 ≤ x)
    (hxA : x ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    (Nat.factorial (n - 2) : ℝ) * |Phi_rem n (gammaStar m n) p x| ≤ (50 / 100 : ℝ) * Delta2 p := by
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let γ : ℝ := gammaStar m n
  have hm3 : 3 ≤ m := (hm_ge_n hn hm).2.1
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith
  obtain ⟨hγ_pos, hγ_le⟩ := gammaStar_bounds hn hm
  -- Split Phi_rem into 4 pieces: (1) n*Rg(n) - Rg(n-1), (2) -(n(n-1)/(m-1))*Rg(n), (3) r ≥ 1 sum, (4) γ*Re sum
  have hsplit :
      Phi_rem n γ p x =
        (((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))) -
        (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * Rg γ p n -
        (∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)) -
        γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)) := by
    unfold Phi_rem
    have hsum1 :
        ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * Rg γ p (n - 1 - r) * x ^ r =
          (∑ t ∈ Finset.range (n - 1),
            (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)) +
          Rg γ p (n - 1) := by
      conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.cast_one, Nat.sub_zero, mul_one, zero_add]
    have hrho : rhoN2 m n = (n : ℝ) - ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) := by
      unfold rhoN2; field_simp [ne_of_gt hm1_pos]; ring
    rw [hsum1, hrho]
    unfold Rg; ring
  -- Part 1: (n - 2)! * |(n*Re n - Re(n-1)) + γ*(n*RT n - RT(n-1))| ≤ (47 / 100) * Δ
  have hP1 : (Nat.factorial (n - 2) : ℝ) *
      |((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))| ≤ (47 / 100 : ℝ) * Delta2 p := by
    have hRe := abs_nRe_sub_Re_le hn hm p hp hp_sum hp_max (k := n) (by omega) (le_refl n)
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at hRe
    have hRT := abs_nRT_sub_RT_le hn hm p hp hp_sum hp_max
    have hγRT : (Nat.factorial (n - 2) : ℝ) * (γ * |(n : ℝ) * RT p n - RT p (n - 1)|) ≤ (31 / 100 : ℝ) * Delta2 p := by
      calc (Nat.factorial (n - 2) : ℝ) * (γ * |(n : ℝ) * RT p n - RT p (n - 1)|)
          ≤ (Nat.factorial (n - 2) : ℝ) * ((2 * (n : ℝ)) * |(n : ℝ) * RT p n - RT p (n - 1)|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)) (by positivity)
        _ = 2 * (n : ℝ) * (Nat.factorial (n - 2) : ℝ) * |(n : ℝ) * RT p n - RT p (n - 1)| := by ring
        _ ≤ (31 / 100 : ℝ) * Delta2 p := hRT
    have htri := abs_add_le ((n : ℝ) * Re p n - Re p (n - 1)) (γ * ((n : ℝ) * RT p n - RT p (n - 1)))
    rw [abs_mul, abs_of_pos hγ_pos] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
    linarith
  -- Part 2: (n - 2)! * (n*(n-1)/(m-1)) * |Rg γ p n| ≤ (1 / 1000) * Δ
  have hP2 : (Nat.factorial (n - 2) : ℝ) * ((((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * |Rg γ p n|) ≤
      (1 / 1000 : ℝ) * Delta2 p := by
    have hRe := abs_Re_le hn hm p hp hp_sum hp_max (k := n) (le_refl n)
    have hRT := abs_RT_le hn hm p hp hp_sum hp_max (k := n) (by omega) (le_refl n)
    have hfac : (Nat.factorial (n - 1) : ℝ) = ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega)]; simp]
    have hγRT : (Nat.factorial (n - 2) : ℝ) * (γ * |RT p n|) ≤ (28 / 100 : ℝ) * Delta2 p := by
      have hratio : 2 * (n : ℝ) ≤ 4 * ((n : ℝ) - 1) := by linarith
      have h1 : (Nat.factorial (n - 2) : ℝ) * (γ * |RT p n|) ≤
          (2 * (n : ℝ)) * ((Nat.factorial (n - 2) : ℝ) * |RT p n|) := by
        have := mul_le_mul_of_nonneg_right hγ_le (show 0 ≤ (Nat.factorial (n - 2) : ℝ) * |RT p n| by positivity)
        linarith
      have h2 : (2 * (n : ℝ)) * ((Nat.factorial (n - 2) : ℝ) * |RT p n|) ≤
          4 * ((Nat.factorial (n - 1) : ℝ) * |RT p n|) := by
        rw [hfac]
        have := mul_le_mul_of_nonneg_right hratio (show 0 ≤ (Nat.factorial (n - 2) : ℝ) * |RT p n| by positivity)
        linarith
      linarith
    have hRg : (Nat.factorial (n - 2) : ℝ) * |Rg γ p n| ≤ (32 / 100 : ℝ) * Delta2 p := by
      unfold Rg
      have htri := abs_add_le (Re p n) (γ * RT p n)
      rw [abs_mul, abs_of_pos hγ_pos] at htri
      have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
      linarith
    have hcoef : ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) ≤ 1 / 1600 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
    calc (Nat.factorial (n - 2) : ℝ) * ((((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * |Rg γ p n|)
        = (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * ((Nat.factorial (n - 2) : ℝ) * |Rg γ p n|) := by ring
      _ ≤ (1 / 1600 : ℝ) * ((32 / 100 : ℝ) * Delta2 p) :=
          mul_le_mul hcoef hRg (by positivity) (by norm_num)
      _ ≤ (1 / 1000 : ℝ) * Delta2 p := by linarith
  -- Part 3: (n - 2)! * |∑_{t} (-1)^(t+1) * (t+2) * Rg(n-2-t) * x^(t+1)| ≤ (20 / 1000) * Δ
  have hP3 : (Nat.factorial (n - 2) : ℝ) *
      |∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) *
        x ^ (t + 1)| ≤ (20 / 1000 : ℝ) * Delta2 p := by
    have hterm : ∀ t ∈ Finset.range (n - 1),
        (Nat.factorial (n - 2) : ℝ) *
          |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)| ≤
          ((9 / 1000 : ℝ) * Delta2 p) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) := by
      intro t ht
      have htn : t < n - 1 := Finset.mem_range.mp ht
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hx0 _)]
      have hRe_bd : (Nat.factorial (n - 2) : ℝ) * |Re p (n - 1 - (t + 1))| ≤
          (4 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p := by
        by_cases hs : 3 ≤ n - 1 - (t + 1)
        · have hf_le := fact_le_pow_mul_fact (show n - 1 - (t + 1) - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
          rw [show n - 2 - (n - 1 - (t + 1) - 2) = t + 2 by omega] at hf_le
          have hRe := abs_Re_le hn hm p hp hp_sum hp_max (k := n - 1 - (t + 1)) (by omega)
          calc _ ≤ ((n : ℝ) ^ (t + 2) * (Nat.factorial (n - 1 - (t + 1) - 2) : ℝ)) * |Re p (n - 1 - (t + 1))| :=
                mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
            _ = (n : ℝ) ^ (t + 2) * ((Nat.factorial (n - 1 - (t + 1) - 2) : ℝ) * |Re p (n - 1 - (t + 1))|) := by ring
            _ ≤ (n : ℝ) ^ (t + 2) * ((4 / 100 : ℝ) * Delta2 p) := mul_le_mul_of_nonneg_left hRe (by positivity)
            _ = (4 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p := by ring
        · have hz : Re p (n - 1 - (t + 1)) = 0 := by
            rw [Re_eq_sum hm1 p hp_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          rw [hz, abs_zero, mul_zero]; positivity
      have hRT_bd : (Nat.factorial (n - 2) : ℝ) * (γ * |RT p (n - 1 - (t + 1))|) ≤
          (14 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p := by
        by_cases hs : 1 ≤ n - 1 - (t + 1)
        · have hf_le := fact_le_pow_mul_fact (show n - 1 - (t + 1) - 1 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
          rw [show n - 2 - (n - 1 - (t + 1) - 1) = t + 1 by omega] at hf_le
          have hRT := abs_RT_le hn hm p hp hp_sum hp_max (k := n - 1 - (t + 1)) hs (by omega)
          calc _ ≤ ((n : ℝ) ^ (t + 1) * (Nat.factorial (n - 1 - (t + 1) - 1) : ℝ)) *
                  ((2 * (n : ℝ)) * |RT p (n - 1 - (t + 1))|) :=
                mul_le_mul hf_le (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)) (by positivity) (by positivity)
            _ = 2 * (n : ℝ) ^ (t + 2) * ((Nat.factorial (n - 1 - (t + 1) - 1) : ℝ) * |RT p (n - 1 - (t + 1))|) := by
                rw [pow_succ]; ring
            _ ≤ 2 * (n : ℝ) ^ (t + 2) * ((7 / 100 : ℝ) * Delta2 p) := mul_le_mul_of_nonneg_left hRT (by positivity)
            _ = (14 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p := by ring
        · have hz : n - 1 - (t + 1) = 0 := by omega
          rw [hz, RT_eq_sum hm3 p hp_sum 0]; simp; positivity
      have hRg_bd : (Nat.factorial (n - 2) : ℝ) * |Rg γ p (n - 1 - (t + 1))| ≤
          (18 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p := by
        unfold Rg
        have htri := abs_add_le (Re p (n - 1 - (t + 1))) (γ * RT p (n - 1 - (t + 1)))
        rw [abs_mul, abs_of_pos hγ_pos] at htri
        have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
        linarith
      have hxp : x ^ (t + 1) ≤ A ^ (t + 1) := pow_le_pow_left₀ hx0 hxA _
      calc (Nat.factorial (n - 2) : ℝ) * (((t + 2 : ℕ) : ℝ) * |Rg γ p (n - 1 - (t + 1))| * x ^ (t + 1))
          = ((t + 2 : ℕ) : ℝ) * ((Nat.factorial (n - 2) : ℝ) * |Rg γ p (n - 1 - (t + 1))|) * x ^ (t + 1) := by ring
        _ ≤ ((t + 2 : ℕ) : ℝ) * ((18 / 100 : ℝ) * (n : ℝ) ^ (t + 2) * Delta2 p) * A ^ (t + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRg_bd (by positivity)) hxp (pow_nonneg hx0 _) (by positivity)
        _ = (18 / 100 : ℝ) * ((n : ℝ) ^ 2 * A) * Delta2 p * (((t + 2 : ℕ) : ℝ) * ((n : ℝ) * A) ^ t) := by
            rw [show t + 2 = 2 + t by omega, pow_add, pow_succ', mul_pow]; ring
        _ ≤ ((9 / 1000 : ℝ) * Delta2 p) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) := by
            rw [hα]
            have hpow := pow_le_pow_left₀ (by positivity) hnA t
            have h1 := mul_le_mul_of_nonneg_left hpow
              (show 0 ≤ (18 / 100 : ℝ) * (1 / 20 : ℝ) * Delta2 p * ((t + 2 : ℕ) : ℝ) by positivity)
            linarith
    have hgeom : ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t ≤ 21 / 10 := by
      have hexp : ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t =
          (∑ t ∈ Finset.range (n - 1), ((t : ℝ) + 1) * (1 / 40 : ℝ) ^ t) +
          ∑ t ∈ Finset.range (n - 1), (1 / 40 : ℝ) ^ t := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
      rw [hexp]
      have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 1)
      have g1 := geom_sum1_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 1)
      norm_num at g0 g1; linarith
    calc _ ≤ (Nat.factorial (n - 2) : ℝ) * ∑ t ∈ Finset.range (n - 1),
            |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ t ∈ Finset.range (n - 1), (Nat.factorial (n - 2) : ℝ) *
            |(-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)| := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range (n - 1), ((9 / 1000 : ℝ) * Delta2 p) * (((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) :=
          Finset.sum_le_sum hterm
      _ = ((9 / 1000 : ℝ) * Delta2 p) * ∑ t ∈ Finset.range (n - 1), ((t + 2 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((9 / 1000 : ℝ) * Delta2 p) * (21 / 10 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (20 / 1000 : ℝ) * Delta2 p := by linarith
  -- Part 4: (n - 2)! * γ * |∑_{r} (-1)^r * (r+1)^2 * Re(n-1-r) * x^(r+1)| ≤ (6 / 1000) * Δ
  have hP4 : (Nat.factorial (n - 2) : ℝ) * (γ *
      |∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)|) ≤
      (6 / 1000 : ℝ) * Delta2 p := by
    have hterm : ∀ r ∈ Finset.range n,
        (Nat.factorial (n - 2) : ℝ) * γ *
          |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)| ≤
          ((4 / 1000 : ℝ) * Delta2 p) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) := by
      intro r hr
      by_cases hs : 3 ≤ n - 1 - r
      · have hf_le := fact_le_pow_mul_fact (show n - 1 - r - 2 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
        rw [show n - 2 - (n - 1 - r - 2) = r + 1 by omega] at hf_le
        have hRe := abs_Re_le hn hm p hp hp_sum hp_max (k := n - 1 - r) (by omega)
        have hxp : x ^ (r + 1) ≤ A ^ (r + 1) := pow_le_pow_left₀ hx0 hxA _
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hx0 _)]
        calc (Nat.factorial (n - 2) : ℝ) * γ * ((((r + 1) ^ 2 : ℕ) : ℝ) * |Re p (n - 1 - r)| * x ^ (r + 1))
            ≤ ((n : ℝ) ^ (r + 1) * (Nat.factorial (n - 1 - r - 2) : ℝ)) * (2 * (n : ℝ)) *
                ((((r + 1) ^ 2 : ℕ) : ℝ) * |Re p (n - 1 - r)| * A ^ (r + 1)) :=
              mul_le_mul (mul_le_mul hf_le hγ_le (le_of_lt hγ_pos) (by positivity))
                (mul_le_mul_of_nonneg_left hxp (by positivity)) (by positivity) (by positivity)
          _ = 2 * ((n : ℝ) ^ 2 * A) * (((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) * A) ^ r) *
                ((Nat.factorial (n - 1 - r - 2) : ℝ) * |Re p (n - 1 - r)|) := by
              rw [pow_succ', pow_succ', mul_pow]; push_cast; ring
          _ ≤ 2 * (1 / 20 : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) * ((4 / 100 : ℝ) * Delta2 p) := by
              rw [hα]
              have hpow := pow_le_pow_left₀ (by positivity) hnA r
              exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
                (by norm_num)) hRe (by positivity) (by positivity)
          _ = ((4 / 1000 : ℝ) * Delta2 p) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) := by ring
      · have hz : Re p (n - 1 - r) = 0 := by
          rw [Re_eq_sum hm1 p hp_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        rw [hz, mul_zero, zero_mul, abs_zero, mul_zero]; positivity
    have g2 := geom_sum2_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) n
    calc _ ≤ (Nat.factorial (n - 2) : ℝ) * γ * ∑ r ∈ Finset.range n,
            |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)| := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ r ∈ Finset.range n, (Nat.factorial (n - 2) : ℝ) * γ *
            |(-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)| := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.range n, ((4 / 1000 : ℝ) * Delta2 p) * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r) :=
          Finset.sum_le_sum hterm
      _ = ((4 / 1000 : ℝ) * Delta2 p) * ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 40 : ℝ) ^ r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 / 1000 : ℝ) * Delta2 p) * ((1 + 1 / 40 : ℝ) / (1 - 1 / 40 : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left g2 (by positivity)
      _ ≤ (6 / 1000 : ℝ) * Delta2 p := by linarith
  -- Combine Parts 1–4
  rw [hsplit]
  have h1 := abs_sub
    ((((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))) -
      (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * Rg γ p n -
      (∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)))
    (γ * ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1))
  have h2 := abs_sub
    ((((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))) -
      (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * Rg γ p n)
    (∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1))
  have h3 := abs_sub
    (((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1)))
    ((((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * Rg γ p n)
  rw [abs_mul, abs_of_pos hγ_pos] at h1
  have hcoef_nn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  rw [abs_mul, abs_of_nonneg hcoef_nn] at h3
  have htot :
      |(((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))) -
        (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * Rg γ p n -
        (∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)) -
        γ * (∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1))| ≤
      |((n : ℝ) * Re p n - Re p (n - 1)) + γ * ((n : ℝ) * RT p n - RT p (n - 1))| +
      (((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) * |Rg γ p n| +
      |∑ t ∈ Finset.range (n - 1), (-1 : ℝ) ^ (t + 1) * ((t + 2 : ℕ) : ℝ) * Rg γ p (n - 1 - (t + 1)) * x ^ (t + 1)| +
      γ * |∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * Re p (n - 1 - r) * x ^ (r + 1)| := by linarith
  have hmul := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) by positivity)
  linarith

/-- Centered Cauchy–Schwarz for `normSq (vecPow p y r)` (`r ≥ 2`, zero `Real.sqrt`!). -/
private lemma normSq_vecPow_le {m d : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (A : ℝ) (hA_nn : 0 ≤ A) (hp : ∀ i, 0 ≤ p i) (hpA : ∀ i, p i ≤ A) (hinv : 1 / (m : ℝ) ≤ A)
    (hcenter : ∀ c, vecPow p y 1 c = 0) {r : ℕ} (hr : 2 ≤ r) :
    normSq (vecPow p y r) ≤ ((r - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * r - 3) * Delta2 p *
      (∑ i : Fin m, p i * normSq (y i)) := by
  let w : Fin m → ℝ := fun i => (p i) ^ (r - 1) - (1 / (m : ℝ)) ^ (r - 1)
  have hrew : ∀ c : Fin d, vecPow p y r c = ∑ i : Fin m, p i * w i * y i c := by
    intro c
    have hc := hcenter c
    unfold vecPow at hc ⊢
    have hsub : ∑ i : Fin m, p i * w i * y i c =
        (∑ i : Fin m, (p i) ^ r * y i c) - (1 / (m : ℝ)) ^ (r - 1) * (∑ i : Fin m, (p i) ^ 1 * y i c) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [w]
      rw [pow_one, show (p i) ^ r = p i * (p i) ^ (r - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]]
      ring
    rw [hsub, hc, mul_zero, sub_zero]
  -- Coordinatewise weighted Cauchy–Schwarz: (∑ p_i w_i y_i c)^2 ≤ (∑ p_i w_i^2) * (∑ p_i (y_i c)^2)
  have hcs_coord : ∀ c : Fin d,
      (∑ i : Fin m, p i * w i * y i c) ^ 2 ≤
        (∑ i : Fin m, p i * (w i) ^ 2) * (∑ i : Fin m, p i * (y i c) ^ 2) := by
    intro c
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, p i * p j * (w i * y j c - w j * y i c) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
        have := hp i; have := hp j; positivity))
    have hexp :
        ∑ i : Fin m, ∑ j : Fin m, p i * p j * (w i * y j c - w j * y i c) ^ 2 =
          2 * ((∑ i : Fin m, p i * (w i) ^ 2) * (∑ i : Fin m, p i * (y i c) ^ 2) -
            (∑ i : Fin m, p i * w i * y i c) ^ 2) := by
      have hterm : ∀ i j : Fin m, p i * p j * (w i * y j c - w j * y i c) ^ 2 =
          (p i * (w i) ^ 2) * (p j * (y j c) ^ 2) + (p i * (y i c) ^ 2) * (p j * (w j) ^ 2) -
            2 * ((p i * w i * y i c) * (p j * w j * y j c)) := fun i j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  -- Bound ∑ p_i * (w i)^2 ≤ (r - 1)^2 * A^(2r - 3) * Delta2 p
  have hw_le : ∀ i : Fin m, |w i| ≤ ((r - 1 : ℕ) : ℝ) * A ^ (r - 2) * |deltaVec p i| := by
    intro i
    dsimp only [w]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hgeom_id : (p i) ^ (r - 1) - (1 / (m : ℝ)) ^ (r - 1) =
        deltaVec p i * ∑ j ∈ Finset.range (r - 1), (p i) ^ j * (1 / (m : ℝ)) ^ (r - 2 - j) := by
      have hpow_sub : ∀ (a b : ℝ) (k : ℕ), 1 ≤ k →
          a ^ k - b ^ k = (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
        intro a b k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero => simp
          | succ k' =>
            have h1 := ihk (by omega)
            rw [Finset.sum_range_succ, mul_add]
            have h2 : ∑ j ∈ Finset.range (k' + 1), a ^ j * b ^ (k' + 1 + 1 - 1 - j) =
                b * ∑ j ∈ Finset.range (k' + 1), a ^ j * b ^ (k' + 1 - 1 - j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have : j ≤ k' := by have := Finset.mem_range.mp hj; omega
              rw [show k' + 1 + 1 - 1 - j = (k' + 1 - 1 - j) + 1 by omega, pow_succ]; ring
            rw [h2, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← h1]
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]; ring
      unfold deltaVec
      simpa [show r - 1 - 1 = r - 2 by omega] using hpow_sub (p i) (1 / (m : ℝ)) (r - 1) (by omega)
    rw [hgeom_id, abs_mul]
    have hsum_le : |∑ j ∈ Finset.range (r - 1), (p i) ^ j * (1 / (m : ℝ)) ^ (r - 2 - j)| ≤
        ((r - 1 : ℕ) : ℝ) * A ^ (r - 2) := by
      rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => by have := hp i; positivity))]
      calc _ ≤ ∑ _j ∈ Finset.range (r - 1), A ^ (r - 2) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjr : j ≤ r - 2 := by have := Finset.mem_range.mp hj; omega
            calc (p i) ^ j * (1 / (m : ℝ)) ^ (r - 2 - j)
                ≤ A ^ j * A ^ (r - 2 - j) :=
                  mul_le_mul (pow_le_pow_left₀ (hp i) (hpA i) j)
                    (pow_le_pow_left₀ (by positivity) hinv _) (by positivity) (by positivity)
              _ = A ^ (r - 2) := by rw [← pow_add, show j + (r - 2 - j) = r - 2 by omega]
        _ = ((r - 1 : ℕ) : ℝ) * A ^ (r - 2) := by simp
    calc |deltaVec p i| * |∑ j ∈ Finset.range (r - 1), (p i) ^ j * (1 / (m : ℝ)) ^ (r - 2 - j)|
        ≤ |deltaVec p i| * (((r - 1 : ℕ) : ℝ) * A ^ (r - 2)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = ((r - 1 : ℕ) : ℝ) * A ^ (r - 2) * |deltaVec p i| := by ring
  have hsum_w : ∑ i : Fin m, p i * (w i) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * r - 3) * Delta2 p := by
    unfold Delta2 powSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsq : (w i) ^ 2 ≤ (((r - 1 : ℕ) : ℝ) * A ^ (r - 2)) ^ 2 * (deltaVec p i) ^ 2 := by
      have h1 := hw_le i
      rw [← sq_abs (w i), ← sq_abs (deltaVec p i), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc p i * (w i) ^ 2
        ≤ A * ((((r - 1 : ℕ) : ℝ) * A ^ (r - 2)) ^ 2 * (deltaVec p i) ^ 2) :=
          mul_le_mul (hpA i) hsq (sq_nonneg _) hA_nn
      _ = ((r - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * r - 3) * (deltaVec p i) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have hexp : 1 + (r - 2) * 2 = 2 * r - 3 := by omega
          have hA_pow : A * A ^ ((r - 2) * 2) = A ^ (2 * r - 3) := by
            rw [← pow_succ', show (r - 2) * 2 + 1 = 2 * r - 3 by omega]
          calc A * (((r - 1 : ℕ) : ℝ) ^ 2 * A ^ ((r - 2) * 2) * (deltaVec p i) ^ 2)
              = ((r - 1 : ℕ) : ℝ) ^ 2 * (A * A ^ ((r - 2) * 2)) * (deltaVec p i) ^ 2 := by ring
            _ = ((r - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * r - 3) * (deltaVec p i) ^ 2 := by rw [hA_pow]
  -- Sum hcs_coord over c : Fin d
  unfold normSq
  simp_rw [hrew]
  calc ∑ c : Fin d, (∑ i : Fin m, p i * w i * y i c) ^ 2
      ≤ ∑ c : Fin d, (∑ i : Fin m, p i * (w i) ^ 2) * (∑ i : Fin m, p i * (y i c) ^ 2) :=
        Finset.sum_le_sum (fun c _ => hcs_coord c)
    _ = (∑ i : Fin m, p i * (w i) ^ 2) * (∑ c : Fin d, ∑ i : Fin m, p i * (y i c) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin m, p i * (w i) ^ 2) * (∑ i : Fin m, p i * ∑ c : Fin d, (y i c) ^ 2) := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ (((r - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * r - 3) * Delta2 p) * (∑ i : Fin m, p i * ∑ c : Fin d, (y i c) ^ 2) :=
        mul_le_mul_of_nonneg_right hsum_w (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i)
          (Finset.sum_nonneg (fun c _ => sq_nonneg _))))

/-- Zero-sqrt Cauchy–Schwarz on `|innerProd (vecPow p y a) (vecPow p y b)|`. -/
private lemma abs_innerProd_vecPow_le {m d : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (A : ℝ) (hA_nn : 0 ≤ A) (hp : ∀ i, 0 ≤ p i) (hpA : ∀ i, p i ≤ A) (hinv : 1 / (m : ℝ) ≤ A)
    (hcenter : ∀ c, vecPow p y 1 c = 0) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    |innerProd (vecPow p y a) (vecPow p y b)| ≤
      ((a - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * A ^ (a + b - 3) * Delta2 p *
        (∑ i : Fin m, p i * normSq (y i)) := by
  let u := vecPow p y a
  let v := vecPow p y b
  let V := ∑ i : Fin m, p i * normSq (y i)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hcs : (innerProd u v) ^ 2 ≤ normSq u * normSq v := by
    have hnn : 0 ≤ ∑ c : Fin d, ∑ c' : Fin d, (u c * v c' - u c' * v c) ^ 2 :=
      Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun c' _ => sq_nonneg _))
    have hexp : ∑ c : Fin d, ∑ c' : Fin d, (u c * v c' - u c' * v c) ^ 2 =
        2 * (normSq u * normSq v - (innerProd u v) ^ 2) := by
      unfold normSq innerProd
      have hterm : ∀ c c' : Fin d, (u c * v c' - u c' * v c) ^ 2 =
          (u c) ^ 2 * (v c') ^ 2 + (v c) ^ 2 * (u c') ^ 2 - 2 * ((u c * v c) * (u c' * v c')) := fun c c' => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hu := normSq_vecPow_le hm p y A hA_nn hp hpA hinv hcenter ha
  have hv := normSq_vecPow_le hm p y A hA_nn hp hpA hinv hcenter hb
  let B : ℝ := ((a - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * A ^ (a + b - 3) * Delta2 p * V
  have hB_nn : 0 ≤ B := by dsimp only [B]; have := Delta2_nonneg p; positivity
  have hsq : (innerProd u v) ^ 2 ≤ B ^ 2 := by
    have hnorm_nn : 0 ≤ normSq u := Finset.sum_nonneg (fun c _ => sq_nonneg _)
    have hnorm_nn2 : 0 ≤ normSq v := Finset.sum_nonneg (fun c _ => sq_nonneg _)
    calc (innerProd u v) ^ 2 ≤ normSq u * normSq v := hcs
      _ ≤ (((a - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * a - 3) * Delta2 p * V) *
            (((b - 1 : ℕ) : ℝ) ^ 2 * A ^ (2 * b - 3) * Delta2 p * V) :=
          mul_le_mul hu hv hnorm_nn2 (by have := Delta2_nonneg p; positivity)
      _ = B ^ 2 := by
          dsimp only [B]
          have hexp : (2 * a - 3) + (2 * b - 3) = (a + b - 3) * 2 := by omega
          have hAp : A ^ (2 * a - 3) * A ^ (2 * b - 3) = (A ^ (a + b - 3)) ^ 2 := by
            rw [← pow_add, hexp, pow_mul]
          calc _ = ((a - 1 : ℕ) : ℝ) ^ 2 * ((b - 1 : ℕ) : ℝ) ^ 2 *
                (A ^ (2 * a - 3) * A ^ (2 * b - 3)) * (Delta2 p) ^ 2 * V ^ 2 := by ring
            _ = _ := by rw [hAp]; ring
  nlinarith [sq_abs (innerProd u v), abs_nonneg (innerProd u v)]

/-- Helper: `k! * gsym (gammaStar m n) p k ≤ 11 / 10` for all `k ≤ n`. -/
private lemma gsym_fact_le {m n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) {k : ℕ} (hk : k ≤ n) :
    (Nat.factorial k : ℝ) * gsym (gammaStar m n) p k ≤ 11 / 10 := by
  let γ : ℝ := gammaStar m n
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  obtain ⟨_, hγ_le⟩ := gammaStar_bounds hn hm
  have hT_le : Tsym p k ≤ (k : ℝ) * A * esym p k := by
    unfold Tsym TsymOn esym esymOn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsum_le : ∑ a ∈ S, p a ≤ (k : ℝ) * A := by
      calc ∑ a ∈ S, p a ≤ ∑ _a ∈ S, A := Finset.sum_le_sum (fun a _ => hp_max a)
        _ = (k : ℝ) * A := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsum_le (Finset.prod_nonneg (fun i _ => hp i))
  have he_nn : 0 ≤ esym p k := esymOn_nonneg Finset.univ p hp k
  have hg_le : gsym γ p k ≤ (11 / 10 : ℝ) * esym p k := by
    unfold gsym
    have h1 : γ * Tsym p k ≤ (2 * (n : ℝ)) * ((k : ℝ) * A * esym p k) :=
      mul_le_mul hγ_le hT_le (Tsym_nonneg p hp k) (by positivity)
    have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have h2 : 2 * (n : ℝ) * (k : ℝ) * A ≤ 1 / 10 := by
      calc 2 * (n : ℝ) * (k : ℝ) * A ≤ 2 * (n : ℝ) * (n : ℝ) * A := by
            have := mul_le_mul_of_nonneg_left hkR (show 0 ≤ 2 * (n : ℝ) by positivity)
            have := mul_le_mul_of_nonneg_right this (le_of_lt hA_pos); linarith
        _ = 2 * ((n : ℝ) ^ 2 * A) := by ring
        _ = 1 / 10 := by rw [hα]; ring
    have h3 := mul_le_mul_of_nonneg_right h2 he_nn
    linarith
  calc (Nat.factorial k : ℝ) * gsym γ p k
      ≤ (Nat.factorial k : ℝ) * ((11 / 10 : ℝ) * esym p k) := mul_le_mul_of_nonneg_left hg_le (by positivity)
    _ = (11 / 10 : ℝ) * ((Nat.factorial k : ℝ) * esym p k) := by ring
    _ ≤ (11 / 10 : ℝ) * 1 := mul_le_mul_of_nonneg_left (fact_mul_esym_le_one p hp hp_sum k) (by norm_num)
    _ = 11 / 10 := mul_one _

/-- Helper for `cross_term_le`: Remaining Sum 1 (`s ≥ 5`) is `≤ (10 / 1000) * Delta2 p * V`. -/
private lemma cross_term_rem1 {m d n : ℕ} (hn4 : 4 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2))
    (hcenter : ∀ c, vecPow p y 1 c = 0) :
    (Nat.factorial (n - 2) : ℝ) *
      ∑ s ∈ Finset.Icc 5 n, ∑ a ∈ Finset.Icc 2 (s - 2),
        (-1 : ℝ) ^ s * gsym (gammaStar m n) p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a)) ≤
      (10 / 1000 : ℝ) * Delta2 p * (∑ i : Fin m, p i * normSq (y i)) := by
  have hn : 2 ≤ n := by omega
  let γ : ℝ := gammaStar m n
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let V : ℝ := ∑ i : Fin m, p i * normSq (y i)
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hinv_le : 1 / (m : ℝ) ≤ A := by
    dsimp only [A]; rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith
  obtain ⟨hγ_pos, _⟩ := gammaStar_bounds hn hm
  rw [Finset.mul_sum]
  have hterm_s : ∀ s ∈ Finset.Icc 5 n,
      (Nat.factorial (n - 2) : ℝ) *
        (∑ a ∈ Finset.Icc 2 (s - 2),
          (-1 : ℝ) ^ s * gsym γ p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a))) ≤
        ((11 / 10 : ℝ) * (1 / 2000 : ℝ) * Delta2 p * V) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) := by
    intro s hs
    have hs5 : 5 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsn : s ≤ n := (Finset.mem_Icc.mp hs).2
    have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    have hf_le := fact_le_pow_mul_fact (show n - s ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
    rw [show n - 2 - (n - s) = s - 2 by omega] at hf_le
    have hgs_nn : 0 ≤ gsym γ p (n - s) := by
      unfold gsym
      have h1 : 0 ≤ esym p (n - s) := esymOn_nonneg Finset.univ p hp _
      have h2 : 0 ≤ Tsym p (n - s) := Tsym_nonneg p hp _
      positivity
    have hgs_bd : (Nat.factorial (n - 2) : ℝ) * gsym γ p (n - s) ≤ (11 / 10 : ℝ) * (n : ℝ) ^ (s - 2) := by
      calc _ ≤ ((n : ℝ) ^ (s - 2) * (Nat.factorial (n - s) : ℝ)) * gsym γ p (n - s) :=
            mul_le_mul_of_nonneg_right hf_le hgs_nn
        _ = (n : ℝ) ^ (s - 2) * ((Nat.factorial (n - s) : ℝ) * gsym γ p (n - s)) := by ring
        _ ≤ (n : ℝ) ^ (s - 2) * (11 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left (gsym_fact_le hn hm p hp hp_sum hp_max (by omega)) (by positivity)
        _ = (11 / 10 : ℝ) * (n : ℝ) ^ (s - 2) := by ring
    have hinner :
        ∑ a ∈ Finset.Icc 2 (s - 2),
            (-1 : ℝ) ^ s * gsym γ p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a)) ≤
          gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 3) * Delta2 p * V) := by
      have h1 : ∀ a ∈ Finset.Icc 2 (s - 2),
          (-1 : ℝ) ^ s * gsym γ p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a)) ≤
            gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 2 / 4) * A ^ (s - 3) * Delta2 p * V) := by
        intro a ha
        have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
        have has : a ≤ s - 2 := (Finset.mem_Icc.mp ha).2
        have hcs := abs_innerProd_vecPow_le hm1 p y A (le_of_lt hA_pos) hp hp_max hinv_le hcenter
          ha2 (show 2 ≤ s - a by omega)
        rw [show a + (s - a) - 3 = s - 3 by omega] at hcs
        have hamgm : ((a - 1 : ℕ) : ℝ) * ((s - a - 1 : ℕ) : ℝ) ≤ ((s - 2 : ℕ) : ℝ) ^ 2 / 4 := by
          have hsum : ((a - 1 : ℕ) : ℝ) + ((s - a - 1 : ℕ) : ℝ) = ((s - 2 : ℕ) : ℝ) := by
            have : (a - 1) + (s - a - 1) = s - 2 := by omega
            exact_mod_cast this
          nlinarith [sq_nonneg (((a - 1 : ℕ) : ℝ) - ((s - a - 1 : ℕ) : ℝ))]
        have hcs' : |innerProd (vecPow p y a) (vecPow p y (s - a))| ≤
            (((s - 2 : ℕ) : ℝ) ^ 2 / 4) * A ^ (s - 3) * Delta2 p * V := by
          have := mul_le_mul_of_nonneg_right hamgm (show 0 ≤ A ^ (s - 3) * Delta2 p * V by positivity)
          linarith
        have hle := le_abs_self ((-1 : ℝ) ^ s * gsym γ p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a)))
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hgs_nn] at hle
        exact le_trans hle (mul_le_mul_of_nonneg_left hcs' hgs_nn)
      calc _ ≤ ∑ _a ∈ Finset.Icc 2 (s - 2),
              gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 2 / 4) * A ^ (s - 3) * Delta2 p * V) :=
            Finset.sum_le_sum h1
        _ = (((Finset.Icc 2 (s - 2)).card : ℕ) : ℝ) *
              (gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 2 / 4) * A ^ (s - 3) * Delta2 p * V)) := by simp
        _ ≤ ((s - 2 : ℕ) : ℝ) *
              (gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 2 / 4) * A ^ (s - 3) * Delta2 p * V)) := by
            have hcard : (Finset.Icc 2 (s - 2)).card ≤ s - 2 := by
              rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 3) * Delta2 p * V) := by ring
    have hpow_comb : (n : ℝ) ^ (s - 2) * A ^ (s - 3) ≤ (1 / 2000 : ℝ) * (1 / 40 : ℝ) ^ (s - 5) := by
      have hrew : (n : ℝ) * ((n : ℝ) ^ (s - 2) * A ^ (s - 3)) =
          ((n : ℝ) ^ 2 * A) ^ 2 * ((n : ℝ) * A) ^ (s - 5) := by
        rw [mul_pow, ← pow_mul, mul_pow]
        have h1 : 1 + (s - 2) = 4 + (s - 5) := by omega
        have h2 : s - 3 = 2 + (s - 5) := by omega
        calc (n : ℝ) * ((n : ℝ) ^ (s - 2) * A ^ (s - 3))
            = (n : ℝ) ^ (1 + (s - 2)) * A ^ (s - 3) := by rw [pow_add, pow_one]; ring
          _ = (n : ℝ) ^ (4 + (s - 5)) * A ^ (2 + (s - 5)) := by rw [h1, h2]
          _ = _ := by rw [pow_add, pow_add]; ring
      have hle1 : (n : ℝ) * ((n : ℝ) ^ (s - 2) * A ^ (s - 3)) ≤ (1 / 400 : ℝ) * (1 / 40 : ℝ) ^ (s - 5) := by
        rw [hrew, hα]
        have hpow := pow_le_pow_left₀ (by positivity) hnA (s - 5)
        have h1 := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (1 / 20 : ℝ) ^ 2 by norm_num)
        norm_num at h1 ⊢; linarith
      have hge5 : 5 * ((n : ℝ) ^ (s - 2) * A ^ (s - 3)) ≤ (n : ℝ) * ((n : ℝ) ^ (s - 2) * A ^ (s - 3)) :=
        mul_le_mul_of_nonneg_right hn5R (by positivity)
      linarith
    calc (Nat.factorial (n - 2) : ℝ) * _
        ≤ (Nat.factorial (n - 2) : ℝ) * (gsym γ p (n - s) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 3) * Delta2 p * V)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((Nat.factorial (n - 2) : ℝ) * gsym γ p (n - s)) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 3) * Delta2 p * V) := by ring
      _ ≤ ((11 / 10 : ℝ) * (n : ℝ) ^ (s - 2)) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 3) * Delta2 p * V) :=
          mul_le_mul_of_nonneg_right hgs_bd (by positivity)
      _ = (11 / 10 : ℝ) * ((n : ℝ) ^ (s - 2) * A ^ (s - 3)) * Delta2 p * V * (((s - 2 : ℕ) : ℝ) ^ 3 / 4) := by ring
      _ ≤ (11 / 10 : ℝ) * ((1 / 2000 : ℝ) * (1 / 40 : ℝ) ^ (s - 5)) * Delta2 p * V * (((s - 2 : ℕ) : ℝ) ^ 3 / 4) := by
          have := mul_le_mul_of_nonneg_left hpow_comb (by norm_num : (0 : ℝ) ≤ 11 / 10)
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ Delta2 p * V * (((s - 2 : ℕ) : ℝ) ^ 3 / 4) by positivity)
          linarith
      _ = ((11 / 10 : ℝ) * (1 / 2000 : ℝ) * Delta2 p * V) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) := by ring
  have hgeom : ∑ s ∈ Finset.Icc 5 n, ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) ≤ 10 := by
    have hbij : ∑ s ∈ Finset.Icc 5 n, ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) =
        (1 / 4 : ℝ) * ∑ t ∈ Finset.range (n - 4), (((t + 3 : ℕ) : ℝ) ^ 3 * (1 / 40 : ℝ) ^ t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => s - 5)
        (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h => by have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
        (fun t ht => ⟨t + 5, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
        (fun s hs => by have := (Finset.mem_Icc.mp hs).1; rw [show s - 5 + 3 = s - 2 by omega]; ring)
    rw [hbij]
    have hexp : ∑ t ∈ Finset.range (n - 4), (((t + 3 : ℕ) : ℝ) ^ 3 * (1 / 40 : ℝ) ^ t) =
        (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) ^ 3 * (1 / 40 : ℝ) ^ t) +
        6 * (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) ^ 2 * (1 / 40 : ℝ) ^ t) +
        12 * (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) * (1 / 40 : ℝ) ^ t) +
        8 * (∑ t ∈ Finset.range (n - 4), (1 / 40 : ℝ) ^ t) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
    rw [hexp]
    have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 4)
    have g1 := geom_sum1_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 4)
    have g2 := geom_sum2_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 4)
    have g3 := geom_sum3_le (show (0 : ℝ) ≤ 1 / 40 by norm_num) (show (1 / 40 : ℝ) < 1 by norm_num) (n - 4)
    norm_num at g0 g1 g2 g3; linarith
  calc _ ≤ ∑ s ∈ Finset.Icc 5 n,
          ((11 / 10 : ℝ) * (1 / 2000 : ℝ) * Delta2 p * V) * ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) :=
        Finset.sum_le_sum hterm_s
    _ = ((11 / 10 : ℝ) * (1 / 2000 : ℝ) * Delta2 p * V) *
          ∑ s ∈ Finset.Icc 5 n, ((((s - 2 : ℕ) : ℝ) ^ 3 / 4) * (1 / 40 : ℝ) ^ (s - 5)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((11 / 10 : ℝ) * (1 / 2000 : ℝ) * Delta2 p * V) * 10 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (11 / 2000 : ℝ) * (Delta2 p * V) := by ring
    _ ≤ (10 / 1000 : ℝ) * (Delta2 p * V) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hΔ_nn hV_nn)
    _ = (10 / 1000 : ℝ) * Delta2 p * V := by ring

/-- Helper for `cross_term_le`: Remaining Sum 2 (`s ≥ 4`) is `≤ (20 / 1000) * Delta2 p * V`. -/
private lemma cross_term_rem2 {m d n : ℕ} (hn4 : 4 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2))
    (hcenter : ∀ c, vecPow p y 1 c = 0) :
    (Nat.factorial (n - 2) : ℝ) * (2 * gammaStar m n *
      ∑ s ∈ Finset.Icc 4 n, ∑ b ∈ Finset.Icc 1 (s - 2),
        (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1))) ≤
      (20 / 1000 : ℝ) * Delta2 p * (∑ i : Fin m, p i * normSq (y i)) := by
  have hn : 2 ≤ n := by omega
  let γ : ℝ := gammaStar m n
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let V : ℝ := ∑ i : Fin m, p i * normSq (y i)
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hinv_le : 1 / (m : ℝ) ≤ A := by
    dsimp only [A]; rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  have hnA : (n : ℝ) * A ≤ 1 / 40 := by
    have : 2 * ((n : ℝ) * A) ≤ (n : ℝ) * ((n : ℝ) * A) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    nlinarith
  obtain ⟨hγ_pos, hγ_le⟩ := gammaStar_bounds hn hm
  have hsplit4 : Finset.Icc 4 n = insert 4 (Finset.Icc 5 n) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit4, Finset.sum_insert (by simp), mul_add, mul_add]
  -- s = 4 term: b ∈ {1, 2}, giving ≤ 15/1000 * Δ * V
  have hs4 : (Nat.factorial (n - 2) : ℝ) * (2 * γ *
      ∑ b ∈ Finset.Icc (1 : ℕ) (4 - 2), (-1 : ℝ) ^ 4 * (b : ℝ) * esym p (n - 4) *
        innerProd (vecPow p y (4 - b)) (vecPow p y (b + 1))) ≤ (15 / 1000 : ℝ) * Delta2 p * V := by
    rw [show Finset.Icc (1 : ℕ) (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have he4_nn : 0 ≤ esym p (n - 4) := esymOn_nonneg Finset.univ p hp _
    have hcs1 := abs_innerProd_vecPow_le hm1 p y A (le_of_lt hA_pos) hp hp_max hinv_le hcenter
      (show 2 ≤ 4 - 1 by omega) (show 2 ≤ 1 + 1 by omega)
    have hcs2 := abs_innerProd_vecPow_le hm1 p y A (le_of_lt hA_pos) hp hp_max hinv_le hcenter
      (show 2 ≤ 4 - 2 by omega) (show 2 ≤ 2 + 1 by omega)
    simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one] at hcs1 hcs2
    have hsum_le :
        (-1 : ℝ) ^ 4 * (1 : ℝ) * esym p (n - 4) * innerProd (vecPow p y 3) (vecPow p y 2) +
        (-1 : ℝ) ^ 4 * (2 : ℝ) * esym p (n - 4) * innerProd (vecPow p y 2) (vecPow p y 3) ≤
        esym p (n - 4) * (6 * A ^ 2 * Delta2 p * V) := by
      have h1 : innerProd (vecPow p y 3) (vecPow p y 2) ≤ 2 * A ^ 2 * Delta2 p * V :=
        le_trans (le_abs_self _) hcs1
      have h2 : innerProd (vecPow p y 2) (vecPow p y 3) ≤ 2 * A ^ 2 * Delta2 p * V :=
        le_trans (le_abs_self _) hcs2
      nlinarith
    have hf_le := fact_le_pow_mul_fact (show n - 4 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
    rw [show n - 2 - (n - 4) = 2 by omega] at hf_le
    have he4_bd : (Nat.factorial (n - 2) : ℝ) * esym p (n - 4) ≤ (n : ℝ) ^ 2 := by
      calc _ ≤ ((n : ℝ) ^ 2 * (Nat.factorial (n - 4) : ℝ)) * esym p (n - 4) :=
            mul_le_mul_of_nonneg_right hf_le he4_nn
        _ = (n : ℝ) ^ 2 * ((Nat.factorial (n - 4) : ℝ) * esym p (n - 4)) := by ring
        _ ≤ (n : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (fact_mul_esym_le_one p hp hp_sum _) (by positivity)
        _ = (n : ℝ) ^ 2 := mul_one _
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hpow : (n : ℝ) ^ 3 * A ^ 2 ≤ 1 / 1600 := by
      have h1 : (n : ℝ) * ((n : ℝ) ^ 3 * A ^ 2) = ((n : ℝ) ^ 2 * A) ^ 2 := by ring
      rw [hα] at h1
      have h2 : 4 * ((n : ℝ) ^ 3 * A ^ 2) ≤ (n : ℝ) * ((n : ℝ) ^ 3 * A ^ 2) :=
        mul_le_mul_of_nonneg_right hn4R (by positivity)
      norm_num at h1; linarith
    calc (Nat.factorial (n - 2) : ℝ) * (2 * γ * _)
        ≤ (Nat.factorial (n - 2) : ℝ) * (2 * γ * (esym p (n - 4) * (6 * A ^ 2 * Delta2 p * V))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = (2 * γ) * ((Nat.factorial (n - 2) : ℝ) * esym p (n - 4)) * (6 * A ^ 2 * Delta2 p * V) := by ring
      _ ≤ (4 * (n : ℝ)) * (n : ℝ) ^ 2 * (6 * A ^ 2 * Delta2 p * V) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) he4_bd (by positivity) (by positivity)) (by positivity)
      _ = 24 * ((n : ℝ) ^ 3 * A ^ 2) * Delta2 p * V := by ring
      _ ≤ 24 * (1 / 1600 : ℝ) * Delta2 p * V := by
          have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 24)
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ Delta2 p * V by positivity)
          linarith
      _ = (15 / 1000 : ℝ) * Delta2 p * V := by ring
  -- s ≥ 5 tail ≤ (5 / 1000) * Δ * V
  have hs5_tail : (Nat.factorial (n - 2) : ℝ) * (2 * γ *
      ∑ s ∈ Finset.Icc 5 n, ∑ b ∈ Finset.Icc 1 (s - 2),
        (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1))) ≤
      (5 / 1000 : ℝ) * Delta2 p * V := by
    rw [← mul_assoc, Finset.mul_sum]
    have hterm_s : ∀ s ∈ Finset.Icc 5 n,
        ((Nat.factorial (n - 2) : ℝ) * (2 * γ)) *
          (∑ b ∈ Finset.Icc 1 (s - 2),
            (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1))) ≤
          ((1 / 500 : ℝ) * Delta2 p * V) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) := by
      intro s hs
      have hs5 : 5 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsn : s ≤ n := (Finset.mem_Icc.mp hs).2
      have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
      have he_nn : 0 ≤ esym p (n - s) := esymOn_nonneg Finset.univ p hp _
      have hf_le := fact_le_pow_mul_fact (show n - s ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
      rw [show n - 2 - (n - s) = s - 2 by omega] at hf_le
      have he_bd : (Nat.factorial (n - 2) : ℝ) * esym p (n - s) ≤ (n : ℝ) ^ (s - 2) := by
        calc _ ≤ ((n : ℝ) ^ (s - 2) * (Nat.factorial (n - s) : ℝ)) * esym p (n - s) :=
              mul_le_mul_of_nonneg_right hf_le he_nn
          _ = (n : ℝ) ^ (s - 2) * ((Nat.factorial (n - s) : ℝ) * esym p (n - s)) := by ring
          _ ≤ (n : ℝ) ^ (s - 2) * 1 := mul_le_mul_of_nonneg_left (fact_mul_esym_le_one p hp hp_sum _) (by positivity)
          _ = (n : ℝ) ^ (s - 2) := mul_one _
      have hinner :
          ∑ b ∈ Finset.Icc 1 (s - 2),
              (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1)) ≤
            esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * A ^ (s - 2) * Delta2 p * V) := by
        have h1 : ∀ b ∈ Finset.Icc 1 (s - 2),
            (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1)) ≤
              esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 2) * Delta2 p * V) := by
          intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          have hbs : b ≤ s - 2 := (Finset.mem_Icc.mp hb).2
          have hcs := abs_innerProd_vecPow_le hm1 p y A (le_of_lt hA_pos) hp hp_max hinv_le hcenter
            (show 2 ≤ s - b by omega) (show 2 ≤ b + 1 by omega)
          rw [show s - b + (b + 1) - 3 = s - 2 by omega, Nat.add_sub_cancel] at hcs
          have hamgm : (b : ℝ) * (((s - b - 1 : ℕ) : ℝ) * (b : ℝ)) ≤ ((s - 1 : ℕ) : ℝ) ^ 3 / 4 := by
            have hsum : (b : ℝ) + ((s - b - 1 : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) := by
              have : b + (s - b - 1) = s - 1 := by omega
              exact_mod_cast this
            have hb_le : (b : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ s - 1)
            have hprod : (b : ℝ) * ((s - b - 1 : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 2 / 4 := by
              nlinarith [sq_nonneg ((b : ℝ) - ((s - b - 1 : ℕ) : ℝ))]
            have := mul_le_mul hb_le hprod (by positivity) (by positivity)
            linarith
          have hle := le_abs_self
            ((-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1)))
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg b), abs_of_nonneg he_nn] at hle
          calc _ ≤ esym p (n - s) * ((b : ℝ) * |innerProd (vecPow p y (s - b)) (vecPow p y (b + 1))|) := by linarith
            _ ≤ esym p (n - s) * ((b : ℝ) * (((s - b - 1 : ℕ) : ℝ) * (b : ℝ) * A ^ (s - 2) * Delta2 p * V)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg b)) he_nn
            _ ≤ esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 2) * Delta2 p * V) := by
                refine mul_le_mul_of_nonneg_left ?_ he_nn
                have := mul_le_mul_of_nonneg_right hamgm (show 0 ≤ A ^ (s - 2) * Delta2 p * V by positivity)
                linarith
        calc _ ≤ ∑ _b ∈ Finset.Icc 1 (s - 2),
                esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 2) * Delta2 p * V) :=
              Finset.sum_le_sum h1
          _ = (((Finset.Icc 1 (s - 2)).card : ℕ) : ℝ) *
                (esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 2) * Delta2 p * V)) := by simp
          _ ≤ (s : ℝ) * (esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 / 4) * A ^ (s - 2) * Delta2 p * V)) := by
              have hcard : (Finset.Icc 1 (s - 2)).card ≤ s := by rw [Nat.card_Icc]; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * A ^ (s - 2) * Delta2 p * V) := by ring
      have hpow_comb : 4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2) ≤ (1 / 500 : ℝ) * (1 / 40 : ℝ) ^ (s - 4) := by
        have hrew : (n : ℝ) * (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2)) =
            4 * ((n : ℝ) ^ 2 * A) ^ 2 * ((n : ℝ) * A) ^ (s - 4) := by
          rw [mul_pow, ← pow_mul, mul_pow]
          have h1 : 2 + (s - 2) = 4 + (s - 4) := by omega
          have h2 : s - 2 = 2 + (s - 4) := by omega
          calc (n : ℝ) * (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2))
              = 4 * (n : ℝ) ^ (2 + (s - 2)) * A ^ (s - 2) := by rw [pow_add]; ring
            _ = 4 * (n : ℝ) ^ (4 + (s - 4)) * A ^ (2 + (s - 4)) := by rw [h1, h2]
            _ = _ := by rw [pow_add, pow_add]; ring
        have hle1 : (n : ℝ) * (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2)) ≤
            (1 / 100 : ℝ) * (1 / 40 : ℝ) ^ (s - 4) := by
          rw [hrew, hα]
          have hpow := pow_le_pow_left₀ (by positivity) hnA (s - 4)
          have h1 := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 4 * (1 / 20 : ℝ) ^ 2 by norm_num)
          norm_num at h1 ⊢; linarith
        have hge5 : 5 * (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2)) ≤
            (n : ℝ) * (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2)) :=
          mul_le_mul_of_nonneg_right hn5R (by positivity)
        linarith
      calc ((Nat.factorial (n - 2) : ℝ) * (2 * γ)) * _
          ≤ ((Nat.factorial (n - 2) : ℝ) * (2 * γ)) *
              (esym p (n - s) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * A ^ (s - 2) * Delta2 p * V)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (2 * γ) * ((Nat.factorial (n - 2) : ℝ) * esym p (n - s)) *
              ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * A ^ (s - 2) * Delta2 p * V) := by ring
        _ ≤ (4 * (n : ℝ)) * (n : ℝ) ^ (s - 2) *
              ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * A ^ (s - 2) * Delta2 p * V) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) he_bd (by positivity) (by positivity)) (by positivity)
        _ = (4 * (n : ℝ) * (n : ℝ) ^ (s - 2) * A ^ (s - 2)) *
              ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * Delta2 p * V) := by ring
        _ ≤ ((1 / 500 : ℝ) * (1 / 40 : ℝ) ^ (s - 4)) *
              ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * Delta2 p * V) :=
            mul_le_mul_of_nonneg_right hpow_comb (by positivity)
        _ = ((1 / 500 : ℝ) * Delta2 p * V) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) := by ring
    have hgeom : ∑ s ∈ Finset.Icc 5 n,
        ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) ≤ 25 / 10 := by
      have hbij : ∑ s ∈ Finset.Icc 5 n, ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) =
          (1 / 160 : ℝ) * ∑ t ∈ Finset.range (n - 4), (((t + 4 : ℕ) : ℝ) ^ 3 * ((t + 5 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => s - 5)
          (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
          (fun s₁ hs₁ s₂ hs₂ h => by have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
          (fun t ht => ⟨t + 5, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
          (fun s hs => by
            have hs5 : 5 ≤ s := (Finset.mem_Icc.mp hs).1
            rw [show s - 5 + 4 = s - 1 by omega, show s - 5 + 5 = s by omega,
              show s - 4 = (s - 5) + 1 by omega, pow_succ']; ring)
      rw [hbij]
      have hlin2 : ∀ t : ℕ, ((t + 5 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ t := by
        intro t; induction t with
        | zero => norm_num
        | succ t iht =>
          have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
          push_cast at iht ⊢; rw [pow_succ]; linarith
      have hsum_le : ∑ t ∈ Finset.range (n - 4), (((t + 4 : ℕ) : ℝ) ^ 3 * ((t + 5 : ℕ) : ℝ) * (1 / 40 : ℝ) ^ t) ≤
          5 * ∑ t ∈ Finset.range (n - 4), (((t + 4 : ℕ) : ℝ) ^ 3 * (1 / 20 : ℝ) ^ t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun t _ => ?_)
        have h1 := mul_le_mul_of_nonneg_left (hlin2 t) (show (0 : ℝ) ≤ ((t + 4 : ℕ) : ℝ) ^ 3 by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (1 / 40 : ℝ) ^ t by positivity)
        have h3 : (2 : ℝ) ^ t * (1 / 40 : ℝ) ^ t = (1 / 20 : ℝ) ^ t := by rw [← mul_pow]; norm_num
        have hrhs : ((t + 4 : ℕ) : ℝ) ^ 3 * (5 * (2 : ℝ) ^ t) * (1 / 40 : ℝ) ^ t =
            5 * (((t + 4 : ℕ) : ℝ) ^ 3 * (1 / 20 : ℝ) ^ t) := by rw [← h3]; ring
        linarith
      have hexp : ∑ t ∈ Finset.range (n - 4), (((t + 4 : ℕ) : ℝ) ^ 3 * (1 / 20 : ℝ) ^ t) =
          (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) ^ 3 * (1 / 20 : ℝ) ^ t) +
          9 * (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) ^ 2 * (1 / 20 : ℝ) ^ t) +
          27 * (∑ t ∈ Finset.range (n - 4), ((t : ℝ) + 1) * (1 / 20 : ℝ) ^ t) +
          27 * (∑ t ∈ Finset.range (n - 4), (1 / 20 : ℝ) ^ t) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => by push_cast; ring)
      have g0 := geom_sum_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) (n - 4)
      have g1 := geom_sum1_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) (n - 4)
      have g2 := geom_sum2_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) (n - 4)
      have g3 := geom_sum3_le (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num) (n - 4)
      rw [hexp] at hsum_le
      norm_num at g0 g1 g2 g3; linarith
    calc _ ≤ ∑ s ∈ Finset.Icc 5 n,
            ((1 / 500 : ℝ) * Delta2 p * V) * ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) :=
          Finset.sum_le_sum hterm_s
      _ = ((1 / 500 : ℝ) * Delta2 p * V) *
            ∑ s ∈ Finset.Icc 5 n, ((((s - 1 : ℕ) : ℝ) ^ 3 * (s : ℝ) / 4) * (1 / 40 : ℝ) ^ (s - 4)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 / 500 : ℝ) * Delta2 p * V) * (25 / 10 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (5 / 1000 : ℝ) * Delta2 p * V := by ring
  linarith

/-- Lemma 2.7 (Piece E) — Cross-term bound `(n - 2)! * C(y) ≤ (3 / 100) * Delta2 p * V`. -/
private lemma cross_term_le {m d n : ℕ} (hn : 2 ≤ n) (hm : 400 * n ^ 4 + 1 ≤ m)
    (p : Fin m → ℝ) (y : Fin m → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hp_max : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2))
    (hcenter : ∀ c, vecPow p y 1 c = 0) :
    let γ : ℝ := gammaStar m n
    (Nat.factorial (n - 2) : ℝ) *
      ((∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * gsym γ p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b)) +
        2 * γ * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
          (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) *
            innerProd (vecPow p y a) (vecPow p y (b + 1))) ≤
      (3 / 100 : ℝ) * Delta2 p * (∑ i : Fin m, p i * normSq (y i)) := by
  intro γ
  let A : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  let V : ℝ := ∑ i : Fin m, p i * normSq (y i)
  have hm1 : 1 ≤ m := (hm_ge_n hn hm).2.2
  have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_ge : (400 : ℝ) * (n : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hα : (n : ℝ) ^ 2 * A = 1 / 20 := by dsimp only [A]; field_simp [ne_of_gt hn_pos]
  obtain ⟨hγ_pos, _⟩ := gammaStar_bounds hn hm
  -- Handle n = 2 and n = 3 directly (both have C(y) ≤ 0!)
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    have h1 : ∑ a ∈ Finset.Icc (2 : ℕ) 2, ∑ b ∈ Finset.Icc (2 : ℕ) (2 - a),
        (-1 : ℝ) ^ (a + b) * gsym γ p (2 - a - b) * innerProd (vecPow p y a) (vecPow p y b) = 0 := by simp
    have h2 : ∑ a ∈ Finset.Icc (2 : ℕ) 2, ∑ b ∈ Finset.Icc (1 : ℕ) (2 - a),
        (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (2 - a - b) * innerProd (vecPow p y a) (vecPow p y (b + 1)) = 0 := by simp
    rw [h1, h2]; simp; positivity
  by_cases hn3_eq : n = 3
  · subst hn3_eq
    have h1 : ∑ a ∈ Finset.Icc (2 : ℕ) 3, ∑ b ∈ Finset.Icc (2 : ℕ) (3 - a),
        (-1 : ℝ) ^ (a + b) * gsym γ p (3 - a - b) * innerProd (vecPow p y a) (vecPow p y b) = 0 := by
      rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; simp
    have h2 : ∑ a ∈ Finset.Icc (2 : ℕ) 3, ∑ b ∈ Finset.Icc (1 : ℕ) (3 - a),
        (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (3 - a - b) * innerProd (vecPow p y a) (vecPow p y (b + 1)) =
        -innerProd (vecPow p y 2) (vecPow p y 2) := by
      rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
      simp [esym, esymOn_zero]; ring
    rw [h1, h2]
    have hnn : 0 ≤ innerProd (vecPow p y 2) (vecPow p y 2) := by
      unfold innerProd; exact Finset.sum_nonneg (fun c _ => mul_self_nonneg _)
    have hγ0 : 0 < γ := hγ_pos
    have hle : (Nat.factorial (3 - 2) : ℝ) * (0 + 2 * γ * (-innerProd (vecPow p y 2) (vecPow p y 2))) ≤ 0 := by
      simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, zero_add]; nlinarith
    have hrhs : 0 ≤ (3 / 100 : ℝ) * Delta2 p * V := by positivity
    linarith
  -- Now n ≥ 4!
  have hn4 : 4 ≤ n := by omega
  -- Step 1: Show gsym γ p (n - 4) - 2 * γ * esym p (n - 3) ≤ 0 (drop the ‖V_2‖² term!)
  have hdrop_V2 : gsym γ p (n - 4) - 2 * γ * esym p (n - 3) ≤ 0 := by
    have hf3_pos : (0 : ℝ) < (Nat.factorial (n - 3) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 3)
    have hfac3 : (Nat.factorial (n - 3) : ℝ) = ((n : ℝ) - 3) * (Nat.factorial (n - 4) : ℝ) := by
      rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show ((n - 4 + 1 : ℕ) : ℝ) = (n : ℝ) - 3 by rw [show n - 4 + 1 = n - 3 by omega, Nat.cast_sub (by omega)]; simp]
    have h4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlhs : (Nat.factorial (n - 3) : ℝ) * gsym γ p (n - 4) ≤ (11 / 10 : ℝ) * ((n : ℝ) - 3) := by
      rw [hfac3, mul_assoc]
      have h1 := mul_le_mul_of_nonneg_left (gsym_fact_le hn hm p hp hp_sum hp_max (k := n - 4) (by omega))
        (show 0 ≤ (n : ℝ) - 3 by linarith)
      dsimp only [γ]; linarith
    have hγ_ge : 2 * ((n : ℝ) - 1) ≤ γ := by
      dsimp only [γ]; unfold gammaStar
      have hden : 0 < (m : ℝ) - 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 4)]
      rw [le_div_iff₀ hden]; nlinarith
    have he3_ge : (95 / 100 : ℝ) ≤ (Nat.factorial (n - 3) : ℝ) * esym p (n - 3) := by
      have hprod := choose_m5_prod_ge hn hm (k := n - 3) (by omega)
      have he0_ge : (Nat.factorial (n - 3) : ℝ) * (Nat.choose (m - 5) (n - 3) : ℝ) / (m : ℝ) ^ (n - 3) ≤
          (Nat.factorial (n - 3) : ℝ) * e0 m (n - 3) := by
        unfold e0
        have hch : Nat.choose (m - 5) (n - 3) ≤ Nat.choose m (n - 3) :=
          Nat.choose_le_choose (n - 3) (by omega)
        have h1 : (Nat.choose (m - 5) (n - 3) : ℝ) ≤ (Nat.choose m (n - 3) : ℝ) := by exact_mod_cast hch
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)
      have hdiff := abs_esym_sub_e0_le hn hm p hp hp_sum hp_max (k := n - 3) (by omega)
      have hΔ_le : Delta2 p ≤ A := (case2_delta_hyps hn hm p hp hp_sum hp_max).2.2.2.2
      have hdiff3 : (Nat.factorial (n - 3) : ℝ) * |esym p (n - 3) - e0 m (n - 3)| ≤ 4 / 100 := by
        by_cases hn5 : 5 ≤ n
        · have hf_le := fact_le_pow_mul_fact (show n - 3 - 2 ≤ n - 3 by omega) (show n - 3 ≤ n by omega)
          rw [show n - 3 - (n - 3 - 2) = 2 by omega] at hf_le
          calc (Nat.factorial (n - 3) : ℝ) * |esym p (n - 3) - e0 m (n - 3)|
              ≤ ((n : ℝ) ^ 2 * (Nat.factorial (n - 3 - 2) : ℝ)) * |esym p (n - 3) - e0 m (n - 3)| :=
                mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
            _ = (n : ℝ) ^ 2 * ((Nat.factorial (n - 3 - 2) : ℝ) * |esym p (n - 3) - e0 m (n - 3)|) := by ring
            _ ≤ (n : ℝ) ^ 2 * ((55 / 100 : ℝ) * Delta2 p) := mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ ≤ (n : ℝ) ^ 2 * ((55 / 100 : ℝ) * A) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) (by positivity)
            _ = (55 / 100 : ℝ) * ((n : ℝ) ^ 2 * A) := by ring
            _ ≤ 4 / 100 := by rw [hα]; norm_num
        · have hn4_eq : n = 4 := by omega
          subst hn4_eq
          obtain ⟨_, he1⟩ := esym_zero_one p hp_sum
          obtain ⟨_, h1⟩ := e0_zero_one hm1
          simp [he1, h1]; norm_num
      have habs := neg_abs_le (esym p (n - 3) - e0 m (n - 3))
      have hmul := mul_le_mul_of_nonneg_left habs (le_of_lt hf3_pos)
      linarith
    have hrhs : (380 / 100 : ℝ) * ((n : ℝ) - 1) ≤ (Nat.factorial (n - 3) : ℝ) * (2 * γ * esym p (n - 3)) := by
      have h1 : 4 * ((n : ℝ) - 1) ≤ 2 * γ := by linarith
      calc (380 / 100 : ℝ) * ((n : ℝ) - 1) = (4 * ((n : ℝ) - 1)) * (95 / 100 : ℝ) := by ring
        _ ≤ (2 * γ) * ((Nat.factorial (n - 3) : ℝ) * esym p (n - 3)) :=
            mul_le_mul h1 he3_ge (by norm_num) (by positivity)
        _ = (Nat.factorial (n - 3) : ℝ) * (2 * γ * esym p (n - 3)) := by ring
    have hmul_le : (Nat.factorial (n - 3) : ℝ) * (gsym γ p (n - 4) - 2 * γ * esym p (n - 3)) ≤ 0 := by
      rw [mul_sub]; linarith
    exact nonpos_of_mul_nonpos_right hmul_le hf3_pos
  -- Step 2: Pull out (2, 2) from Sum 1 and (2, 1) from Sum 2, then apply `cross_term_rem1` and `cross_term_rem2`!
  have hpull1 :
      ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 2 (n - a),
          (-1 : ℝ) ^ (a + b) * gsym γ p (n - a - b) * innerProd (vecPow p y a) (vecPow p y b) =
        gsym γ p (n - 4) * innerProd (vecPow p y 2) (vecPow p y 2) +
        ∑ s ∈ Finset.Icc 5 n, ∑ a ∈ Finset.Icc 2 (s - 2),
          (-1 : ℝ) ^ s * gsym γ p (n - s) * innerProd (vecPow p y a) (vecPow p y (s - a)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have h22_mem : (⟨2, 2⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.Icc 2 n).sigma (fun a => Finset.Icc 2 (n - a)) := by
      simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ h22_mem]
    dsimp only
    have h22_eq : (-1 : ℝ) ^ (2 + 2) * gsym γ p (n - 2 - 2) * innerProd (vecPow p y 2) (vecPow p y 2) =
        gsym γ p (n - 4) * innerProd (vecPow p y 2) (vecPow p y 2) := by
      rw [show n - 2 - 2 = n - 4 by omega]; norm_num
    rw [h22_eq]; congr 1
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩)
      (fun x hx => by
        rcases x with ⟨a, b⟩
        simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc, ne_eq, Sigma.mk.inj_iff,
          heq_eq_eq] at hx ⊢
        omega)
      (fun x₁ _ x₂ _ h => by
        rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
        simp at h; exact Sigma.ext h.2 (heq_of_eq (by dsimp; omega)))
      (fun y hy => by
        rcases y with ⟨s, a⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
        refine ⟨⟨a, s - a⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc, ne_eq, Sigma.mk.inj_iff,
            heq_eq_eq]; omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun x hx => by
        rcases x with ⟨a, b⟩
        simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc] at hx
        rw [show n - a - b = n - (a + b) by omega, show a + b - a = b by omega])
  have hpull2 :
      ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (n - a),
          (-1 : ℝ) ^ (a + b) * (b : ℝ) * esym p (n - a - b) * innerProd (vecPow p y a) (vecPow p y (b + 1)) =
        -(esym p (n - 3) * innerProd (vecPow p y 2) (vecPow p y 2)) +
        ∑ s ∈ Finset.Icc 4 n, ∑ b ∈ Finset.Icc 1 (s - 2),
          (-1 : ℝ) ^ s * (b : ℝ) * esym p (n - s) * innerProd (vecPow p y (s - b)) (vecPow p y (b + 1)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have h21_mem : (⟨2, 1⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.Icc 2 n).sigma (fun a => Finset.Icc 1 (n - a)) := by
      simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ h21_mem]
    dsimp only
    have h21_eq : (-1 : ℝ) ^ (2 + 1) * ((1 : ℕ) : ℝ) * esym p (n - 2 - 1) * innerProd (vecPow p y 2) (vecPow p y (1 + 1)) =
        -(esym p (n - 3) * innerProd (vecPow p y 2) (vecPow p y 2)) := by
      rw [show n - 2 - 1 = n - 3 by omega]; norm_num
    rw [h21_eq]; congr 1
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.2⟩)
      (fun x hx => by
        rcases x with ⟨a, b⟩
        simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc, ne_eq, Sigma.mk.inj_iff,
          heq_eq_eq] at hx ⊢
        omega)
      (fun x₁ _ x₂ _ h => by
        rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
        simp at h; exact Sigma.ext (by dsimp; omega) (heq_of_eq h.2))
      (fun y hy => by
        rcases y with ⟨s, b⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
        refine ⟨⟨s - b, b⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc, ne_eq, Sigma.mk.inj_iff,
            heq_eq_eq]; omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun x hx => by
        rcases x with ⟨a, b⟩
        simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_Icc] at hx
        rw [show n - a - b = n - (a + b) by omega, show a + b - b = a by omega])
  have hRem1 := cross_term_rem1 hn4 hm p y hp hp_sum hp_max hcenter
  have hRem2 := cross_term_rem2 hn4 hm p y hp hp_sum hp_max hcenter
  -- Assemble Step 1 + Step 2
  rw [hpull1, hpull2]
  have hV2_nn : 0 ≤ innerProd (vecPow p y 2) (vecPow p y 2) := by
    unfold innerProd; exact Finset.sum_nonneg (fun c _ => mul_self_nonneg _)
  have hV2_nonpos : (Nat.factorial (n - 2) : ℝ) *
      ((gsym γ p (n - 4) - 2 * γ * esym p (n - 3)) * innerProd (vecPow p y 2) (vecPow p y 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hdrop_V2 hV2_nn)
  linarith

/-! ### Section 4G: Case 2 Assembly & Main Theorem 1 (`mean_selection_largeD_upper`) -/

/-- Case 2 (Flat Weights): `∀ i, p i ≤ 1 / (20 * n^2)` gives an `n`-tuple achieving the simplex bound. -/
private lemma case2_flat_weights {d n : ℕ} (hn : 2 ≤ n) (hd : 400 * n ^ 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_flat : ∀ i, p i ≤ 1 / (20 * (n : ℝ) ^ 2)) :
    ∃ I : Fin n → Fin (d + 1),
      normSq (fun c => (∑ t : Fin n, y (I t) c) / (n : ℝ)) ≤
        (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * ∑ i, p i * normSq (y i) := by
  let m : ℕ := d + 1
  have hm : 400 * n ^ 4 + 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    exact_mod_cast (by omega : 0 < d)
  let γ : ℝ := gammaStar m n
  obtain ⟨hγ_pos, _⟩ := gammaStar_bounds hn hm
  -- Weights W S = (1 + γ * ∑ c ∈ S, p c) * ∏ i ∈ S, p i ≥ 0
  let W : Finset (Fin m) → ℝ := fun S => (1 + γ * ∑ c ∈ S, p c) * ∏ i ∈ S, p i
  have hW_nn : ∀ S, 0 ≤ W S := by
    intro S; dsimp only [W]
    have hS_nn : 0 ≤ ∑ c ∈ S, p c := Finset.sum_nonneg (fun c _ => hp c)
    exact mul_nonneg (by linarith [mul_nonneg (le_of_lt hγ_pos) hS_nn])
      (Finset.prod_nonneg (fun i _ => hp i))
  -- Total weight Z = ∑_{|S|=n} W S = gsym γ p n > 0
  have hZ_eq : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n, W S = gsym γ p n := by
    unfold gsym esym esymOn Tsym TsymOn
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => by dsimp only [W]; ring)
  have hZ_pos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n, W S := by
    rw [hZ_eq]
    have hT_nn : 0 ≤ Tsym p n := Tsym_nonneg p hp n
    let posS : Finset (Fin m) := Finset.univ.filter (fun i => 0 < p i)
    have hpos_card : n ≤ posS.card := by
      by_contra hlt
      push Not at hlt
      have hsum_le : ∑ i : Fin m, p i ≤ (posS.card : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) := by
        have hsub : ∑ i : Fin m, p i = ∑ i ∈ posS, p i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hinot => ?_)
          have : ¬ (0 < p i) := by simpa [posS] using hinot
          linarith [hp i]
        rw [hsub]
        calc ∑ i ∈ posS, p i ≤ ∑ _i ∈ posS, (1 / (20 * (n : ℝ) ^ 2)) := Finset.sum_le_sum (fun i _ => hp_flat i)
          _ = (posS.card : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) := by simp
      have hcardR : (posS.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hlt)
      have h1 : (posS.card : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) ≤ (n : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
      have h2 : (n : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) < 1 := by
        rw [show (n : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) = 1 / (20 * (n : ℝ)) by field_simp [ne_of_gt hn_pos]]
        rw [div_lt_one (by positivity)]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hpos_card
    have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard n :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
    have hprod_pos : 0 < ∏ i ∈ S₀, p i := Finset.prod_pos (fun i hi => by
      have := hS₀_sub hi; simpa [posS] using this)
    have hS₀_pos : 0 < esym p n := by
      unfold esym esymOn
      exact lt_of_lt_of_le hprod_pos
        (Finset.single_le_sum (fun S _ => Finset.prod_nonneg (fun i _ => hp i)) hS₀_mem)
    unfold gsym; linarith [mul_nonneg (le_of_lt hγ_pos) hT_nn]
  -- Core weighted inequality: ∑_{|S|=n} W S * ‖∑_{i ∈ S} y_i‖² ≤ rhoN2 m n * Z * V
  have hcenter1 : ∀ c, vecPow p y 1 c = 0 := by
    intro c; unfold vecPow; simpa only [pow_one] using hcenter c
  have hmain_ineq :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n, W S * normSq (fun c => ∑ i ∈ S, y i c) ≤
        rhoN2 m n * (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n, W S) *
          (∑ i : Fin m, p i * normSq (y i)) := by
    rw [hZ_eq]
    have hdecomp := case2_exact_decomp hn γ p y hcenter1
    -- Combine Pieces A, B, C, D for each i : Fin m
    have hPhi_ge : ∀ i : Fin m,
        (15 / 100 : ℝ) * Delta2 p ≤
          (Nat.factorial (n - 2) : ℝ) * (Phi0 m n γ (p i) + Phi2 m n γ * Delta2 p +
            Phi2_delta m n γ (p i) * Delta2 p + Phi_rem n γ p (p i)) := by
      intro i
      have hA := Phi0_nonneg hn hm (hp i) (hp_flat i)
      have hB := Phi2_ge hn hm
      have hC := Phi2_delta_abs_le hn hm (hp i) (hp_flat i)
      have hD := Phi_rem_abs_le hn hm p hp hp_sum hp_flat (hp i) (hp_flat i)
      have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
      have hf_nn : (0 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) := by positivity
      have hA' : 0 ≤ (Nat.factorial (n - 2) : ℝ) * Phi0 m n γ (p i) := mul_nonneg hf_nn hA
      have hB' : (99 / 100 : ℝ) * Delta2 p ≤ (Nat.factorial (n - 2) : ℝ) * (Phi2 m n γ * Delta2 p) := by
        have := mul_le_mul_of_nonneg_right hB hΔ_nn; linarith
      have hC' : -((34 / 100 : ℝ) * Delta2 p) ≤ (Nat.factorial (n - 2) : ℝ) * (Phi2_delta m n γ (p i) * Delta2 p) := by
        have h1 := neg_abs_le (Phi2_delta m n γ (p i))
        have h2 := mul_le_mul_of_nonneg_left h1 hf_nn
        have h3 := mul_le_mul_of_nonneg_right (show -(34 / 100 : ℝ) ≤ (Nat.factorial (n - 2) : ℝ) * Phi2_delta m n γ (p i) by linarith) hΔ_nn
        linarith
      have hD' : -((50 / 100 : ℝ) * Delta2 p) ≤ (Nat.factorial (n - 2) : ℝ) * Phi_rem n γ p (p i) := by
        have h1 := neg_abs_le (Phi_rem n γ p (p i))
        have h2 := mul_le_mul_of_nonneg_left h1 hf_nn
        linarith
      linarith
    have hdiag_diff :
        (Nat.factorial (n - 2) : ℝ) *
          (rhoN2 m n * gsym γ p n * (∑ i : Fin m, p i * normSq (y i)) -
            ∑ i : Fin m, p i *
              ((∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * gsym γ p (n - 1 - r) * (p i) ^ r) +
                γ * ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) *
                  (p i) ^ (r + 1)) * normSq (y i)) ≥
          (15 / 100 : ℝ) * Delta2 p * (∑ i : Fin m, p i * normSq (y i)) := by
      have hrew :
          rhoN2 m n * gsym γ p n * (∑ i : Fin m, p i * normSq (y i)) -
            ∑ i : Fin m, p i *
              ((∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * ((r + 1 : ℕ) : ℝ) * gsym γ p (n - 1 - r) * (p i) ^ r) +
                γ * ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * (((r + 1) ^ 2 : ℕ) : ℝ) * esym p (n - 1 - r) *
                  (p i) ^ (r + 1)) * normSq (y i) =
            ∑ i : Fin m, p i * (Phi0 m n γ (p i) + Phi2 m n γ * Delta2 p +
              Phi2_delta m n γ (p i) * Delta2 p + Phi_rem n γ p (p i)) * normSq (y i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Phi_four_piece_decomp n γ p (p i)]; ring
      rw [hrew, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hni : 0 ≤ p i * normSq (y i) := mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _))
      have h1 := mul_le_mul_of_nonneg_right (hPhi_ge i) hni
      linarith
    have hcross := cross_term_le hn hm p y hp hp_sum hp_flat hcenter1
    have hf_pos : (0 : ℝ) < (Nat.factorial (n - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 2)
    have hV_nn : 0 ≤ ∑ i : Fin m, p i * normSq (y i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
    have hΔ_nn : 0 ≤ Delta2 p := Delta2_nonneg p
    have hmul_ineq :
        (Nat.factorial (n - 2) : ℝ) *
          (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n, W S * normSq (fun c => ∑ i ∈ S, y i c)) ≤
          (Nat.factorial (n - 2) : ℝ) * (rhoN2 m n * gsym γ p n * ∑ i : Fin m, p i * normSq (y i)) := by
      dsimp only [W]
      rw [hdecomp, mul_add]
      have h12 : 0 ≤ (12 / 100 : ℝ) * Delta2 p * ∑ i : Fin m, p i * normSq (y i) := by positivity
      linarith
    exact le_of_mul_le_mul_left hmul_ineq hf_pos
  -- Finite averaging over powersetCard n: extract winning subset S₀
  let Pset := (Finset.univ : Finset (Fin m)).powersetCard n
  have hZ_coe : ∑ S : Pset, W S.1 = ∑ S ∈ Pset, W S := Finset.sum_coe_sort Pset W
  have hmain_coe : ∑ S : Pset, W S.1 * normSq (fun c => ∑ i ∈ S.1, y i c) =
      ∑ S ∈ Pset, W S * normSq (fun c => ∑ i ∈ S, y i c) :=
    Finset.sum_coe_sort Pset (fun S => W S * normSq (fun c => ∑ i ∈ S, y i c))
  obtain ⟨⟨S₀, hS₀_mem⟩, hS₀_le⟩ :=
    exists_le_of_weighted_sum_le
      (fun S : Pset => W S.1) (fun S : Pset => normSq (fun c => ∑ i ∈ S.1, y i c))
      (rhoN2 m n * ∑ i : Fin m, p i * normSq (y i))
      (fun S => hW_nn S.1)
      (by rw [hZ_coe]; exact hZ_pos)
      (by rw [hmain_coe, hZ_coe]; linarith)
  have hS₀_card : S₀.card = n := (Finset.mem_powersetCard.mp hS₀_mem).2
  -- Convert S₀ (card n) to an n-tuple I : Fin n → Fin (d + 1)
  let e : Fin n ≃ S₀ := (S₀.equivFinOfCardEq hS₀_card).symm
  refine ⟨fun t => (e t).1, ?_⟩
  have hsum_eq : ∀ c : Fin d, ∑ t : Fin n, y (e t).1 c = ∑ i ∈ S₀, y i c := by
    intro c
    trans ∑ x : S₀, y x.1 c
    · exact Fintype.sum_equiv e (fun t => y (e t).1 c) (fun x => y x.1 c) (fun _ => rfl)
    · exact Finset.sum_coe_sort S₀ (fun i => y i c)
  have hnorm_div : normSq (fun c => (∑ t : Fin n, y (e t).1 c) / (n : ℝ)) =
      normSq (fun c => ∑ i ∈ S₀, y i c) / (n : ℝ) ^ 2 := by
    unfold normSq
    simp_rw [hsum_eq, div_pow, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [hnorm_div]
  have hrho_div : rhoN2 m n / (n : ℝ) ^ 2 = ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ)) := by
    unfold rhoN2
    have hm_cast : (m : ℝ) = (d : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    rw [hm_cast]
    field_simp [ne_of_gt hd_pos, ne_of_gt hn_pos]
    ring
  calc normSq (fun c => ∑ i ∈ S₀, y i c) / (n : ℝ) ^ 2
      ≤ (rhoN2 m n * ∑ i : Fin m, p i * normSq (y i)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hS₀_le (sq_nonneg _)
    _ = (rhoN2 m n / (n : ℝ) ^ 2) * ∑ i : Fin m, p i * normSq (y i) := by ring
    _ = (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * ∑ i : Fin m, p i * normSq (y i) := by rw [hrho_div]

/-- Theorem 1 (Large-d Regular-Simplex Upper Bound): for all `n ≥ 2` and `d ≥ 400 * n^4`. -/
theorem mean_selection_largeD_upper {d n N : ℕ}
    (hn : 2 ≤ n) (hd : 400 * n ^ 4 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin n → Fin N,
      sqLoss x (tupleMean x I) ≤
        (1 + ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * sqLoss x (meanVec x) := by
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  -- Reduce to centered simplex support of size d + 1 via MathStudio.Lib.SupportReduction
  obtain ⟨idx, p, hp, hp_sum, hcenter, hV⟩ := reduce_to_simplex_support hN x
  let y : Fin (d + 1) → Fin d → ℝ := fun i c => x (idx i) c - meanVec x c
  -- Case split on heavy vertex (∃ i₀, 1/d ≤ (p i₀)^2) vs flat weights (∀ i, p i ≤ 1/(20*n^2))
  have hselect : ∃ J : Fin n → Fin (d + 1),
      normSq (fun c => (∑ t : Fin n, y (J t) c) / (n : ℝ)) ≤
        (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * ∑ i, p i * normSq (y i) := by
    by_cases hheavy : ∃ i₀ : Fin (d + 1), 1 / (d : ℝ) ≤ (p i₀) ^ 2
    · have hd9 : 9 * n ^ 2 ≤ d := by
        have h1 : n ^ 2 ≤ n ^ 4 := by
          have : n ^ 2 * 1 ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          nlinarith
        omega
      exact case1_heavy_vertex hn hd9 p y hp hp_sum hcenter hheavy
    · push Not at hheavy
      have hp_flat : ∀ i : Fin (d + 1), p i ≤ 1 / (20 * (n : ℝ) ^ 2) := by
        intro i
        have hlt := hheavy i
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hdR : (400 : ℝ) * (n : ℝ) ^ 4 ≤ (d : ℝ) := by exact_mod_cast hd
        have hsq : (p i) ^ 2 ≤ (1 / (20 * (n : ℝ) ^ 2)) ^ 2 := by
          have h1 : 1 / (d : ℝ) ≤ (1 / (20 * (n : ℝ) ^ 2)) ^ 2 := by
            rw [div_pow, one_pow, div_le_div_iff₀ hd_posR (by positivity)]
            nlinarith
          linarith
        have hA_nn : 0 ≤ 1 / (20 * (n : ℝ) ^ 2) := by positivity
        nlinarith [hp i]
      exact case2_flat_weights hn hd p y hp hp_sum hcenter hp_flat
  obtain ⟨J, hJ⟩ := hselect
  refine ⟨fun t => idx (J t), ?_⟩
  rw [sqLoss_decomp hN x (tupleMean x (fun t => idx (J t)))]
  have hdiff : ∀ c : Fin d, tupleMean x (fun t => idx (J t)) c - meanVec x c =
      (∑ t : Fin n, y (J t) c) / (n : ℝ) := by
    intro c
    unfold tupleMean
    dsimp only [y]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hnorm_eq : normSq (fun c => tupleMean x (fun t => idx (J t)) c - meanVec x c) =
      normSq (fun c => (∑ t : Fin n, y (J t) c) / (n : ℝ)) := by
    unfold normSq; refine Finset.sum_congr rfl (fun c _ => by dsimp only; rw [hdiff c])
  rw [hnorm_eq]
  have hcoeff_nn : 0 ≤ ((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ)) := by
    have hn_le_d : n ≤ d := by
      have : n ≤ n ^ 4 := Nat.le_self_pow (by omega : 4 ≠ 0) n
      omega
    have hndR : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn_le_d
    exact div_nonneg (by linarith) (by positivity)
  have hJ' : normSq (fun c => (∑ t : Fin n, y (J t) c) / (n : ℝ)) ≤
      (((d : ℝ) + 1 - (n : ℝ)) / ((d : ℝ) * (n : ℝ))) * sqLoss x (meanVec x) :=
    le_trans hJ (mul_le_mul_of_nonneg_left hV hcoeff_nn)
  linarith

end MathStudio.PS1C_LargeD_Simplex
