import MathStudio.Lib.SupportReduction
import MathStudio.Solutions.PS1D_Dispatch_LL_B5_R
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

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

/-! ### Section 0: Core Squared-Norm, Averaging, Support-Reduction & Sorting Helpers -/

noncomputable def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, (v c) ^ 2

noncomputable def innerProd {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, u c * v c

noncomputable def normSq3 {m d : ℕ} (y : Fin m → Fin d → ℝ) (a b c : Fin m) : ℝ :=
  normSq (fun r => (y a r + y b r + y c r) / 3)

lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun c _ => sq_nonneg (v c))

lemma sqLoss_decomp {N d : ℕ} (hN : 1 ≤ N)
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

/-- Finite averaging lemma: if nonnegative weights summing to `> 0` have weighted average `≤ T`,
some element achieves `≤ T`. -/
lemma exists_le_of_weighted_sum_le {ι : Type*} [Fintype ι]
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

/-- Convert a winning triple `(a, b, c)` into an `I : Fin 3 → Fin m` achieving the same squared norm. -/
lemma exists_fin3_of_triple {m d : ℕ} (y : Fin m → Fin d → ℝ) {T : ℝ}
    (a b c : Fin m) (h : normSq3 y a b c ≤ T) :
    ∃ J : Fin 3 → Fin m, normSq (fun r => (∑ t : Fin 3, y (J t) r) / 3) ≤ T := by
  refine ⟨![a, b, c], ?_⟩
  have heq : normSq (fun r => (∑ t : Fin 3, y (![a, b, c] t) r) / 3) = normSq3 y a b c := by
    unfold normSq normSq3
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [heq]; exact h

/-- Extract a winning `J : Fin 3 → Fin m` from a weighted sum over any finite index type `ι`. -/
lemma exists_fin3_of_weighted_triples {ι : Type*} [Fintype ι] {m d : ℕ}
    (y : Fin m → Fin d → ℝ) (W : ι → ℝ) (trip : ι → Fin m × Fin m × Fin m) {T : ℝ}
    (hW_nn : ∀ k, 0 ≤ W k) (hW_pos : 0 < ∑ k : ι, W k)
    (havg : ∑ k : ι, W k * normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2 ≤ (∑ k : ι, W k) * T) :
    ∃ J : Fin 3 → Fin m, normSq (fun r => (∑ t : Fin 3, y (J t) r) / 3) ≤ T := by
  obtain ⟨k, hk⟩ := exists_le_of_weighted_sum_le W
    (fun k => normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2) T hW_nn hW_pos havg
  exact exists_fin3_of_triple y (trip k).1 (trip k).2.1 (trip k).2.2 hk

/-- Support reduction + descending sort wrapper: reduces any `x : Fin N → Fin d → ℝ` (`1 ≤ N`)
to sorted centered probability weights `p 0 ≥ p 1 ≥ ... ≥ p d ≥ 0` on `d + 1` points. -/
lemma reduce_and_sort_simplex_n3 {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ (idx : Fin (d + 1) → Fin N) (p : Fin (d + 1) → ℝ),
      (∀ i, 0 ≤ p i) ∧
      (∑ i : Fin (d + 1), p i = 1) ∧
      (∀ i j : Fin (d + 1), i ≤ j → p j ≤ p i) ∧
      (∀ c : Fin d, ∑ i : Fin (d + 1), p i * (x (idx i) c - meanVec x c) = 0) ∧
      (∑ i : Fin (d + 1), p i * normSq (fun c => x (idx i) c - meanVec x c) ≤
        sqLoss x (meanVec x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let w0 : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  let y0 : Fin N → Fin d → ℝ := fun k c => x k c - meanVec x c
  have hw0_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w0 k :=
    fun _ _ => div_nonneg zero_le_one (le_of_lt hNpos)
  have hw0_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), w0 k = 1 := by
    simp [w0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNne]
  have hy0_zero : ∀ c : Fin d, ∑ k ∈ (Finset.univ : Finset (Fin N)), w0 k * y0 k c = 0 := by
    intro c
    simp only [w0, y0, one_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (N : ℝ) * meanVec x c = ∑ k : Fin N, x k c := by
      unfold meanVec; exact mul_div_cancel₀ _ hNne
    rw [hm, sub_self, mul_zero]
  have hV_obj : ∑ k ∈ (Finset.univ : Finset (Fin N)), w0 k * normSq (y0 k) ≤ sqLoss x (meanVec x) := by
    apply le_of_eq; unfold sqLoss normSq
    simp only [w0, y0, ← Finset.mul_sum, div_eq_inv_mul, mul_one]
  obtain ⟨s', p', _, hs'_card, hs'_nn, hs'_sum, hs'_mean, hs'_obj⟩ :=
    MathStudio.Lib.SupportReduction.exists_sparse_weights y0 (fun k => normSq (y0 k))
      (sqLoss x (meanVec x)) N Finset.univ w0 (by simp) hw0_nn hw0_sum hy0_zero hV_obj
  let e : Fin s'.card ≃ s' := s'.equivFin.symm
  let k0 : Fin N := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let idx₀ : Fin (d + 1) → Fin N := fun i => if h : i.1 < s'.card then (e ⟨i.1, h⟩).1 else k0
  let p₀ : Fin (d + 1) → ℝ := fun i => if h : i.1 < s'.card then p' (e ⟨i.1, h⟩).1 else 0
  have hsum_eq : ∀ F : Fin N → ℝ,
      ∑ i : Fin (d + 1), p₀ i * F (idx₀ i) = ∑ k ∈ s', p' k * F k := by
    intro F
    have hsub : ∑ i : Fin (d + 1), p₀ i * F (idx₀ i) =
        ∑ j : Fin s'.card, p' (e j).1 * F (e j).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (d + 1) => i.1 < s'.card)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ i.1 < s'.card),
          p₀ i * F (idx₀ i) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [p₀, (Finset.mem_filter.mp hi).2])
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin s'.card))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hs'_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi => by simp [p₀, idx₀, (Finset.mem_filter.mp hi).2])
    rw [hsub, Equiv.sum_comp e (fun k : s' => p' k.1 * F k.1)]
    exact Finset.sum_coe_sort s' (fun k => p' k * F k)
  have hp₀ : ∀ i, 0 ≤ p₀ i := fun i => by
    dsimp only [p₀]; split_ifs with h
    · exact hs'_nn _ (e ⟨i.1, h⟩).2
    · exact le_refl 0
  have hp₀_sum : ∑ i : Fin (d + 1), p₀ i = 1 := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simp only [mul_one] at h1; rw [h1, hs'_sum]
  have hcenter₀ : ∀ c : Fin d, ∑ i : Fin (d + 1), p₀ i * (x (idx₀ i) c - meanVec x c) = 0 := by
    intro c; have h1 := hsum_eq (fun k => y0 k c); dsimp only [y0] at h1; rw [h1]; exact hs'_mean c
  have hV₀ : ∑ i : Fin (d + 1), p₀ i * normSq (fun c => x (idx₀ i) c - meanVec x c) ≤ sqLoss x (meanVec x) := by
    have h1 := hsum_eq (fun k => normSq (y0 k)); dsimp only [y0] at h1; rw [h1]; exact hs'_obj
  -- Sort p₀ in descending order via `Tuple.sort (-p₀)`
  let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort (fun i => -p₀ i)
  refine ⟨fun i => idx₀ (σ i), fun i => p₀ (σ i), fun i => hp₀ (σ i), ?_, ?_, ?_, ?_⟩
  · rw [Equiv.sum_comp σ p₀]; exact hp₀_sum
  · intro i j hij
    have hmono := Tuple.monotone_sort (fun k => -p₀ k) hij
    simp only [Function.comp_apply] at hmono
    dsimp only [σ] at hmono ⊢; linarith
  · intro c
    rw [Equiv.sum_comp σ (fun k => p₀ k * (x (idx₀ k) c - meanVec x c))]
    exact hcenter₀ c
  · rw [Equiv.sum_comp σ (fun k => p₀ k * normSq (fun c => x (idx₀ k) c - meanVec x c))]
    exact hV₀

/-- Reduce an upper-bound goal `sqLoss x (tupleMean x I) ≤ (1 + ρ) * sqLoss x (meanVec x)` to
finding a 3-tuple on the sorted `(d + 1)`-point centered distribution achieving `≤ ρ * V`. -/
lemma upper_of_sorted_simplex {N d : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (x : Fin N → Fin d → ℝ)
    (hsolve : ∀ (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i j, i ≤ j → p j ≤ p i) →
      (∀ c, ∑ i, p i * y i c = 0) →
      ∃ J : Fin 3 → Fin (d + 1),
        normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i)) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤ (1 + ρ) * sqLoss x (meanVec x) := by
  obtain ⟨idx, p, hp, hp_sum, hsort, hcenter, hV⟩ := reduce_and_sort_simplex_n3 hN x
  let y : Fin (d + 1) → Fin d → ℝ := fun i c => x (idx i) c - meanVec x c
  obtain ⟨J, hJ⟩ := hsolve p y hp hp_sum hsort hcenter
  refine ⟨fun t => idx (J t), ?_⟩
  rw [sqLoss_decomp hN x (tupleMean x (fun t => idx (J t)))]
  have hdiff : ∀ c : Fin d, tupleMean x (fun t => idx (J t)) c - meanVec x c =
      (∑ t : Fin 3, y (J t) c) / 3 := by
    intro c
    unfold tupleMean; dsimp only [y]
    simp only [Fin.sum_univ_three, Nat.cast_ofNat]; ring
  have hnorm_eq : normSq (fun c => tupleMean x (fun t => idx (J t)) c - meanVec x c) =
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) := by
    unfold normSq; refine Finset.sum_congr rfl (fun c _ => by dsimp only; rw [hdiff c])
  rw [hnorm_eq]
  have hJ' : normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * sqLoss x (meanVec x) :=
    le_trans hJ (mul_le_mul_of_nonneg_left hV hρ_nn)
  linarith

/-! ### Section 1: All Three Exact Matching Lower Bounds (Theorems 2, 4, 6) -/

/-- Theorem 6 (Matching Regular-Simplex Lower Bound for all `d ≥ 6, n = 3`). -/
theorem mean_selection_dge6_n3_lower {d : ℕ} (hd : 6 ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin 3 → Fin N,
        ((4 * (d : ℝ) - 2) / (3 * (d : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (tupleMean x I) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let a : ℝ := (1 + Real.sqrt ((d : ℝ) + 1)) / (d : ℝ)
  have ha_sq : (d : ℝ) * a ^ 2 = 2 * a + 1 := by
    dsimp only [a]
    have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (le_of_lt hd1_pos)
    field_simp [ne_of_gt hd_pos]; nlinarith [hsq]
  let x : Fin (d + 1) → Fin d → ℝ :=
    fun k c => if k.1 < d then (if k.1 = c.1 then 1 else 0) else a
  have hmean : ∀ c : Fin d, meanVec x c = (1 + a) / ((d : ℝ) + 1) := by
    intro c; unfold meanVec
    have hsum : ∑ k : Fin (d + 1), x k c = 1 + a := by
      rw [Fin.sum_univ_castSucc]
      have hlast : x (Fin.last d) c = a := by simp [x]
      have hfirst : ∑ k : Fin d, x k.castSucc c = 1 := by
        have hrew : ∀ k : Fin d, x k.castSucc c = if k = c then (1 : ℝ) else 0 := fun k => by
          simp only [x, Fin.val_castSucc, k.2, ↓reduceIte, Fin.ext_iff]
        simp_rw [hrew]; simp
      rw [hfirst, hlast]
    rw [hsum, Nat.cast_add, Nat.cast_one]
  have hL : sqLoss x (meanVec x) = (d : ℝ) / ((d : ℝ) + 1) := by
    unfold sqLoss; simp_rw [hmean]; rw [Fin.sum_univ_castSucc]
    have hlast : ∑ c : Fin d, (x (Fin.last d) c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
        (d : ℝ) * (a - (1 + a) / ((d : ℝ) + 1)) ^ 2 := by
      have : ∀ c : Fin d, x (Fin.last d) c = a := fun _ => by simp [x]
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfirst_k : ∀ k : Fin d,
        ∑ c : Fin d, (x k.castSucc c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          (1 - (1 + a) / ((d : ℝ) + 1)) ^ 2 + ((d : ℝ) - 1) * ((1 + a) / ((d : ℝ) + 1)) ^ 2 := by
      intro k
      have hrew : ∀ c : Fin d,
          (x k.castSucc c - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
            ((1 + a) / ((d : ℝ) + 1)) ^ 2 + if c = k then (1 - 2 * ((1 + a) / ((d : ℝ) + 1))) else 0 := by
        intro c; by_cases hck : c = k
        · subst hck; simp only [x, Fin.val_castSucc, c.2, ↓reduceIte]; ring
        · have hne : k.1 ≠ c.1 := fun h => hck (Fin.ext h.symm)
          simp only [x, Fin.val_castSucc, k.2, ↓reduceIte, hne, hck]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hfirst_k, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_add, Nat.cast_one]
    have hnum : (d : ℝ) * ((1 - (1 + a) / ((d : ℝ) + 1)) ^ 2 +
          ((d : ℝ) - 1) * ((1 + a) / ((d : ℝ) + 1)) ^ 2) +
        (d : ℝ) * (a - (1 + a) / ((d : ℝ) + 1)) ^ 2 = (d : ℝ) := by
      field_simp [ne_of_gt hd1_pos]; nlinarith [ha_sq]
    rw [hnum]
  refine ⟨d + 1, x, by omega, by rw [hL]; exact div_pos hd_pos hd1_pos, ?_⟩
  intro I
  rw [sqLoss_decomp (by omega : 1 ≤ d + 1) x (tupleMean x I), hL]
  let cnt : Fin (d + 1) → ℕ := fun k => (Finset.univ.filter (fun t : Fin 3 => I t = k)).card
  have hcnt_sum : ∑ k : Fin (d + 1), cnt k = 3 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := I) (s := (Finset.univ : Finset (Fin 3)))
      (t := (Finset.univ : Finset (Fin (d + 1)))) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart; exact hpart.symm
  have hcnt_split : (∑ c : Fin d, (cnt c.castSucc : ℝ)) + (cnt (Fin.last d) : ℝ) = 3 := by
    have hR : (∑ k : Fin (d + 1), (cnt k : ℝ)) = 3 := by
      rw [← Nat.cast_sum, hcnt_sum]; norm_num
    rw [Fin.sum_univ_castSucc] at hR; exact hR
  have htm : ∀ c : Fin d, tupleMean x I c = ((cnt c.castSucc : ℝ) + (cnt (Fin.last d) : ℝ) * a) / 3 := by
    intro c; unfold tupleMean; rw [Nat.cast_ofNat]; congr 1
    have hrew : ∀ t : Fin 3, x (I t) c =
        (if I t = c.castSucc then (1 : ℝ) else 0) + (if I t = Fin.last d then a else 0) := by
      intro t; by_cases hlast : I t = Fin.last d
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
    have h1 : (∑ t : Fin 3, if I t = c.castSucc then (1 : ℝ) else 0) = (cnt c.castSucc : ℝ) := by simp [cnt]
    have h2 : (∑ t : Fin 3, if I t = Fin.last d then a else 0) = (cnt (Fin.last d) : ℝ) * a := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
  have hns : normSq (fun c => tupleMean x I c - meanVec x c) =
      ((∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - 9 / ((d : ℝ) + 1)) / 9 := by
    unfold normSq; simp_rw [htm, hmean]
    let μ : ℝ := 3 * (1 + a) / ((d : ℝ) + 1)
    have hstep : ∀ c : Fin d,
        (((cnt c.castSucc : ℝ) + (cnt (Fin.last d) : ℝ) * a) / 3 - (1 + a) / ((d : ℝ) + 1)) ^ 2 =
          ((cnt c.castSucc : ℝ) ^ 2 + 2 * ((cnt (Fin.last d) : ℝ) * a - μ) * (cnt c.castSucc : ℝ) +
            ((cnt (Fin.last d) : ℝ) * a - μ) ^ 2) / 9 := by
      intro c; dsimp only [μ]; field_simp [ne_of_gt hd1_pos]; ring
    simp_rw [hstep, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    have hnum_eq :
        (∑ c : Fin d, (cnt c.castSucc : ℝ) ^ 2) +
            2 * ((cnt (Fin.last d) : ℝ) * a - μ) * (∑ c : Fin d, (cnt c.castSucc : ℝ)) +
            (d : ℝ) * ((cnt (Fin.last d) : ℝ) * a - μ) ^ 2 =
          (∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - 9 / ((d : ℝ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      have hS : ∑ c : Fin d, (cnt c.castSucc : ℝ) = 3 - (cnt (Fin.last d) : ℝ) := by linarith
      rw [hS]; dsimp only [μ]
      let cd : ℝ := (cnt (Fin.last d) : ℝ)
      have hcross : 2 * (cd * a - 3 * (1 + a) / ((d : ℝ) + 1)) * (3 - cd) +
          (d : ℝ) * (cd * a - 3 * (1 + a) / ((d : ℝ) + 1)) ^ 2 = cd ^ 2 - 9 / ((d : ℝ) + 1) := by
        field_simp [ne_of_gt hd1_pos]
        calc (cd * a * ((d : ℝ) + 1) - 3 * (1 + a)) *
              (2 * ((d : ℝ) + 1) * (3 - cd) + (d : ℝ) * (cd * a * ((d : ℝ) + 1) - 3 * (1 + a)))
            = ((d : ℝ) * a ^ 2 - 2 * a - 1) * (cd * ((d : ℝ) + 1) - 3) ^ 2 +
                ((d : ℝ) + 1) * (cd ^ 2 * ((d : ℝ) + 1) - 9) := by ring
          _ = ((d : ℝ) + 1) * (cd ^ 2 * ((d : ℝ) + 1) - 9) := by rw [ha_sq]; ring
      linarith
    rw [hnum_eq]; ring
  rw [hns]
  have hsq_ge : (3 : ℝ) ≤ ∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2 := by
    have h1 : ∀ k : Fin (d + 1), (cnt k : ℝ) ≤ (cnt k : ℝ) ^ 2 := fun k => by
      have hk : cnt k ≤ cnt k * cnt k := Nat.le_mul_self (cnt k)
      have hkR : (cnt k : ℝ) ≤ ((cnt k * cnt k : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_mul, ← sq] at hkR; exact hkR
    calc (3 : ℝ) = ∑ k : Fin (d + 1), (cnt k : ℝ) := by rw [← Nat.cast_sum, hcnt_sum]; norm_num
      _ ≤ ∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2 := Finset.sum_le_sum (fun k _ => h1 k)
  have hlb : (3 - 9 / ((d : ℝ) + 1)) / 9 ≤
      ((∑ k : Fin (d + 1), (cnt k : ℝ) ^ 2) - 9 / ((d : ℝ) + 1)) / 9 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have halg : ((4 * (d : ℝ) - 2) / (3 * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + 1)) =
      (d : ℝ) / ((d : ℝ) + 1) + (3 - 9 / ((d : ℝ) + 1)) / 9 := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]; ring
  linarith

/-- Universal Hybrid-1 lower bound construction in `ℝ^d` (`d ≥ 4`, `n = 3`) for any integer
multiplicities `a ≥ 1, b ≥ 1` with `w = a / (a + d*b) < 1/2`. -/
lemma hybrid1_n3_lower_aux {d a b : ℕ} (hd : 4 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw_lt : 2 * a < a + d * b) :
    let N : ℕ := a + d * b
    let w : ℝ := (a : ℝ) / (N : ℝ)
    let s2 : ℝ := ((d : ℝ) - 3) / (3 * ((d : ℝ) - 1) * (1 - 2 * w))
    ∃ x : Fin N → Fin d → ℝ,
      sqLoss x (meanVec x) = (1 - w) * (1 + w * s2) ∧
      0 < sqLoss x (meanVec x) ∧
      ∀ I : Fin 3 → Fin N,
        ∃ k : ℕ, k ≤ 3 ∧
          ((1 - w) * (1 + w * s2) +
            (((k : ℝ) - 3 * w) ^ 2 * s2 +
              ((3 - (k : ℝ)) * ((d : ℝ) - 3 + (k : ℝ))) / ((d : ℝ) - 1)) / 9) ≤
            sqLoss x (tupleMean x I) := by
  intro N w s2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd3_pos : (0 : ℝ) < (d : ℝ) - 3 := by linarith
  have hN_posN : 1 ≤ N := by dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw_pos : 0 < w := div_pos (by exact_mod_cast (by omega : 0 < a)) hN_pos
  have hw_half : w < 1 / 2 := by
    dsimp only [w]; rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    have hlt : (2 * a : ℝ) < (N : ℝ) := by exact_mod_cast hw_lt
    linarith
  have h1m2w : 0 < 1 - 2 * w := by linarith
  have h1mw : 0 < 1 - w := by linarith
  have hs2_pos : 0 < s2 := by dsimp only [s2]; positivity
  -- Define `s = √s2`, `α = √(d/(d-1))`, `β = 1/√d`
  let s : ℝ := Real.sqrt s2
  let α : ℝ := Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))
  let β : ℝ := 1 / Real.sqrt (d : ℝ)
  have hs_sq : s ^ 2 = s2 := Real.sq_sqrt (le_of_lt hs2_pos)
  have hα_sq : α ^ 2 = (d : ℝ) / ((d : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = 1 / (d : ℝ) := by
    dsimp only [β]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  -- Base vertices: `y_0 = ((1 - w)*s*β) * 1`, `y_j = α*(e_j - (1/d)*1) - (w*s*β)*1` for `j : Fin d`
  let y0 : Fin d → ℝ := fun _ => (1 - w) * s * β
  let yB : Fin d → Fin d → ℝ := fun j c => α * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) - w * s * β
  -- Map `Fin N` into `a` copies of `y0` (`i < a`) and `b` copies of each `yB j` (`(i - a) / b`)
  let cls : Fin N → Option (Fin d) := fun i =>
    if h : i.1 < a then none else some ⟨(i.1 - a) / b, by
      have hi : i.1 < a + d * b := i.2
      have hsub : i.1 - a < b * d := by rw [Nat.mul_comm]; omega
      exact Nat.div_lt_of_lt_mul hsub⟩
  let x : Fin N → Fin d → ℝ := fun i =>
    match cls i with
    | none => y0
    | some j => yB j
  -- Exact fiber counts: `#{i | cls i = none} = a` and `#{i | cls i = some j} = b`
  have hcnt_none : (Finset.univ.filter (fun i : Fin N => cls i = none)).card = a := by
    have heq : Finset.univ.filter (fun i : Fin N => cls i = none) =
        Finset.univ.filter (fun i : Fin N => i.1 < a) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
      split_ifs with h <;> simp [h]
    rw [heq]
    have hbij : (Finset.univ.filter (fun i : Fin N => i.1 < a)).card = (Finset.univ : Finset (Fin a)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t _ => ⟨⟨t.1, by dsimp only [N]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcnt_some : ∀ j : Fin d, (Finset.univ.filter (fun i : Fin N => cls i = some j)).card = b := by
    intro j
    have hbij : (Finset.univ.filter (fun i : Fin N => cls i = some j)).card = (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij
        (fun i hi => ⟨(i.1 - a) % b, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          dsimp only [cls] at h1 h2
          by_cases hc1 : i₁.1 < a
          · simp only [hc1, ↓reduceDIte] at h1; simp at h1
          · by_cases hc2 : i₂.1 < a
            · simp only [hc2, ↓reduceDIte] at h2; simp at h2
            · simp only [hc1, ↓reduceDIte] at h1; simp only [hc2, ↓reduceDIte] at h2
              have hq1 : (i₁.1 - a) / b = j.1 := by simpa using congrArg Fin.val (Option.some.inj h1)
              have hq2 : (i₂.1 - a) / b = j.1 := by simpa using congrArg Fin.val (Option.some.inj h2)
              have hr : (i₁.1 - a) % b = (i₂.1 - a) % b := by simpa using congrArg Fin.val h
              have hsub : i₁.1 - a = i₂.1 - a := by
                have e1 := Nat.div_add_mod (i₁.1 - a) b
                have e2 := Nat.div_add_mod (i₂.1 - a) b
                rw [hq1, hr] at e1; rw [hq2] at e2; omega
              exact Fin.ext (by omega))
        (fun r _ => by
          have hlt : a + j.1 * b + r.1 < N := by
            dsimp only [N]
            have h1 : (j.1 + 1) * b ≤ d * b := Nat.mul_le_mul_right b (by omega)
            have h2 : j.1 * b + b = (j.1 + 1) * b := by ring
            omega
          refine ⟨⟨a + j.1 * b + r.1, hlt⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [cls]
            have hnot : ¬ (a + j.1 * b + r.1 < a) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only
            have hsub : a + j.1 * b + r.1 - a = r.1 + b * j.1 := by ring_nf; omega
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.2, zero_add]
          · apply Fin.ext; dsimp only
            have hsub : a + j.1 * b + r.1 - a = r.1 + b * j.1 := by ring_nf; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2])
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  -- Helper: sum of any function depending only on `cls i`
  have hsum_cls : ∀ f : Option (Fin d) → ℝ,
      ∑ i : Fin N, f (cls i) = (a : ℝ) * f none + (b : ℝ) * ∑ j : Fin d, f (some j) := by
    intro f
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Option (Fin d)))) (g := cls) (f := fun i => f (cls i))
      (fun _ _ => Finset.mem_univ _)
    rw [← hpart, Fintype.sum_option]
    have hnone : ∑ i ∈ Finset.univ.filter (fun i : Fin N => cls i = none), f (cls i) = (a : ℝ) * f none := by
      trans ∑ _i ∈ Finset.univ.filter (fun i : Fin N => cls i = none), f none
      · exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      · rw [Finset.sum_const, hcnt_none, nsmul_eq_mul]
    have hsome : ∀ j : Fin d,
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => cls i = some j), f (cls i) = (b : ℝ) * f (some j) := by
      intro j
      trans ∑ _i ∈ Finset.univ.filter (fun i : Fin N => cls i = some j), f (some j)
      · exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      · rw [Finset.sum_const, hcnt_some j, nsmul_eq_mul]
    rw [hnone]; simp_rw [hsome]; rw [← Finset.mul_sum]
  -- Exact zero mean: `meanVec x c = 0`
  have hmean : ∀ c : Fin d, meanVec x c = 0 := by
    intro c; unfold meanVec
    have hsum : ∑ i : Fin N, x i c = 0 := by
      have h1 := hsum_cls (fun o => match o with | none => y0 c | some j => yB j c)
      have hmatch : ∀ i : Fin N, x i c = match cls i with | none => y0 c | some j => yB j c := fun i => by
        dsimp only [x]; cases cls i <;> rfl
      simp_rw [hmatch]
      rw [h1]
      have hsumB : ∑ j : Fin d, yB j c = -(d : ℝ) * (w * s * β) := by
        dsimp only [yB]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hzero : 1 - (d : ℝ) * (1 / (d : ℝ)) = 0 := by field_simp [ne_of_gt hd_pos]; ring
        rw [hzero, mul_zero, zero_sub]; ring
      rw [hsumB]; dsimp only [y0, w]
      have hNcast : (N : ℝ) = (a : ℝ) + (d : ℝ) * (b : ℝ) := by dsimp only [N]; push_cast; ring
      field_simp [ne_of_gt hN_pos]; rw [hNcast]; ring
    rw [hsum, zero_div]
  -- Exact variance: `sqLoss x (meanVec x) = (1 - w) * (1 + w * s2)`
  have hL : sqLoss x (meanVec x) = (1 - w) * (1 + w * s2) := by
    unfold sqLoss; simp_rw [hmean, sub_zero]
    have hnorm0 : ∑ c : Fin d, (y0 c) ^ 2 = (1 - w) ^ 2 * s2 := by
      dsimp only [y0]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (d : ℝ) * ((1 - w) * s * β) ^ 2 = (1 - w) ^ 2 * s ^ 2 * ((d : ℝ) * β ^ 2) := by ring
        _ = (1 - w) ^ 2 * s2 := by rw [hs_sq, hβ_sq]; field_simp [ne_of_gt hd_pos]
    have hnormB : ∀ j : Fin d, ∑ c : Fin d, (yB j c) ^ 2 = 1 + w ^ 2 * s2 := by
      intro j; dsimp only [yB]
      have hrew : ∀ c : Fin d,
          (α * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) - w * s * β) ^ 2 =
            α ^ 2 * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 -
            2 * (w * s * β * α) * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) +
            (w * s * β) ^ 2 := fun c => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcross0 : ∑ c : Fin d, ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp [ne_of_gt hd_pos]; ring
      have hsqe : ∑ c : Fin d, ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 = ((d : ℝ) - 1) / (d : ℝ) := by
        have hstep : ∀ c : Fin d,
            ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 =
              (if j = c then (1 - 2 / (d : ℝ)) else 0) + (1 / (d : ℝ)) ^ 2 := by
          intro c; split_ifs <;> ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp [ne_of_gt hd_pos]; ring
      rw [hcross0, mul_zero, sub_zero, hsqe, hα_sq]
      have h1 : (d : ℝ) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / (d : ℝ)) = 1 := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      have h2 : (d : ℝ) * (w * s * β) ^ 2 = w ^ 2 * s2 := by
        calc (d : ℝ) * (w * s * β) ^ 2 = w ^ 2 * s ^ 2 * ((d : ℝ) * β ^ 2) := by ring
          _ = w ^ 2 * s2 := by rw [hs_sq, hβ_sq]; field_simp [ne_of_gt hd_pos]
      rw [h1, h2]
    have hsum_all := hsum_cls (fun o => ∑ c : Fin d, (match o with | none => y0 c | some j => yB j c) ^ 2)
    have hsum_eq : ∑ i : Fin N, ∑ c : Fin d, (x i c) ^ 2 =
        (a : ℝ) * ((1 - w) ^ 2 * s2) + (d : ℝ) * (b : ℝ) * (1 + w ^ 2 * s2) := by
      have hmatch : ∀ i : Fin N,
          ∑ c : Fin d, (x i c) ^ 2 =
            ∑ c : Fin d, (match cls i with | none => y0 c | some j => yB j c) ^ 2 := by
        intro i; refine Finset.sum_congr rfl (fun c _ => ?_)
        dsimp only [x]; cases cls i <;> rfl
      simp_rw [hmatch]
      rw [hsum_all, hnorm0]
      simp_rw [hnormB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq]
    have hdb : (d : ℝ) * (b : ℝ) / (N : ℝ) = 1 - w := by
      dsimp only [w]
      have hNcast : (N : ℝ) = (a : ℝ) + (d : ℝ) * (b : ℝ) := by dsimp only [N]; push_cast; ring
      field_simp [ne_of_gt hN_pos]; rw [hNcast]; ring
    calc ((a : ℝ) * ((1 - w) ^ 2 * s2) + (d : ℝ) * (b : ℝ) * (1 + w ^ 2 * s2)) / (N : ℝ)
        = ((a : ℝ) / (N : ℝ)) * ((1 - w) ^ 2 * s2) + ((d : ℝ) * (b : ℝ) / (N : ℝ)) * (1 + w ^ 2 * s2) := by ring
      _ = w * ((1 - w) ^ 2 * s2) + (1 - w) * (1 + w ^ 2 * s2) := by rw [hdb]
      _ = (1 - w) * (1 + w * s2) := by ring
  refine ⟨x, hL, by rw [hL]; positivity, ?_⟩
  intro I
  rw [sqLoss_decomp hN_posN x (tupleMean x I), hL]
  simp_rw [hmean, sub_zero]
  let k : ℕ := (Finset.univ.filter (fun t : Fin 3 => cls (I t) = none)).card
  let m : Fin d → ℕ := fun j => (Finset.univ.filter (fun t : Fin 3 => cls (I t) = some j)).card
  have hk_le : k ≤ 3 := by
    calc k ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
      _ = 3 := by simp
  have hm_sum : k + ∑ j : Fin d, m j = 3 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun t : Fin 3 => cls (I t))
      (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset (Option (Fin d))))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at hpart
    exact hpart.symm
  have hm_sumR : ∑ j : Fin d, (m j : ℝ) = 3 - (k : ℝ) := by
    have hR : (k : ℝ) + ∑ j : Fin d, (m j : ℝ) = 3 := by
      have : ((k + ∑ j : Fin d, m j : ℕ) : ℝ) = 3 := by rw [hm_sum]; norm_num
      push_cast at this; exact this
    linarith
  have htm : ∀ c : Fin d,
      3 * tupleMean x I c =
        ((k : ℝ) - 3 * w) * s * β + α * ((m c : ℝ) - (3 - (k : ℝ)) / (d : ℝ)) := by
    intro c; unfold tupleMean; rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 3)))
      (t := (Finset.univ : Finset (Option (Fin d)))) (g := fun t => cls (I t)) (f := fun t => x (I t) c)
      (fun _ _ => Finset.mem_univ _)
    rw [← hpart, Fintype.sum_option]
    have hnone : ∑ t ∈ Finset.univ.filter (fun t : Fin 3 => cls (I t) = none), x (I t) c = (k : ℝ) * y0 c := by
      trans ∑ _t ∈ Finset.univ.filter (fun t : Fin 3 => cls (I t) = none), y0 c
      · exact Finset.sum_congr rfl (fun t ht => by dsimp only [x]; rw [(Finset.mem_filter.mp ht).2])
      · rw [Finset.sum_const, nsmul_eq_mul]
    have hsome : ∀ j : Fin d,
        ∑ t ∈ Finset.univ.filter (fun t : Fin 3 => cls (I t) = some j), x (I t) c = (m j : ℝ) * yB j c := by
      intro j
      trans ∑ _t ∈ Finset.univ.filter (fun t : Fin 3 => cls (I t) = some j), yB j c
      · exact Finset.sum_congr rfl (fun t ht => by dsimp only [x]; rw [(Finset.mem_filter.mp ht).2])
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hnone]; simp_rw [hsome]
    dsimp only [y0, yB]
    have hB : ∑ j : Fin d, (m j : ℝ) * (α * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) - w * s * β) =
        α * ((m c : ℝ) - (3 - (k : ℝ)) / (d : ℝ)) - (3 - (k : ℝ)) * (w * s * β) := by
      have hrew : ∀ j : Fin d,
          (m j : ℝ) * (α * ((if j = c then (1 : ℝ) else 0) - 1 / (d : ℝ)) - w * s * β) =
            α * (if j = c then (m j : ℝ) else 0) - (α / (d : ℝ) + w * s * β) * (m j : ℝ) := by
        intro j; split_ifs <;> ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm_sumR]; ring
    rw [hB]; ring
  have hnorm_tm : 9 * normSq (tupleMean x I) =
      ((k : ℝ) - 3 * w) ^ 2 * s2 +
      ((d : ℝ) / ((d : ℝ) - 1)) * (∑ c : Fin d, (m c : ℝ) ^ 2) -
      (3 - (k : ℝ)) ^ 2 / ((d : ℝ) - 1) := by
    unfold normSq; rw [Finset.mul_sum]
    have hstep : ∀ c : Fin d, 9 * (tupleMean x I c) ^ 2 = (3 * tupleMean x I c) ^ 2 := fun c => by ring
    simp_rw [hstep, htm]
    have hexp : ∀ c : Fin d,
        (((k : ℝ) - 3 * w) * s * β + α * ((m c : ℝ) - (3 - (k : ℝ)) / (d : ℝ))) ^ 2 =
          (((k : ℝ) - 3 * w) * s * β) ^ 2 +
          2 * (((k : ℝ) - 3 * w) * s * β * α) * ((m c : ℝ) - (3 - (k : ℝ)) / (d : ℝ)) +
          α ^ 2 * ((m c : ℝ) ^ 2 - 2 * ((3 - (k : ℝ)) / (d : ℝ)) * (m c : ℝ) + ((3 - (k : ℝ)) / (d : ℝ)) ^ 2) :=
      fun c => by ring
    have hsum1 : ∑ c : Fin d, (((k : ℝ) - 3 * w) * s * β) ^ 2 = (d : ℝ) * (((k : ℝ) - 3 * w) * s * β) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum2 : ∑ c : Fin d, ((m c : ℝ) - (3 - (k : ℝ)) / (d : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hm_sumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hd_pos]; ring
    have hsum3 : ∑ c : Fin d, ((m c : ℝ) ^ 2 - 2 * ((3 - (k : ℝ)) / (d : ℝ)) * (m c : ℝ) + ((3 - (k : ℝ)) / (d : ℝ)) ^ 2) =
        (∑ c : Fin d, (m c : ℝ) ^ 2) - (3 - (k : ℝ)) ^ 2 / (d : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sumR,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hd_pos]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3, mul_zero, add_zero, hα_sq]
    have h1 : (d : ℝ) * (((k : ℝ) - 3 * w) * s * β) ^ 2 = ((k : ℝ) - 3 * w) ^ 2 * s2 := by
      calc (d : ℝ) * (((k : ℝ) - 3 * w) * s * β) ^ 2 = ((k : ℝ) - 3 * w) ^ 2 * s ^ 2 * ((d : ℝ) * β ^ 2) := by ring
        _ = ((k : ℝ) - 3 * w) ^ 2 * s2 := by rw [hs_sq, hβ_sq]; field_simp [ne_of_gt hd_pos]
    rw [h1]
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]; ring
  have hmsq_ge : 3 - (k : ℝ) ≤ ∑ c : Fin d, (m c : ℝ) ^ 2 := by
    rw [← hm_sumR]
    refine Finset.sum_le_sum (fun c _ => ?_)
    have h := Nat.le_mul_self (m c)
    have hR : (m c : ℝ) ≤ ((m c * m c : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, ← sq] at hR; exact hR
  refine ⟨k, hk_le, ?_⟩
  have h1 : ((k : ℝ) - 3 * w) ^ 2 * s2 + ((3 - (k : ℝ)) * ((d : ℝ) - 3 + (k : ℝ))) / ((d : ℝ) - 1) ≤
      9 * normSq (tupleMean x I) := by
    rw [hnorm_tm]
    have hmul := mul_le_mul_of_nonneg_left hmsq_ge (show 0 ≤ (d : ℝ) / ((d : ℝ) - 1) by positivity)
    have hid : ((d : ℝ) / ((d : ℝ) - 1)) * (3 - (k : ℝ)) - (3 - (k : ℝ)) ^ 2 / ((d : ℝ) - 1) =
        ((3 - (k : ℝ)) * ((d : ℝ) - 3 + (k : ℝ))) / ((d : ℝ) - 1) := by
      field_simp [ne_of_gt hd1_pos]; ring
    linarith
  linarith

/-- Rational approximation helper: for any `w* ∈ (1/4, 9/20)`, `d ≥ 4`, and `δ > 0`,
there exist `a, b ≥ 1` with `w = a / (a + d*b)` satisfying `|w - w*| ≤ δ` and `2*a < a + d*b`. -/
lemma exists_rat_weight_near {d : ℕ} (hd : 4 ≤ d) {wstar δ : ℝ}
    (hw_lo : 1 / 4 < wstar) (hw_hi : wstar < 9 / 20) (hδ : 0 < δ) :
    ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ 2 * a < a + d * b ∧
      |(a : ℝ) / ((a + d * b : ℕ) : ℝ) - wstar| ≤ δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1mw : 0 < 1 - wstar := by linarith
  -- Choose `b : ℕ` large enough that `1 / b < min (1/100) δ`
  obtain ⟨b0, hb0⟩ := exists_nat_gt (max (100 : ℝ) (1 / δ))
  let b : ℕ := b0 + 1
  have hb_pos : 1 ≤ b := by omega
  have hbR : max (100 : ℝ) (1 / δ) < (b : ℝ) := by
    have : (b0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : b0 < b)
    linarith
  have hb100 : (100 : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hbR
  have hbδ : 1 / δ < (b : ℝ) := lt_of_le_of_lt (le_max_right _ _) hbR
  let target : ℝ := (d : ℝ) * (b : ℝ) * wstar / (1 - wstar)
  have htarget_pos : 1 < target := by
    dsimp only [target]
    rw [one_lt_div h1mw]
    have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdb : (400 : ℝ) < (d : ℝ) * (b : ℝ) := by nlinarith
    nlinarith
  let a : ℕ := Nat.floor target
  have ha_le : (a : ℝ) ≤ target := Nat.floor_le (by linarith)
  have ha_gt : target - 1 < (a : ℝ) := by
    have := Nat.lt_floor_add_one target; linarith
  have ha1 : 1 ≤ a := by
    by_contra hlt; push Not at hlt
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.cast_zero] at ha_gt; linarith
  have hN_cast : ((a + d * b : ℕ) : ℝ) = (a : ℝ) + (d : ℝ) * (b : ℝ) := by push_cast; ring
  have hN_pos : (0 : ℝ) < (a : ℝ) + (d : ℝ) * (b : ℝ) := by positivity
  have hw_le : (a : ℝ) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) ≤ wstar := by
    rw [div_le_iff₀ hN_pos]
    have h1 : (a : ℝ) * (1 - wstar) ≤ (d : ℝ) * (b : ℝ) * wstar := by
      rwa [le_div_iff₀ h1mw] at ha_le
    linarith
  have hw_ge : wstar - (1 - wstar) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) ≤
      (a : ℝ) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) := by
    have h1 : (d : ℝ) * (b : ℝ) * wstar - (1 - wstar) ≤ (a : ℝ) * (1 - wstar) := by
      have h2 : target * (1 - wstar) = (d : ℝ) * (b : ℝ) * wstar := div_mul_cancel₀ _ (ne_of_gt h1mw)
      nlinarith
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith
  have h2a_lt : 2 * a < a + d * b := by
    have h1 : (a : ℝ) < (d : ℝ) * (b : ℝ) := by
      have : (a : ℝ) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) < 1 / 2 := by linarith
      rw [div_lt_div_iff₀ hN_pos (by norm_num)] at this; linarith
    have : a < d * b := by exact_mod_cast h1
    omega
  refine ⟨a, b, ha1, hb_pos, h2a_lt, ?_⟩
  rw [hN_cast, abs_le]
  have hdiff : (1 - wstar) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) ≤ δ := by
    have h1 : 1 / (b : ℝ) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have h2 := (div_lt_iff₀ hδ).mp hbδ; linarith
    have h2 : (1 - wstar) / ((a : ℝ) + (d : ℝ) * (b : ℝ)) ≤ 1 / (b : ℝ) := by
      rw [div_le_div_iff₀ hN_pos (by linarith)]
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith
    linarith
  constructor <;> linarith

/-- Pure-real Lipschitz helper for `d = 4, n = 3` Hybrid-1 lower bound (no Fin/Finset context). -/
lemma d4_hybrid_real_bound {w ε : ℝ} (hε : 0 < ε)
    (hw_abs : |w - (35 - 2 * Real.sqrt 13) / 69| ≤ min (1 / 100 : ℝ) (ε / 10))
    {k : ℕ} (hk_le : k ≤ 3) :
    let s2 : ℝ := ((4 : ℝ) - 3) / (3 * ((4 : ℝ) - 1) * (1 - 2 * w))
    ((47 - Real.sqrt 13) / 36 - ε) * ((1 - w) * (1 + w * s2)) ≤
      (1 - w) * (1 + w * s2) +
        (((k : ℝ) - 3 * w) ^ 2 * s2 +
          ((3 - (k : ℝ)) * ((4 : ℝ) - 3 + (k : ℝ))) / ((4 : ℝ) - 1)) / 9 := by
  intro s2
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13_lo : (36 / 10 : ℝ) < Real.sqrt 13 := by
    have h1 : (36 / 10 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have h13_hi : Real.sqrt 13 < (361 / 100 : ℝ) := by
    have h1 : (Real.sqrt 13) ^ 2 < (361 / 100 : ℝ) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  let wstar : ℝ := (35 - 2 * Real.sqrt 13) / 69
  have h100 : |w - wstar| ≤ 1 / 100 := le_trans hw_abs (min_le_left _ _)
  have heps : |w - wstar| ≤ ε / 10 := le_trans hw_abs (min_le_right _ _)
  have hw_lo : 38 / 100 ≤ w := by have := (abs_le.mp h100).1; dsimp only [wstar] at this; linarith
  have hw_hi : w ≤ 42 / 100 := by have := (abs_le.mp h100).2; dsimp only [wstar] at this; linarith
  have h1m2w : 0 < 1 - 2 * w := by linarith
  have h1m2w' : 1 - w * 2 ≠ 0 := by linarith
  have h1mw : 0 < 1 - w := by linarith
  have h9m17w : 0 < 9 - 17 * w := by linarith
  have h9m17w' : 9 - w * 17 ≠ 0 := by linarith
  have hs2_eq : s2 = 1 / (9 * (1 - 2 * w)) := by dsimp only [s2]; ring
  have hV_eq : (1 - w) * (1 + w * s2) = (1 - w) * (9 - 17 * w) / (9 * (1 - 2 * w)) := by
    rw [hs2_eq]; field_simp [ne_of_gt h1m2w, h1m2w']; ring
  have hk_rat : (9 * w ^ 2 - 30 * w + 13) / (81 * (1 - 2 * w)) ≤
      (((k : ℝ) - 3 * w) ^ 2 * s2 + ((3 - (k : ℝ)) * ((4 : ℝ) - 3 + (k : ℝ))) / ((4 : ℝ) - 1)) / 9 := by
    rw [hs2_eq]
    have h81 : (0 : ℝ) < 81 * (1 - 2 * w) := by linarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · have hrew : ((((0 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (9 * (1 - 2 * w))) +
          (3 - ((0 : ℕ) : ℝ)) * ((4 : ℝ) - 3 + ((0 : ℕ) : ℝ)) / ((4 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 18 * w + 9) / (81 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h81)
    · have hrew : ((((1 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (9 * (1 - 2 * w))) +
          (3 - ((1 : ℕ) : ℝ)) * ((4 : ℝ) - 3 + ((1 : ℕ) : ℝ)) / ((4 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 30 * w + 13) / (81 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]
    · have hrew : ((((2 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (9 * (1 - 2 * w))) +
          (3 - ((2 : ℕ) : ℝ)) * ((4 : ℝ) - 3 + ((2 : ℕ) : ℝ)) / ((4 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 30 * w + 13) / (81 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]
    · have hrew : ((((3 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (9 * (1 - 2 * w))) +
          (3 - ((3 : ℕ) : ℝ)) * ((4 : ℝ) - 3 + ((3 : ℕ) : ℝ)) / ((4 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 18 * w + 9) / (81 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h81)
  have hlip : (11 - Real.sqrt 13) / 36 - (9 * w ^ 2 - 30 * w + 13) / (9 * (1 - w) * (9 - 17 * w)) ≤ ε := by
    have hnum_eq :
        ((11 - Real.sqrt 13) / 36 - (9 * w ^ 2 - 30 * w + 13) / (9 * (1 - w) * (9 - 17 * w))) *
          (36 * (1 - w) * (9 - 17 * w)) =
          (151 - 17 * Real.sqrt 13) * (w - wstar) ^ 2 := by
      have h1 : ((11 - Real.sqrt 13) / 36 - (9 * w ^ 2 - 30 * w + 13) / (9 * (1 - w) * (9 - 17 * w))) *
          (36 * (1 - w) * (9 - 17 * w)) =
          (11 - Real.sqrt 13) * (1 - w) * (9 - 17 * w) - 4 * (9 * w ^ 2 - 30 * w + 13) := by
        field_simp [ne_of_gt h1mw, ne_of_gt h9m17w, h9m17w']; ring
      rw [h1]; dsimp only [wstar]
      have h2 : 69 ^ 2 * ((11 - Real.sqrt 13) * (1 - w) * (9 - 17 * w) - 4 * (9 * w ^ 2 - 30 * w + 13)) =
          (151 - 17 * Real.sqrt 13) * (69 * w - (35 - 2 * Real.sqrt 13)) ^ 2 := by
        have h13 : (Real.sqrt 13) ^ 3 = 13 * Real.sqrt 13 := by rw [pow_succ, hsq13]
        calc 69 ^ 2 * ((11 - Real.sqrt 13) * (1 - w) * (9 - 17 * w) - 4 * (9 * w ^ 2 - 30 * w + 13))
            = (151 - 17 * Real.sqrt 13) * (69 * w - (35 - 2 * Real.sqrt 13)) ^ 2 -
              (2984 - 4692 * w) * ((Real.sqrt 13) ^ 2 - 13) +
              68 * ((Real.sqrt 13) ^ 3 - 13 * Real.sqrt 13) := by ring
          _ = (151 - 17 * Real.sqrt 13) * (69 * w - (35 - 2 * Real.sqrt 13)) ^ 2 := by rw [hsq13, h13]; ring
      have h3 : (151 - 17 * Real.sqrt 13) * ((69 * w - (35 - 2 * Real.sqrt 13)) / 69) ^ 2 =
          (151 - 17 * Real.sqrt 13) * (69 * w - (35 - 2 * Real.sqrt 13)) ^ 2 / 69 ^ 2 := by ring
      have h4 : w - (35 - 2 * Real.sqrt 13) / 69 = (69 * w - (35 - 2 * Real.sqrt 13)) / 69 := by ring
      rw [h4, h3]; linarith
    have hsq_le : (w - wstar) ^ 2 ≤ (1 / 100 : ℝ) * (ε / 10) := by
      have h2 := mul_le_mul h100 heps (abs_nonneg _) (by norm_num)
      rwa [← sq, sq_abs] at h2
    have hden_ge : (35 : ℝ) ≤ 36 * (1 - w) * (9 - 17 * w) := by nlinarith only [hw_lo, hw_hi]
    have hprod_le : (151 - 17 * Real.sqrt 13) * (w - wstar) ^ 2 ≤ 35 * ε := by
      nlinarith only [h13_lo, hsq_le, hε]
    nlinarith only [hnum_eq, hprod_le, hden_ge, hε]
  have hV_pos : 0 < (1 - w) * (1 + w * s2) := by rw [hV_eq]; positivity
  have hprod_eq : ((9 * w ^ 2 - 30 * w + 13) / (9 * (1 - w) * (9 - 17 * w))) * ((1 - w) * (1 + w * s2)) =
      (9 * w ^ 2 - 30 * w + 13) / (81 * (1 - 2 * w)) := by
    rw [hV_eq]; field_simp [ne_of_gt h1mw, ne_of_gt h9m17w, h9m17w', ne_of_gt h1m2w, h1m2w']; ring
  have h1 : (47 - Real.sqrt 13) / 36 - ε ≤ 1 + (9 * w ^ 2 - 30 * w + 13) / (9 * (1 - w) * (9 - 17 * w)) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hV_pos)
  linarith

/-- Theorem 2 (Matching Irrational Lower Bound for `d = 4, n = 3`):
for every `ε > 0`, some finite multiset in `ℝ⁴` has worst-case ratio `≥ (47 - √13)/36 - ε`. -/
theorem mean_selection_d4_n3_lower :
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (x : Fin N → Fin 4 → ℝ),
        1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
        ∀ I : Fin 3 → Fin N,
          ((47 - Real.sqrt 13) / 36 - ε) * sqLoss x (meanVec x) ≤
            sqLoss x (tupleMean x I) := by
  intro ε hε
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13_lo : (36 / 10 : ℝ) < Real.sqrt 13 := by
    have h1 : (36 / 10 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have h13_hi : Real.sqrt 13 < (361 / 100 : ℝ) := by
    have h1 : (Real.sqrt 13) ^ 2 < (361 / 100 : ℝ) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  let wstar : ℝ := (35 - 2 * Real.sqrt 13) / 69
  let δ : ℝ := min (1 / 100 : ℝ) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨a, b, ha, hb, hw_lt, hw_near⟩ := exists_rat_weight_near (d := 4) (le_refl 4)
    (wstar := wstar) (δ := δ) (by dsimp only [wstar]; linarith) (by dsimp only [wstar]; linarith) hδ_pos
  obtain ⟨x, hL, hL_pos, hI_all⟩ := hybrid1_n3_lower_aux (d := 4) (le_refl 4) ha hb hw_lt
  refine ⟨a + 4 * b, x, by omega, hL_pos, ?_⟩
  intro I
  obtain ⟨k, hk_le, hk_bd⟩ := hI_all I
  rw [hL]
  exact le_trans (d4_hybrid_real_bound hε hw_near hk_le) hk_bd

/-- Pure-real Lipschitz helper for `d = 5, n = 3` Hybrid-1 lower bound (no Fin/Finset context). -/
lemma d5_hybrid_real_bound {w ε : ℝ} (hε : 0 < ε)
    (hw_abs : |w - (56 - 5 * Real.sqrt 10) / 111| ≤ min (1 / 100 : ℝ) (ε / 10))
    {k : ℕ} (hk_le : k ≤ 3) :
    let s2 : ℝ := ((5 : ℝ) - 3) / (3 * ((5 : ℝ) - 1) * (1 - 2 * w))
    ((61 - 2 * Real.sqrt 10) / 45 - ε) * ((1 - w) * (1 + w * s2)) ≤
      (1 - w) * (1 + w * s2) +
        (((k : ℝ) - 3 * w) ^ 2 * s2 +
          ((3 - (k : ℝ)) * ((5 : ℝ) - 3 + (k : ℝ))) / ((5 : ℝ) - 1)) / 9 := by
  intro s2
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h10_lo : (316 / 100 : ℝ) < Real.sqrt 10 := by
    have h1 : (316 / 100 : ℝ) ^ 2 < (Real.sqrt 10) ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have h10_hi : Real.sqrt 10 < (317 / 100 : ℝ) := by
    have h1 : (Real.sqrt 10) ^ 2 < (317 / 100 : ℝ) ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  let wstar : ℝ := (56 - 5 * Real.sqrt 10) / 111
  have h100 : |w - wstar| ≤ 1 / 100 := le_trans hw_abs (min_le_left _ _)
  have heps : |w - wstar| ≤ ε / 10 := le_trans hw_abs (min_le_right _ _)
  have hw_lo : 34 / 100 ≤ w := by have := (abs_le.mp h100).1; dsimp only [wstar] at this; linarith
  have hw_hi : w ≤ 38 / 100 := by have := (abs_le.mp h100).2; dsimp only [wstar] at this; linarith
  have h1m2w : 0 < 1 - 2 * w := by linarith
  have h1m2w' : 1 - w * 2 ≠ 0 := by linarith
  have h1mw : 0 < 1 - w := by linarith
  have h6m11w : 0 < 6 - 11 * w := by linarith
  have h6m11w' : 6 - w * 11 ≠ 0 := by linarith
  have hs2_eq : s2 = 1 / (6 * (1 - 2 * w)) := by
    dsimp only [s2]; field_simp [ne_of_gt h1m2w, h1m2w']; ring
  have hV_eq : (1 - w) * (1 + w * s2) = (1 - w) * (6 - 11 * w) / (6 * (1 - 2 * w)) := by
    rw [hs2_eq]; field_simp [ne_of_gt h1m2w, h1m2w']; ring
  have hk_rat : (9 * w ^ 2 - 24 * w + 10) / (54 * (1 - 2 * w)) ≤
      (((k : ℝ) - 3 * w) ^ 2 * s2 + ((3 - (k : ℝ)) * ((5 : ℝ) - 3 + (k : ℝ))) / ((5 : ℝ) - 1)) / 9 := by
    rw [hs2_eq]
    have h54 : (0 : ℝ) < 54 * (1 - 2 * w) := by linarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · have hrew : ((((0 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (6 * (1 - 2 * w))) +
          (3 - ((0 : ℕ) : ℝ)) * ((5 : ℝ) - 3 + ((0 : ℕ) : ℝ)) / ((5 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 18 * w + 9) / (54 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h54)
    · have hrew : ((((1 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (6 * (1 - 2 * w))) +
          (3 - ((1 : ℕ) : ℝ)) * ((5 : ℝ) - 3 + ((1 : ℕ) : ℝ)) / ((5 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 24 * w + 10) / (54 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]
    · have hrew : ((((2 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (6 * (1 - 2 * w))) +
          (3 - ((2 : ℕ) : ℝ)) * ((5 : ℝ) - 3 + ((2 : ℕ) : ℝ)) / ((5 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 24 * w + 10) / (54 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]
    · have hrew : ((((3 : ℕ) : ℝ) - 3 * w) ^ 2 * (1 / (6 * (1 - 2 * w))) +
          (3 - ((3 : ℕ) : ℝ)) * ((5 : ℝ) - 3 + ((3 : ℕ) : ℝ)) / ((5 : ℝ) - 1)) / 9 =
          (9 * w ^ 2 - 18 * w + 9) / (54 * (1 - 2 * w)) := by
        push_cast; field_simp [ne_of_gt h1m2w, h1m2w']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h54)
  have hlip : (16 - 2 * Real.sqrt 10) / 45 - (9 * w ^ 2 - 24 * w + 10) / (9 * (1 - w) * (6 - 11 * w)) ≤ ε := by
    have hnum_eq :
        ((16 - 2 * Real.sqrt 10) / 45 - (9 * w ^ 2 - 24 * w + 10) / (9 * (1 - w) * (6 - 11 * w))) *
          (45 * (1 - w) * (6 - 11 * w)) =
          (131 - 22 * Real.sqrt 10) * (w - wstar) ^ 2 := by
      have h1 : ((16 - 2 * Real.sqrt 10) / 45 - (9 * w ^ 2 - 24 * w + 10) / (9 * (1 - w) * (6 - 11 * w))) *
          (45 * (1 - w) * (6 - 11 * w)) =
          (16 - 2 * Real.sqrt 10) * (1 - w) * (6 - 11 * w) - 5 * (9 * w ^ 2 - 24 * w + 10) := by
        field_simp [ne_of_gt h1mw, ne_of_gt h6m11w, h6m11w']; ring
      rw [h1]; dsimp only [wstar]
      have h2 : 111 ^ 2 * ((16 - 2 * Real.sqrt 10) * (1 - w) * (6 - 11 * w) - 5 * (9 * w ^ 2 - 24 * w + 10)) =
          (131 - 22 * Real.sqrt 10) * (111 * w - (56 - 5 * Real.sqrt 10)) ^ 2 := by
        have h10 : (Real.sqrt 10) ^ 3 = 10 * Real.sqrt 10 := by rw [pow_succ, hsq10]
        calc 111 ^ 2 * ((16 - 2 * Real.sqrt 10) * (1 - w) * (6 - 11 * w) - 5 * (9 * w ^ 2 - 24 * w + 10))
            = (131 - 22 * Real.sqrt 10) * (111 * w - (56 - 5 * Real.sqrt 10)) ^ 2 -
              (15595 - 24420 * w) * ((Real.sqrt 10) ^ 2 - 10) +
              550 * ((Real.sqrt 10) ^ 3 - 10 * Real.sqrt 10) := by ring
          _ = (131 - 22 * Real.sqrt 10) * (111 * w - (56 - 5 * Real.sqrt 10)) ^ 2 := by rw [hsq10, h10]; ring
      have h3 : (131 - 22 * Real.sqrt 10) * ((111 * w - (56 - 5 * Real.sqrt 10)) / 111) ^ 2 =
          (131 - 22 * Real.sqrt 10) * (111 * w - (56 - 5 * Real.sqrt 10)) ^ 2 / 111 ^ 2 := by ring
      have h4 : w - (56 - 5 * Real.sqrt 10) / 111 = (111 * w - (56 - 5 * Real.sqrt 10)) / 111 := by ring
      rw [h4, h3]; linarith
    have hsq_le : (w - wstar) ^ 2 ≤ (1 / 100 : ℝ) * (ε / 10) := by
      have h2 := mul_le_mul h100 heps (abs_nonneg _) (by norm_num)
      rwa [← sq, sq_abs] at h2
    have hden_ge : (40 : ℝ) ≤ 45 * (1 - w) * (6 - 11 * w) := by nlinarith only [hw_lo, hw_hi]
    have hprod_le : (131 - 22 * Real.sqrt 10) * (w - wstar) ^ 2 ≤ 40 * ε := by
      nlinarith only [h10_lo, hsq_le, hε]
    nlinarith only [hnum_eq, hprod_le, hden_ge, hε]
  have hV_pos : 0 < (1 - w) * (1 + w * s2) := by rw [hV_eq]; positivity
  have hprod_eq : ((9 * w ^ 2 - 24 * w + 10) / (9 * (1 - w) * (6 - 11 * w))) * ((1 - w) * (1 + w * s2)) =
      (9 * w ^ 2 - 24 * w + 10) / (54 * (1 - 2 * w)) := by
    rw [hV_eq]; field_simp [ne_of_gt h1mw, ne_of_gt h6m11w, h6m11w', ne_of_gt h1m2w, h1m2w']; ring
  have h1 : (61 - 2 * Real.sqrt 10) / 45 - ε ≤ 1 + (9 * w ^ 2 - 24 * w + 10) / (9 * (1 - w) * (6 - 11 * w)) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hV_pos)
  linarith

/-- Theorem 4 (Matching Irrational Lower Bound for `d = 5, n = 3`):
for every `ε > 0`, some finite multiset in `ℝ⁵` has worst-case ratio `≥ (61 - 2√10)/45 - ε`. -/
theorem mean_selection_d5_n3_lower :
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (x : Fin N → Fin 5 → ℝ),
        1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
        ∀ I : Fin 3 → Fin N,
          ((61 - 2 * Real.sqrt 10) / 45 - ε) * sqLoss x (meanVec x) ≤
            sqLoss x (tupleMean x I) := by
  intro ε hε
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h10_lo : (316 / 100 : ℝ) < Real.sqrt 10 := by
    have h1 : (316 / 100 : ℝ) ^ 2 < (Real.sqrt 10) ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have h10_hi : Real.sqrt 10 < (317 / 100 : ℝ) := by
    have h1 : (Real.sqrt 10) ^ 2 < (317 / 100 : ℝ) ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  let wstar : ℝ := (56 - 5 * Real.sqrt 10) / 111
  let δ : ℝ := min (1 / 100 : ℝ) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨a, b, ha, hb, hw_lt, hw_near⟩ := exists_rat_weight_near (d := 5) (by omega)
    (wstar := wstar) (δ := δ) (by dsimp only [wstar]; linarith) (by dsimp only [wstar]; linarith) hδ_pos
  obtain ⟨x, hL, hL_pos, hI_all⟩ := hybrid1_n3_lower_aux (d := 5) (by omega) ha hb hw_lt
  refine ⟨a + 5 * b, x, by omega, hL_pos, ?_⟩
  intro I
  obtain ⟨k, hk_le, hk_bd⟩ := hI_all I
  rw [hL]
  exact le_trans (d5_hybrid_real_bound hε hw_near hk_le) hk_bd

/-! ### Section 2: Universal Heavy-Weight Lemmas 1–5 & Theorem 1 (`d = 4, n = 3`) -/

/-- Lemma 1 (Upward Star for `n = 3`): if `p 0 ≥ 4/9` or `p 1 ≥ 2/9`, achieve `ρ = 1/5`. -/
lemma lemma1_upward_star {d : ℕ} (hd : 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hheavy : 4 / 9 ≤ p ⟨0, by omega⟩ ∨ 2 / 9 ≤ p ⟨1, by omega⟩) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 5 : ℝ) * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  rcases hheavy with hp0 | hp1
  · -- Branch 1a: p 0 ≥ 4/9. Put W(0,0,0) = p0 - 4/9, W(0,0,j) = p_j (j ≠ 0).
    let W : Option (Fin (d + 1)) → ℝ := fun o =>
      match o with
      | none => p i0 - 4 / 9
      | some j => if j = i0 then 0 else p j
    let trip : Option (Fin (d + 1)) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
      match o with
      | none => (i0, i0, i0)
      | some j => (i0, i0, j)
    have hW_nn : ∀ k, 0 ≤ W k := by
      intro k; cases k with
      | none => dsimp only [W]; linarith
      | some j =>
        dsimp only [W]; split_ifs
        · exact le_refl 0
        · exact hp j
    have hZ : ∑ k, W k = 5 / 9 := by
      rw [Fintype.sum_option]; dsimp only [W]
      have hsub : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) = 1 - p i0 := by
        have h1 : ∑ j : Fin (d + 1), p j = p i0 + ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) := by
          have hrew : ∀ j, p j = (if j = i0 then p j else 0) + (if j = i0 then 0 else p j) := fun j => by split_ifs <;> ring
          conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
        linarith
      linarith
    have havg : ∑ k, W k * normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2 ≤
        (∑ k, W k) * ((1 / 5 : ℝ) * ∑ i, p i * normSq (y i)) := by
      rw [hZ, Fintype.sum_option]; dsimp only [W, trip, normSq3, normSq]
      have hcoord : ∀ c : Fin d,
          (p i0 - 4 / 9) * ((y i0 c + y i0 c + y i0 c) / 3) ^ 2 +
            ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := by
        intro c
        have hsum_j : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
            (∑ j : Fin (d + 1), p j * ((2 * y i0 c + y j c) / 3) ^ 2) - p i0 * (y i0 c) ^ 2 := by
          have hrew : ∀ j, p j * ((2 * y i0 c + y j c) / 3) ^ 2 =
              (if j = i0 then p j * ((2 * y i0 c + y j c) / 3) ^ 2 else 0) +
              (if j = i0 then (0 : ℝ) else p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 := by
            intro j; split_ifs <;> ring
          have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrew j)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0] at hs
          simp only [Finset.mem_univ, ↓reduceIte] at hs
          have h1 : p i0 * ((2 * y i0 c + y i0 c) / 3) ^ 2 = p i0 * (y i0 c) ^ 2 := by ring
          linarith
        rw [hsum_j]
        have hexp : ∑ j : Fin (d + 1), p j * ((2 * y i0 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * (4 * (y i0 c) ^ 2 * (∑ j, p j) + 4 * y i0 c * (∑ j, p j * y j c) +
              ∑ j, p j * (y j c) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hexp, hp_sum, hcenter c]; ring
      have htot := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hcoord c)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      have hcomm1 : ∑ c : Fin d, ∑ j : Fin (d + 1),
          (if j = i0 then (0 : ℝ) else p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
          ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) *
            ∑ c : Fin d, ((y i0 c + y i0 c + y j c) / 3) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      have hcomm2 : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 =
          ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      rw [hcomm1, hcomm2] at htot; linarith
    exact exists_fin3_of_weighted_triples y W trip hW_nn (by linarith) havg
  · -- Branch 1b: p 1 ≥ 2/9 (hence p 0 ≥ p 1 ≥ 2/9). W(0,0,1) = p0 - 2/9, W(0,1,1) = p1 - 2/9, W(0,1,j) = p_j (j ∉ {0,1}).
    have hp0_ge : 2 / 9 ≤ p i0 := le_trans hp1 (hsort i0 i1 (Fin.mk_le_mk.mpr (by omega)))
    let W : Bool ⊕ Fin (d + 1) → ℝ := fun o =>
      match o with
      | Sum.inl false => p i0 - 2 / 9
      | Sum.inl true => p i1 - 2 / 9
      | Sum.inr j => if j = i0 ∨ j = i1 then 0 else p j
    let trip : Bool ⊕ Fin (d + 1) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
      match o with
      | Sum.inl false => (i0, i0, i1)
      | Sum.inl true => (i0, i1, i1)
      | Sum.inr j => (i0, i1, j)
    have hW_nn : ∀ k, 0 ≤ W k := by
      intro k; rcases k with b | j
      · cases b <;> dsimp only [W] <;> linarith
      · dsimp only [W]; split_ifs
        · exact le_refl 0
        · exact hp j
    have hZ : ∑ k, W k = 5 / 9 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]; dsimp only [W]
      have htail : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) = 1 - p i0 - p i1 := by
        have h1 : ∑ j : Fin (d + 1), p j =
            p i0 + p i1 + ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) := by
          have hrew : ∀ j : Fin (d + 1),
              p j = (if j = i0 then p j else 0) + (if j = i1 then p j else 0) +
                (if j = i0 ∨ j = i1 then 0 else p j) := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01]
            · by_cases h1 : j = i1
              · subst h1; simp [h0]
              · simp [h0, h1]
          conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0 p, Finset.sum_ite_eq' Finset.univ i1 p]
          simp
        linarith
      linarith
    have havg : ∑ k, W k * normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2 ≤
        (∑ k, W k) * ((1 / 5 : ℝ) * ∑ i, p i * normSq (y i)) := by
      rw [hZ, Fintype.sum_sum_type, Fintype.sum_bool]; dsimp only [W, trip, normSq3, normSq]
      have hcoord : ∀ c : Fin d,
          (p i1 - 2 / 9) * ((y i0 c + y i1 c + y i1 c) / 3) ^ 2 +
          (p i0 - 2 / 9) * ((y i0 c + y i0 c + y i1 c) / 3) ^ 2 +
          ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 ≤
          (1 / 9 : ℝ) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := by
        intro c
        have htail : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 =
            (∑ j : Fin (d + 1), p j * ((y i0 c + y i1 c + y j c) / 3) ^ 2) -
              p i0 * ((y i0 c + y i1 c + y i0 c) / 3) ^ 2 -
              p i1 * ((y i0 c + y i1 c + y i1 c) / 3) ^ 2 := by
          have hrew : ∀ j : Fin (d + 1),
              p j * ((y i0 c + y i1 c + y j c) / 3) ^ 2 =
                (if j = i0 then p j * ((y i0 c + y i1 c + y j c) / 3) ^ 2 else 0) +
                (if j = i1 then p j * ((y i0 c + y i1 c + y j c) / 3) ^ 2 else 0) +
                (if j = i0 ∨ j = i1 then 0 else p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01]
            · by_cases h1 : j = i1
              · subst h1; simp [h0]
              · simp [h0, h1]
          have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrew j)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1] at hsum
          simp only [Finset.mem_univ, ↓reduceIte] at hsum; linarith
        rw [htail]
        have hexp : ∑ j : Fin (d + 1), p j * ((y i0 c + y i1 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * ((y i0 c + y i1 c) ^ 2 * (∑ j, p j) +
              2 * (y i0 c + y i1 c) * (∑ j, p j * y j c) + ∑ j, p j * (y j c) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hexp, hp_sum, hcenter c]
        nlinarith [sq_nonneg (y i0 c - y i1 c)]
      have htot := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hcoord c)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      have hcomm1 : ∑ c : Fin d, ∑ j : Fin (d + 1),
          (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 =
          ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) *
            ∑ c : Fin d, ((y i0 c + y i1 c + y j c) / 3) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      have hcomm2 : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 =
          ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      rw [hcomm1, hcomm2] at htot; linarith
    exact exists_fin3_of_weighted_triples y W trip hW_nn (by linarith) havg

/-- Lemma 2 (Exact 4-Weight `|A| = 2` Dual, all `d ≥ 4`):
if `p 0 < 4/9`, `1/6 ≤ p 1 < 2/9`, and `4/9 ≤ p 0 + p 1`, achieve `ρ = 1/5`. -/
lemma lemma2_A2 {d : ℕ} (hd : 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lt : p ⟨0, by omega⟩ < 4 / 9) (hp1_lo : 1 / 6 ≤ p ⟨1, by omega⟩)
    (hp1_hi : p ⟨1, by omega⟩ < 2 / 9) (hS_ge : 4 / 9 ≤ p ⟨0, by omega⟩ + p ⟨1, by omega⟩) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 5 : ℝ) * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let p0 := p i0; let p1 := p i1; let S := p0 + p1
  have h1mS : 0 < 1 - S := by dsimp only [S, p0, p1]; linarith
  have h2m3S : 0 < 2 - 3 * S := by dsimp only [S, p0, p1]; linarith
  let D : ℝ := (1 - S) * (2 - 3 * S)
  have hD_pos : 0 < D := mul_pos h1mS h2m3S
  let w01 : ℝ := (4 - 9 * p0) * (4 - 3 * p0 - 9 * p1) / (9 * D)
  let u0 : ℝ := (8 - 3 * p0 - 42 * p1 + 54 * p1 ^ 2) / (18 * D)
  let u1 : ℝ := (4 - 9 * p0) * (6 * p1 - 1) / (18 * D)
  let U01 : ℝ := S - 4 / 9
  have hw01_nn : 0 ≤ w01 := by
    dsimp only [w01, p0, p1]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hu0_nn : 0 ≤ u0 := by
    dsimp only [u0, p0, p1]
    refine div_nonneg ?_ (by positivity)
    have hid : 8 - 3 * p i0 - 42 * p i1 + 54 * (p i1) ^ 2 =
        3 * (4 / 9 - p i0) + (2 / 3 : ℝ) * (2 - 9 * p i1) * (5 - 9 * p i1) := by ring
    rw [hid]; nlinarith
  have hu1_nn : 0 ≤ u1 := by
    dsimp only [u1, p0, p1]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hU01_nn : 0 ≤ U01 := by dsimp only [U01, S, p0, p1]; linarith
  have hsum1 : w01 + u0 + u1 = 1 := by
    apply mul_left_cancel₀ (show 18 * D ≠ 0 by positivity)
    dsimp only [w01, u0, u1]
    have h1 : 18 * D * ((4 - 9 * p0) * (4 - 3 * p0 - 9 * p1) / (9 * D) +
        (8 - 3 * p0 - 42 * p1 + 54 * p1 ^ 2) / (18 * D) +
        (4 - 9 * p0) * (6 * p1 - 1) / (18 * D)) =
        2 * (4 - 9 * p0) * (4 - 3 * p0 - 9 * p1) +
        (8 - 3 * p0 - 42 * p1 + 54 * p1 ^ 2) +
        (4 - 9 * p0) * (6 * p1 - 1) := by
      field_simp [ne_of_gt hD_pos]; ring
    rw [h1]; dsimp only [D, S]; ring
  let W : Unit ⊕ (Fin 3 × Fin (d + 1)) → ℝ := fun o =>
    match o with
    | Sum.inl () => U01
    | Sum.inr (t, j) =>
      if j = i0 ∨ j = i1 then 0 else
        (if t = 0 then w01 else if t = 1 then u0 else u1) * p j
  let trip : Unit ⊕ (Fin 3 × Fin (d + 1)) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
    match o with
    | Sum.inl () => (i0, i0, i1)
    | Sum.inr (t, j) => if t = 0 then (i0, i1, j) else if t = 1 then (i0, i0, j) else (i1, i1, j)
  have hW_nn : ∀ k, 0 ≤ W k := by
    intro k; rcases k with ⟨⟩ | ⟨t, j⟩
    · exact hU01_nn
    · dsimp only [W]; split_ifs
      · exact le_refl 0
      · exact mul_nonneg hw01_nn (hp j)
      · exact mul_nonneg hu0_nn (hp j)
      · exact mul_nonneg hu1_nn (hp j)
  have htail_p : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) = 1 - S := by
    have h1 : ∑ j : Fin (d + 1), p j =
        p i0 + p i1 + ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) := by
      have hrew : ∀ j : Fin (d + 1),
          p j = (if j = i0 then p j else 0) + (if j = i1 then p j else 0) +
            (if j = i0 ∨ j = i1 then 0 else p j) := by
        intro j; by_cases h0 : j = i0
        · subst h0; simp [h01]
        · by_cases h1 : j = i1
          · subst h1; simp [h0]
          · simp [h0, h1]
      conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ i0 p, Finset.sum_ite_eq' Finset.univ i1 p]; simp
    dsimp only [S, p0, p1]; linarith
  have hZ : ∑ k, W k = 5 / 9 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_three]
    dsimp only [W]
    have hpull : ∀ c : ℝ,
        ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else c * p j) = c * (1 - S) := by
      intro c; rw [← htail_p, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
    have h0 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else w01 * p j) = w01 * (1 - S) := hpull w01
    have h1 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u0 * p j) = u0 * (1 - S) := hpull u0
    have h2 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u1 * p j) = u1 * (1 - S) := hpull u1
    simp only [↓reduceIte, Fin.reduceEq]
    rw [h0, h1, h2]
    calc U01 + (w01 * (1 - S) + u0 * (1 - S) + u1 * (1 - S))
        = U01 + (w01 + u0 + u1) * (1 - S) := by ring
      _ = (S - 4 / 9) + 1 * (1 - S) := by rw [hsum1]
      _ = 5 / 9 := by ring
  have havg : ∑ k, W k * normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2 ≤
      (∑ k, W k) * ((1 / 5 : ℝ) * ∑ i, p i * normSq (y i)) := by
    rw [hZ, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_three]
    dsimp only [W, trip, normSq3, normSq]
    simp only [↓reduceIte, Fin.reduceEq]
    have hcoord : ∀ c : Fin d,
        U01 * ((y i0 c + y i0 c + y i1 c) / 3) ^ 2 +
        ((∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else w01 * p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2) +
         (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u0 * p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2) +
         (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u1 * p j) * ((y i1 c + y i1 c + y j c) / 3) ^ 2)) =
        (1 / 9 : ℝ) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := by
      intro c
      have htail_y : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * y j c =
          -(p0 * y i0 c + p1 * y i1 c) := by
        have h1 : ∑ j : Fin (d + 1), p j * y j c =
            p i0 * y i0 c + p i1 * y i1 c +
              ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * y j c := by
          have hrew : ∀ j : Fin (d + 1),
              p j * y j c = (if j = i0 then p j * y j c else 0) + (if j = i1 then p j * y j c else 0) +
                (if j = i0 ∨ j = i1 then 0 else p j) * y j c := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01]
            · by_cases h1 : j = i1
              · subst h1; simp [h0]
              · simp [h0, h1]
          conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1]; simp
        dsimp only [p0, p1]; linarith [hcenter c]
      have htail_sq : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * (y j c) ^ 2 =
          (∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 := by
        have h1 : ∑ j : Fin (d + 1), p j * (y j c) ^ 2 =
            p i0 * (y i0 c) ^ 2 + p i1 * (y i1 c) ^ 2 +
              ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * (y j c) ^ 2 := by
          have hrew : ∀ j : Fin (d + 1),
              p j * (y j c) ^ 2 = (if j = i0 then p j * (y j c) ^ 2 else 0) +
                (if j = i1 then p j * (y j c) ^ 2 else 0) +
                (if j = i0 ∨ j = i1 then 0 else p j) * (y j c) ^ 2 := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01]
            · by_cases h1 : j = i1
              · subst h1; simp [h0]
              · simp [h0, h1]
          conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1]; simp
        dsimp only [p0, p1]; linarith
      have hexp_tail : ∀ a0 b0 : ℝ,
          ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((a0 + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * (a0 ^ 2 * (1 - S) - 2 * a0 * (p0 * y i0 c + p1 * y i1 c) +
              ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2)) := by
        intro a0 _
        rw [← htail_p, ← htail_sq]
        have h1 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((a0 + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * (a0 ^ 2 * (∑ j, if j = i0 ∨ j = i1 then (0 : ℝ) else p j) +
              2 * a0 * (∑ j, (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * y j c) +
              ∑ j, (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * (y j c) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [h1, htail_y]; ring
      have hs0 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else w01 * p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 =
          w01 * ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      have hs1 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u0 * p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
          u0 * ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * (((y i0 c + y i0 c) + y j c) / 3) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      have hs2 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else u1 * p j) * ((y i1 c + y i1 c + y j c) / 3) ^ 2 =
          u1 * ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 then (0 : ℝ) else p j) * (((y i1 c + y i1 c) + y j c) / 3) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      rw [hs0, hs1, hs2, hexp_tail (y i0 c + y i1 c) 0, hexp_tail (y i0 c + y i0 c) 0,
        hexp_tail (y i1 c + y i1 c) 0]
      apply mul_left_cancel₀ (show 18 * D ≠ 0 by positivity)
      dsimp only [w01, u0, u1, U01]
      have hclear : ∀ x1 x2 x3 : ℝ,
          18 * D * (x1 / (9 * D) * x2 + x3) = 2 * x1 * x2 + 18 * D * x3 := fun x1 x2 x3 => by
        field_simp [ne_of_gt hD_pos]; ring
      field_simp [ne_of_gt hD_pos]; dsimp only [D, S]; ring
    have htot := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hcoord c)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have hcomm_fn : ∀ (f : Fin (d + 1) → ℝ) (g : Fin (d + 1) → Fin d → ℝ),
        ∑ c : Fin d, ∑ j : Fin (d + 1), f j * g j c =
          ∑ j : Fin (d + 1), f j * ∑ c : Fin d, g j c := fun f g => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    rw [hcomm_fn, hcomm_fn, hcomm_fn, hcomm_fn] at htot
    linarith
  exact exists_fin3_of_weighted_triples y W trip hW_nn (by linarith) havg

/-- Core Capped/Uncapped Pin-0 + Pair quadratic identity (shared by Lemmas 3 and 6!).
For ANY `A > 0` and `q : Fin (d + 1) → ℝ` with `q 0 = 0`, `0 ≤ q j`, `(1 - 6 p j) q j ≤ p j`,
and `2 (1 - 2 p 0 - 2 p j) q j ≤ A p j`, placing weights `W(0,0,j) = (A p j - 2(1 - 2p0 - 2pj) q j)/4`
and `W(0,j,k) = (q j p k + q k p j)/2` (summed over all ordered `j ≠ k`, `j, k ≠ 0`) achieves
`≤ ((A/4 + Q + 1/2) / (9 * ((1 - p0)*A/4 + Q/2))) * V` whenever `g1(A) ≥ 0`. -/
lemma pin0_general_identity {d : ℕ} (hd : 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (A : ℝ) (q : Fin (d + 1) → ℝ) (ρ : ℝ)
    (hA_pos : 0 < A) (hp0_lt1 : p ⟨0, by omega⟩ < 1)
    (hq0 : q ⟨0, by omega⟩ = 0) (hq_nn : ∀ j, 0 ≤ q j)
    (hq_cap1 : ∀ j, j ≠ ⟨0, by omega⟩ → (1 - 6 * p j) * q j ≤ p j)
    (hq_cap2 : ∀ j, j ≠ ⟨0, by omega⟩ → 2 * (1 - 2 * p ⟨0, by omega⟩ - 2 * p j) * q j ≤ A * p j)
    (hg1 : 0 ≤ p ⟨0, by omega⟩ / 2 + (∑ j : Fin (d + 1), (1 - 3 * p j) * q j) -
        (4 - 9 * p ⟨0, by omega⟩) / 4 * A)
    (hg2 : 0 ≤ (9 * ρ * (1 - p ⟨0, by omega⟩) - 1) * A +
        (18 * ρ - 4) * (∑ j : Fin (d + 1), q j) - 2) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  have hqi0 : q i0 = 0 := hq0
  let p0 := p i0
  let Q : ℝ := ∑ j : Fin (d + 1), q j
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg (fun j _ => hq_nn j)
  let u : Fin (d + 1) → ℝ := fun j =>
    if j = i0 then 0 else (A * p j - 2 * (1 - 2 * p0 - 2 * p j) * q j) / 4
  have hu_nn : ∀ j, 0 ≤ u j := by
    intro j; dsimp only [u]; split_ifs with h
    · exact le_refl 0
    · linarith [hq_cap2 j h]
  -- Ordered pair weights `w j k = q j * p k` for `j ≠ i0, k ≠ i0, j ≠ k`
  let W : Fin (d + 1) ⊕ (Fin (d + 1) × Fin (d + 1)) → ℝ := fun o =>
    match o with
    | Sum.inl j => u j
    | Sum.inr (j, k) => if j = i0 ∨ k = i0 ∨ j = k then 0 else q j * p k
  let trip : Fin (d + 1) ⊕ (Fin (d + 1) × Fin (d + 1)) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
    match o with
    | Sum.inl j => (i0, i0, j)
    | Sum.inr (j, k) => (i0, j, k)
  have hW_nn : ∀ o, 0 ≤ W o := by
    intro o; rcases o with j | ⟨j, k⟩
    · exact hu_nn j
    · dsimp only [W]; split_ifs
      · exact le_refl 0
      · exact mul_nonneg (hq_nn j) (hp k)
  -- Helper: sum over `j ≠ i0` of `p j = 1 - p0` and `q j = Q`
  have hsum_p_ne : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) = 1 - p0 := by
    have h1 : ∑ j : Fin (d + 1), p j = p i0 + ∑ j, (if j = i0 then (0 : ℝ) else p j) := by
      have hrew : ∀ j, p j = (if j = i0 then p j else 0) + (if j = i0 then 0 else p j) := fun j => by split_ifs <;> ring
      conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
    dsimp only [p0]; linarith
  have hsum_q_ne : ∀ f : Fin (d + 1) → ℝ,
      ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else f j * q j) = ∑ j : Fin (d + 1), f j * q j := by
    intro f; refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · subst h; rw [hq0, mul_zero]
    · rfl
  -- Total weight `Z = (1 - p0) / 4 * A + Q / 2 > 0`
  have hZ : ∑ o, W o = (1 - p0) / 4 * A + Q / 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; dsimp only [W]
    have hsum_u : ∑ j : Fin (d + 1), u j =
        (1 - p0) / 4 * A - (1 - 2 * p0) / 2 * Q + ∑ j : Fin (d + 1), p j * q j := by
      have hrew : ∀ j : Fin (d + 1),
          u j = (A / 4) * (if j = i0 then (0 : ℝ) else p j) -
            ((1 - 2 * p0) / 2) * (if j = i0 then (0 : ℝ) else 1 * q j) +
            (if j = i0 then (0 : ℝ) else p j * q j) := by
        intro j; dsimp only [u]; split_ifs <;> ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_p_ne, hsum_q_ne]
      dsimp only [Q]; simp only [one_mul]; ring
    have hsum_pair : ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) =
        (1 - p0) * Q - ∑ j : Fin (d + 1), p j * q j := by
      have hinner : ∀ j : Fin (d + 1),
          ∑ k : Fin (d + 1), (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) =
            q j * (1 - p0) - p j * q j := by
        intro j
        by_cases hj0 : j = i0
        · subst hj0; simp [hqi0]
        · have h1 : ∑ k : Fin (d + 1), p k =
              p i0 + p j + ∑ k : Fin (d + 1), (if k = i0 ∨ j = k then (0 : ℝ) else p k) := by
            have hrew : ∀ k, p k = (if k = i0 then p k else 0) + (if k = j then p k else 0) +
                (if k = i0 ∨ j = k then 0 else p k) := by
              intro k; by_cases hk0 : k = i0
              · subst hk0; simp [Ne.symm hj0]
              · by_cases hkj : k = j
                · subst hkj; simp [hk0]
                · simp [hk0, hkj, Ne.symm hkj]
            conv_lhs => rw [Finset.sum_congr rfl (fun k _ => hrew k)]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ j]; simp
          have hpull : ∑ k : Fin (d + 1), (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) =
              q j * ∑ k : Fin (d + 1), (if k = i0 ∨ j = k then (0 : ℝ) else p k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by simp only [hj0, false_or]; split_ifs <;> ring)
          have hrem : ∑ k : Fin (d + 1), (if k = i0 ∨ j = k then (0 : ℝ) else p k) = 1 - p0 - p j := by
            dsimp only [p0]; linarith
          rw [hpull, hrem]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [Q]; ring
    rw [hsum_u, hsum_pair]; ring
  have hZ_pos : 0 < ∑ o, W o := by rw [hZ]; nlinarith
  -- Coordinate-wise quadratic identity (term-by-term cancellation for each `j`!)
  have hcoord : ∀ c : Fin d,
      (∑ j : Fin (d + 1), u j * ((y i0 c + y i0 c + y j c) / 3) ^ 2) +
      (∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) * ((y i0 c + y j c + y k c) / 3) ^ 2) ≤
      ((A / 4 + Q + 1 / 2) / 9) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := by
    intro c
    let y0 := y i0 c
    let Vc : ℝ := ∑ i : Fin (d + 1), p i * (y i c) ^ 2
    have hinner : ∀ j : Fin (d + 1),
        ∑ k : Fin (d + 1),
          (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) * ((y0 + y j c + y k c) / 3) ^ 2 =
        (1 / 9 : ℝ) * (q j * Vc + q j * (1 - p0 - 4 * p j) * (y j c) ^ 2 +
          q j * (1 - 4 * p0 - p j) * y0 ^ 2 + 2 * q j * (1 - 2 * p0 - 2 * p j) * y0 * y j c) := by
      intro j
      by_cases hj0 : j = i0
      · subst hj0; simp [hqi0]
      · have hfull : ∑ k : Fin (d + 1), p k * ((y0 + y j c + y k c) / 3) ^ 2 =
            (1 / 9 : ℝ) * ((y0 + y j c) ^ 2 + Vc) := by
          have h1 : ∑ k : Fin (d + 1), p k * ((y0 + y j c + y k c) / 3) ^ 2 =
              (1 / 9 : ℝ) * ((y0 + y j c) ^ 2 * (∑ k, p k) +
                2 * (y0 + y j c) * (∑ k, p k * y k c) + ∑ k, p k * (y k c) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun k _ => by ring)
          rw [h1, hp_sum, hcenter c]; dsimp only [Vc]; ring
        have hsub : ∑ k : Fin (d + 1), (if k = i0 ∨ j = k then (0 : ℝ) else p k) * ((y0 + y j c + y k c) / 3) ^ 2 =
            (1 / 9 : ℝ) * ((y0 + y j c) ^ 2 + Vc) -
              p0 * ((y0 + y j c + y0) / 3) ^ 2 - p j * ((y0 + y j c + y j c) / 3) ^ 2 := by
          have hrew : ∀ k,
              p k * ((y0 + y j c + y k c) / 3) ^ 2 =
                (if k = i0 then p k * ((y0 + y j c + y k c) / 3) ^ 2 else 0) +
                (if k = j then p k * ((y0 + y j c + y k c) / 3) ^ 2 else 0) +
                (if k = i0 ∨ j = k then 0 else p k) * ((y0 + y j c + y k c) / 3) ^ 2 := by
            intro k; by_cases hk0 : k = i0
            · subst hk0; simp [Ne.symm hj0]
            · by_cases hkj : k = j
              · subst hkj; simp [hk0]
              · simp [hk0, hkj, Ne.symm hkj]
          have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hrew k)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ j] at hs
          simp only [Finset.mem_univ, ↓reduceIte] at hs
          rw [hfull] at hs; dsimp only [p0, y0] at hs ⊢; linarith
        have hpull : ∑ k : Fin (d + 1),
            (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) * ((y0 + y j c + y k c) / 3) ^ 2 =
            q j * ∑ k : Fin (d + 1), (if k = i0 ∨ j = k then (0 : ℝ) else p k) * ((y0 + y j c + y k c) / 3) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by simp only [hj0, false_or]; split_ifs <;> ring)
        rw [hpull, hsub]; ring
    have hcomb_j : ∀ j : Fin (d + 1),
        u j * ((y0 + y0 + y j c) / 3) ^ 2 +
          (∑ k : Fin (d + 1), (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) * ((y0 + y j c + y k c) / 3) ^ 2) ≤
        (1 / 9 : ℝ) * (q j * Vc + (A / 4 + 1 / 2) * (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 +
          (A * (if j = i0 then (0 : ℝ) else p j) - (1 - 3 * p j) * q j) * y0 ^ 2 +
          A * y0 * ((if j = i0 then (0 : ℝ) else p j) * y j c)) := by
      intro j
      rw [hinner j]
      by_cases hj0 : j = i0
      · subst hj0; dsimp only [u]; simp [hqi0]
      · dsimp only [u]; simp only [hj0, ↓reduceIte]
        have hcap := hq_cap1 j hj0
        have hsq_nn : 0 ≤ (y j c) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hcap hsq_nn]
    have htot := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcomb_j j)
    rw [Finset.sum_add_distrib] at htot
    have htail_y : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) * y j c = -(p0 * y0) := by
      have h1 : ∑ j : Fin (d + 1), p j * y j c =
          p i0 * y i0 c + ∑ j, (if j = i0 then (0 : ℝ) else p j) * y j c := by
        have hrew : ∀ j, p j * y j c = (if j = i0 then p j * y j c else 0) +
            (if j = i0 then (0 : ℝ) else p j) * y j c := fun j => by split_ifs <;> ring
        conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
      dsimp only [p0, y0]; linarith [hcenter c]
    have htail_sq : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 = Vc - p0 * y0 ^ 2 := by
      have h1 : ∑ j : Fin (d + 1), p j * (y j c) ^ 2 =
          p i0 * (y i0 c) ^ 2 + ∑ j, (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 := by
        have hrew : ∀ j, p j * (y j c) ^ 2 = (if j = i0 then p j * (y j c) ^ 2 else 0) +
            (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 := fun j => by split_ifs <;> ring
        conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hrew j)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
      dsimp only [Vc, p0, y0]; linarith
    have hrhs_eval :
        ∑ j : Fin (d + 1), (1 / 9 : ℝ) *
          (q j * Vc + (A / 4 + 1 / 2) * (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 +
            (A * (if j = i0 then (0 : ℝ) else p j) - (1 - 3 * p j) * q j) * y0 ^ 2 +
            A * y0 * ((if j = i0 then (0 : ℝ) else p j) * y j c)) =
        ((A / 4 + Q + 1 / 2) / 9) * Vc -
          (1 / 9 : ℝ) * (p0 / 2 + (∑ j : Fin (d + 1), (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A) * y0 ^ 2 := by
      have s1 : ∑ j : Fin (d + 1), q j * Vc = Q * Vc := by rw [← Finset.sum_mul]
      have s2 : ∑ j : Fin (d + 1), (A / 4 + 1 / 2) * (if j = i0 then (0 : ℝ) else p j) * (y j c) ^ 2 =
          (A / 4 + 1 / 2) * (Vc - p0 * y0 ^ 2) := by
        rw [← htail_sq, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      have s3 : ∑ j : Fin (d + 1), (A * (if j = i0 then (0 : ℝ) else p j) - (1 - 3 * p j) * q j) * y0 ^ 2 =
          (A * (1 - p0) - ∑ j : Fin (d + 1), (1 - 3 * p j) * q j) * y0 ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p_ne]
      have s5 : ∑ j : Fin (d + 1), A * y0 * ((if j = i0 then (0 : ℝ) else p j) * y j c) =
          A * y0 * (-(p0 * y0)) := by
        rw [← Finset.mul_sum, htail_y]
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
      rw [s1, s2, s3, s5]; ring
    rw [hrhs_eval] at htot
    have hdrop : 0 ≤ (1 / 9 : ℝ) * (p0 / 2 + (∑ j : Fin (d + 1), (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A) * y0 ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hg1) (sq_nonneg y0)
    linarith
  have havg : ∑ o, W o * normSq3 y (trip o).1 (trip o).2.1 (trip o).2.2 ≤
      (∑ o, W o) * (ρ * ∑ i, p i * normSq (y i)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    dsimp only [W, trip, normSq3, normSq]
    have hsum_c := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hcoord c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_c
    have h1 : ∑ c : Fin d, ∑ j : Fin (d + 1), u j * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
        ∑ j : Fin (d + 1), u j * ∑ c : Fin d, ((y i0 c + y i0 c + y j c) / 3) ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    have h2 : ∑ c : Fin d, ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) * ((y i0 c + y j c + y k c) / 3) ^ 2 =
        ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if j = i0 ∨ k = i0 ∨ j = k then (0 : ℝ) else q j * p k) *
            ∑ c : Fin d, ((y i0 c + y j c + y k c) / 3) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
    have h3 : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 =
        ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    rw [h1, h2, h3] at hsum_c
    have hV_nn : 0 ≤ ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
    have hcoeff : (A / 4 + Q + 1 / 2) / 9 ≤ (∑ o, W o) * ρ := by
      rw [hZ]; dsimp only [p0, Q] at hg2 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hV_nn
    linarith
  exact exists_fin3_of_weighted_triples y W trip hW_nn hZ_pos havg

/-- Exact rational Pin-0 upper bound `R_d(p_0)` (used by BOTH Lemma 3 and Lemma 5!). -/
lemma Rd_bound_d4 {p0 : ℝ} (hp0_lo : 1 / 3 < p0) (hp0_lt : p0 < 4 / 9) :
    ((4 : ℝ) * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * (4 - 6 + 6 * p0)) /
      (9 * (1 - p0) * (4 - 6 + 6 * p0 + 5 * 4 * (1 - 2 * p0))) ≤
      (11 - Real.sqrt 13) / 36 := by
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13_hi : Real.sqrt 13 < 4 := by
    have : (Real.sqrt 13) ^ 2 < 4 ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have hden_pos : 0 < 9 * (1 - p0) * (4 - 6 + 6 * p0 + 5 * 4 * (1 - 2 * p0)) := by nlinarith
  rw [div_le_div_iff₀ hden_pos (by norm_num)]
  have hpos_c : 0 < 151 - 17 * Real.sqrt 13 := by linarith
  have hsq : 0 ≤ ((151 - 17 * Real.sqrt 13) * p0 - (83 - 13 * Real.sqrt 13)) ^ 2 := sq_nonneg _
  have hid : (151 - 17 * Real.sqrt 13) *
      ((11 - Real.sqrt 13) * (9 * (1 - p0) * (4 - 6 + 6 * p0 + 5 * 4 * (1 - 2 * p0))) -
        36 * (4 * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * (4 - 6 + 6 * p0))) =
      18 * ((151 - 17 * Real.sqrt 13) * p0 - (83 - 13 * Real.sqrt 13)) ^ 2 := by
    nlinarith [hsq13]
  nlinarith

lemma Rd_bound_d5 {p0 : ℝ} (hp0_lt : p0 < 4 / 9) :
    ((5 : ℝ) * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * (5 - 6 + 6 * p0)) /
      (9 * (1 - p0) * (5 - 6 + 6 * p0 + 5 * 5 * (1 - 2 * p0))) ≤
      (16 - 2 * Real.sqrt 10) / 45 := by
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h10_hi : Real.sqrt 10 < 4 := by
    have : (Real.sqrt 10) ^ 2 < 4 ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have hden_pos : 0 < 9 * (1 - p0) * (5 - 6 + 6 * p0 + 5 * 5 * (1 - 2 * p0)) := by nlinarith
  rw [div_le_div_iff₀ hden_pos (by norm_num)]
  have hpos_c : 0 < 131 - 22 * Real.sqrt 10 := by linarith
  have hsq : 0 ≤ ((131 - 22 * Real.sqrt 10) * p0 - (76 - 17 * Real.sqrt 10)) ^ 2 := sq_nonneg _
  have hid : (131 - 22 * Real.sqrt 10) *
      ((16 - 2 * Real.sqrt 10) * (9 * (1 - p0) * (5 - 6 + 6 * p0 + 5 * 5 * (1 - 2 * p0))) -
        45 * (5 * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * (5 - 6 + 6 * p0))) =
      36 * ((131 - 22 * Real.sqrt 10) * p0 - (76 - 17 * Real.sqrt 10)) ^ 2 := by
    nlinarith [hsq10]
  nlinarith

lemma Rd_bound_dge6 {d : ℕ} (hd : 6 ≤ d) {p0 : ℝ} (hp0_lt : p0 < 4 / 9) :
    ((d : ℝ) * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * ((d : ℝ) - 6 + 6 * p0)) /
      (9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0))) ≤
      ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1mp0 : 0 < 1 - p0 := by linarith
  have h1m2p0 : 0 < 1 - 2 * p0 := by linarith
  have hd_inner : 0 < (d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0) := by
    have : 0 < 5 * (d : ℝ) * (1 - 2 * p0) := by positivity
    nlinarith
  have hden_pos : 0 < 9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0)) := by positivity
  rw [div_le_div_iff₀ hden_pos (by linarith)]
  have hdiff : ((d : ℝ) - 2) * (9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0))) -
      3 * (d : ℝ) * ((d : ℝ) * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * ((d : ℝ) - 6 + 6 * p0)) =
      12 * (9 * (3 * p0 - 1) ^ 2 + ((d : ℝ) - 6) * (30 * (p0 - 2 / 5) ^ 2 + 6 / 5) +
        ((d : ℝ) - 6) ^ 2 * (3 * (p0 - 1 / 2) ^ 2 + 1 / 4)) := by ring
  have hnn : 0 ≤ 12 * (9 * (3 * p0 - 1) ^ 2 + ((d : ℝ) - 6) * (30 * (p0 - 2 / 5) ^ 2 + 6 / 5) +
      ((d : ℝ) - 6) ^ 2 * (3 * (p0 - 1 / 2) ^ 2 + 1 / 4)) := by
    have hk : 0 ≤ (d : ℝ) - 6 := by linarith
    positivity
  linarith

/-- Cauchy-Schwarz lower bound for `Q = ∑_{j ∈ S} p_j / (1 - 6 p_j)` on `k` weights summing to `R`. -/
lemma sum_div_one_sub_six_ge {ι : Type*} (s : Finset ι) (p : ι → ℝ) {R : ℝ}
    (hs_pos : 0 < s.card) (hp_nn : ∀ j ∈ s, 0 ≤ p j) (hp_lt : ∀ j ∈ s, p j < 1 / 6)
    (hsum : ∑ j ∈ s, p j = R) (hden_pos : 0 < (s.card : ℝ) - 6 * R) :
    (s.card : ℝ) * R / ((s.card : ℝ) - 6 * R) ≤ ∑ j ∈ s, p j / (1 - 6 * p j) := by
  have hk_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs_pos
  have hsum_sq : R ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (p j) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rwa [hsum] at hcs
  have hsum_den : ∑ j ∈ s, p j * (1 - 6 * p j) ≤ R * ((s.card : ℝ) - 6 * R) / (s.card : ℝ) := by
    have hrew : ∑ j ∈ s, p j * (1 - 6 * p j) = R - 6 * ∑ j ∈ s, (p j) ^ 2 := by
      have : ∀ j ∈ s, p j * (1 - 6 * p j) = p j - 6 * (p j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    rw [hrew, le_div_iff₀ hk_pos]; nlinarith
  -- Cauchy-Schwarz: `R^2 ≤ (∑ p_j/(1-6p_j)) * (∑ p_j*(1-6p_j))`
  have hcs2 : R ^ 2 ≤ (∑ j ∈ s, p j / (1 - 6 * p j)) * (∑ j ∈ s, p j * (1 - 6 * p j)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j => Real.sqrt (p j / (1 - 6 * p j)))
      (fun j => Real.sqrt (p j * (1 - 6 * p j)))
    have hlhs : ∑ j ∈ s, Real.sqrt (p j / (1 - 6 * p j)) * Real.sqrt (p j * (1 - 6 * p j)) = R := by
      rw [← hsum]; refine Finset.sum_congr rfl (fun j hj => ?_)
      have h1m : 0 < 1 - 6 * p j := by linarith [hp_lt j hj]
      rw [← Real.sqrt_mul (div_nonneg (hp_nn j hj) (le_of_lt h1m))]
      have hmul : p j / (1 - 6 * p j) * (p j * (1 - 6 * p j)) = (p j) ^ 2 := by
        calc p j / (1 - 6 * p j) * (p j * (1 - 6 * p j))
            = p j * (p j / (1 - 6 * p j) * (1 - 6 * p j)) := by ring
          _ = p j * p j := by rw [div_mul_cancel₀ _ (ne_of_gt h1m)]
          _ = (p j) ^ 2 := by ring
      rw [hmul, Real.sqrt_sq (hp_nn j hj)]
    have hr1 : ∑ j ∈ s, (Real.sqrt (p j / (1 - 6 * p j))) ^ 2 = ∑ j ∈ s, p j / (1 - 6 * p j) :=
      Finset.sum_congr rfl (fun j hj => Real.sq_sqrt (div_nonneg (hp_nn j hj) (by linarith [hp_lt j hj])))
    have hr2 : ∑ j ∈ s, (Real.sqrt (p j * (1 - 6 * p j))) ^ 2 = ∑ j ∈ s, p j * (1 - 6 * p j) :=
      Finset.sum_congr rfl (fun j hj => Real.sq_sqrt (mul_nonneg (hp_nn j hj) (by linarith [hp_lt j hj])))
    rw [hlhs, hr1, hr2] at h; exact h
  have hQ_nn : 0 ≤ ∑ j ∈ s, p j / (1 - 6 * p j) :=
    Finset.sum_nonneg (fun j hj => div_nonneg (hp_nn j hj) (by linarith [hp_lt j hj]))
  have hR_nn : 0 ≤ R := by rw [← hsum]; exact Finset.sum_nonneg hp_nn
  by_cases hR0 : R = 0
  · subst hR0; simp [hQ_nn]
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
    have h1 : R ^ 2 ≤ (∑ j ∈ s, p j / (1 - 6 * p j)) * (R * ((s.card : ℝ) - 6 * R) / (s.card : ℝ)) :=
      le_trans hcs2 (mul_le_mul_of_nonneg_left hsum_den hQ_nn)
    rw [div_le_iff₀ hden_pos]
    have h2 : (s.card : ℝ) * R ^ 2 ≤ (∑ j ∈ s, p j / (1 - 6 * p j)) * (R * ((s.card : ℝ) - 6 * R)) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
      have hr : (s.card : ℝ) * ((∑ j ∈ s, p j / (1 - 6 * p j)) * (R * ((s.card : ℝ) - 6 * R) / (s.card : ℝ))) =
          (∑ j ∈ s, p j / (1 - 6 * p j)) * (R * ((s.card : ℝ) - 6 * R)) := by
        calc _ = (∑ j ∈ s, p j / (1 - 6 * p j)) * ((R * ((s.card : ℝ) - 6 * R)) / (s.card : ℝ) * (s.card : ℝ)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hk_pos)]
      linarith
    nlinarith

/-- Lemma 3 (Uncapped Pin-0 + Pair, all `d ≥ 4`):
if `5/18 ≤ p 0 < 4/9` and `p 1 < 1/6`, achieves `R_d(p 0)` (exact `ρ_4`, `ρ_5`, and `≤ (d-2)/(3d)` for `d ≥ 6`). -/
lemma lemma3_uncapped_pin0 {d : ℕ} (hd : 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : 5 / 18 ≤ p ⟨0, by omega⟩) (hp0_hi : p ⟨0, by omega⟩ < 4 / 9)
    (hp1_lt : p ⟨1, by omega⟩ < 1 / 6) {ρ : ℝ}
    (hρ : ((d : ℝ) * (1 - p ⟨0, by omega⟩) * (9 - 18 * p ⟨0, by omega⟩) +
            (5 - 9 * p ⟨0, by omega⟩) * ((d : ℝ) - 6 + 6 * p ⟨0, by omega⟩)) /
          (9 * (1 - p ⟨0, by omega⟩) * ((d : ℝ) - 6 + 6 * p ⟨0, by omega⟩ + 5 * (d : ℝ) * (1 - 2 * p ⟨0, by omega⟩))) ≤ ρ) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  let p0 := p i0
  have hpj_lt : ∀ j : Fin (d + 1), j ≠ i0 → p j < 1 / 6 := by
    intro j hj
    have h1j : i1 ≤ j := by
      show 1 ≤ j.1; have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega
    exact lt_of_le_of_lt (hsort i1 j h1j) hp1_lt
  let q : Fin (d + 1) → ℝ := fun j => if j = i0 then 0 else p j / (1 - 6 * p j)
  let Q1 : ℝ := ∑ j : Fin (d + 1), q j
  have hq0 : q i0 = 0 := by simp [q]
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (hp j) (by linarith [hpj_lt j h])
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun j _ => hq_nn j)
  let A : ℝ := 2 * (Q1 + 1) / (4 - 9 * p0)
  have h4m9 : 0 < 4 - 9 * p0 := by dsimp only [p0]; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hq_cap1 : ∀ j, j ≠ i0 → (1 - 6 * p j) * q j ≤ p j := by
    intro j hj; dsimp only [q]; simp only [hj, ↓reduceIte]
    have h1m : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    rw [mul_div_cancel₀ _ (ne_of_gt h1m)]
  -- Crucial identity: `∑ (1 - 3 p j) q j = (Q1 + 1 - p0) / 2`!
  have hsum_1m3 : ∑ j : Fin (d + 1), (1 - 3 * p j) * q j = (Q1 + 1 - p0) / 2 := by
    have hrew : ∀ j : Fin (d + 1), (1 - 3 * p j) * q j = (q j + (if j = i0 then (0 : ℝ) else p j)) / 2 := by
      intro j; dsimp only [q]; split_ifs with h
      · ring
      · have h1m : 0 < 1 - 6 * p j := by linarith [hpj_lt j h]
        apply mul_right_cancel₀ (ne_of_gt h1m)
        calc (1 - 3 * p j) * (p j / (1 - 6 * p j)) * (1 - 6 * p j)
            = (1 - 3 * p j) * (p j / (1 - 6 * p j) * (1 - 6 * p j)) := by ring
          _ = (1 - 3 * p j) * p j := by rw [div_mul_cancel₀ _ (ne_of_gt h1m)]
          _ = (p j + p j * (1 - 6 * p j)) / 2 := by ring
          _ = (p j / (1 - 6 * p j) * (1 - 6 * p j) + p j * (1 - 6 * p j)) / 2 := by rw [div_mul_cancel₀ _ (ne_of_gt h1m)]
          _ = (p j / (1 - 6 * p j) + p j) / 2 * (1 - 6 * p j) := by ring
    simp_rw [hrew, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    have htail : ∑ j : Fin (d + 1), (if j = i0 then (0 : ℝ) else p j) = 1 - p0 := by
      have h1 : ∑ j, p j = p i0 + ∑ j, (if j = i0 then (0 : ℝ) else p j) := by
        have hr : ∀ j, p j = (if j = i0 then p j else 0) + (if j = i0 then 0 else p j) := fun j => by split_ifs <;> ring
        conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hr j)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
      dsimp only [p0]; linarith
    rw [htail]; dsimp only [Q1]; ring
  have hg1 : 0 ≤ p0 / 2 + (∑ j : Fin (d + 1), (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A := by
    rw [hsum_1m3]; dsimp only [A]
    have hcancel : (4 - 9 * p0) / 4 * (2 * (Q1 + 1) / (4 - 9 * p0)) = (Q1 + 1) / 2 := by
      calc _ = ((4 - 9 * p0) / (4 - 9 * p0)) * ((Q1 + 1) / 2) := by ring
        _ = 1 * ((Q1 + 1) / 2) := by rw [div_self (ne_of_gt h4m9)]
        _ = (Q1 + 1) / 2 := one_mul _
    rw [hcancel]; linarith
  -- Nonnegativity `u_j ≥ 0` via the 1-line exact factorization!
  have hq_cap2 : ∀ j, j ≠ i0 → 2 * (1 - 2 * p0 - 2 * p j) * q j ≤ A * p j := by
    intro j hj
    have h1m : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    have hQ1_ge : q j + (1 - p0 - p j) ≤ Q1 := by
      have hge_p : ∀ k : Fin (d + 1), k ≠ i0 → p k ≤ q k := by
        intro k hk; dsimp only [q]; simp only [hk, ↓reduceIte]
        have h1mk : 0 < 1 - 6 * p k := by linarith [hpj_lt k hk]
        rw [le_div_iff₀ h1mk]; nlinarith [hp k]
      have hsplit : Q1 = q j + ∑ k ∈ Finset.univ.erase j, q k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have hsum_er : 1 - p0 - p j ≤ ∑ k ∈ Finset.univ.erase j, q k := by
        have hps : ∑ k ∈ Finset.univ.erase j, (if k = i0 then (0 : ℝ) else p k) = 1 - p0 - p j := by
          have h1 : ∑ k : Fin (d + 1), (if k = i0 then (0 : ℝ) else p k) =
              (if j = i0 then (0 : ℝ) else p j) + ∑ k ∈ Finset.univ.erase j, (if k = i0 then (0 : ℝ) else p k) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          have htail : ∑ k : Fin (d + 1), (if k = i0 then (0 : ℝ) else p k) = 1 - p0 := by
            have ha : ∑ k, p k = p i0 + ∑ k, (if k = i0 then (0 : ℝ) else p k) := by
              have hr : ∀ k, p k = (if k = i0 then p k else 0) + (if k = i0 then 0 else p k) := fun k => by split_ifs <;> ring
              conv_lhs => rw [Finset.sum_congr rfl (fun k _ => hr k)]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
            dsimp only [p0]; linarith
          simp only [hj, ↓reduceIte] at h1; linarith
        rw [← hps]
        refine Finset.sum_le_sum (fun k _ => ?_)
        split_ifs with hk0
        · subst hk0; rw [hq0]
        · exact hge_p k hk0
      linarith
    dsimp only [q] at hQ1_ge ⊢; simp only [hj, ↓reduceIte] at hQ1_ge ⊢
    -- Show `2 * (1 - 2 p0 - 2 p j) / (1 - 6 p j) ≤ A` (then multiply by `p j ≥ 0`)
    have hleA : 2 * (1 - 2 * p0 - 2 * p j) / (1 - 6 * p j) ≤ A := by
      dsimp only [A]; rw [div_le_div_iff₀ h1m h4m9]
      have h1 : (1 - 6 * p j) * (p j / (1 - 6 * p j) + (1 - p0 - p j) + 1) ≤ (1 - 6 * p j) * (Q1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1m)
      have h2 : (1 - 6 * p j) * (p j / (1 - 6 * p j) + (1 - p0 - p j) + 1) =
          (1 - 6 * p j) * (2 - p0 - p j) + p j := by
        calc _ = (1 - 6 * p j) * (p j / (1 - 6 * p j)) + (1 - 6 * p j) * (2 - p0 - p j) := by ring
          _ = p j + (1 - 6 * p j) * (2 - p0 - p j) := by rw [mul_div_cancel₀ _ (ne_of_gt h1m)]
          _ = (1 - 6 * p j) * (2 - p0 - p j) + p j := by ring
      have hfac : (1 - 6 * p j) * (2 - p0 - p j) + p j - (4 - 9 * p0) * (1 - 2 * p0 - 2 * p j) =
          (1 / 2 : ℝ) * (18 * p0 - 5) * (1 - 2 * p0) + (1 / 6 - p j) * (3 + 12 * p0 - 6 * p j) := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (18 * p0 - 5) * (1 - 2 * p0) + (1 / 6 - p j) * (3 + 12 * p0 - 6 * p j) := by
        have hlt := hpj_lt j hj; dsimp only [p0] at hp0_lo hp0_hi ⊢; nlinarith
      linarith
    calc 2 * (1 - 2 * p0 - 2 * p j) * (p j / (1 - 6 * p j))
        = (2 * (1 - 2 * p0 - 2 * p j) / (1 - 6 * p j)) * p j := by ring
      _ ≤ A * p j := mul_le_mul_of_nonneg_right hleA (hp j)
  -- Since `p j < 1/6` for all `d` tail indices `j ≠ i0`, `1 - p0 < d / 6`, so `d - 6 + 6 * p0 > 0`!
  have hden_d : 0 < (d : ℝ) - 6 + 6 * p0 := by
    let s : Finset (Fin (d + 1)) := Finset.univ.erase i0
    have hcard : s.card = d := by simp [s]
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_s : ∑ j ∈ s, p j = 1 - p0 := by
      have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
      dsimp only [s, p0]; linarith
    have hlt : ∑ j ∈ s, p j < ∑ _j ∈ s, (1 / 6 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne (fun j hj => hpj_lt j (Finset.mem_erase.mp hj).1)
    rw [hsum_s, Finset.sum_const, hcard, nsmul_eq_mul] at hlt
    linarith
  -- Cauchy-Schwarz lower bound on `Q1` gives `hg2`!
  have hQ1_cs : (d : ℝ) * (1 - p0) / ((d : ℝ) - 6 * (1 - p0)) ≤ Q1 := by
    let s : Finset (Fin (d + 1)) := Finset.univ.erase i0
    have hcard : s.card = d := by simp [s]
    have hsum_s : ∑ j ∈ s, p j = 1 - p0 := by
      have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
      dsimp only [s, p0]; linarith
    have hQ1_eq : Q1 = ∑ j ∈ s, p j / (1 - 6 * p j) := by
      dsimp only [Q1, s]
      rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i0), hq0, zero_add]
      refine Finset.sum_congr rfl (fun j hj => by simp [q, (Finset.mem_erase.mp hj).1])
    have hden_s : 0 < (s.card : ℝ) - 6 * (1 - p0) := by rw [hcard]; linarith
    rw [hQ1_eq]
    have h := sum_div_one_sub_six_ge s p (by omega) (fun j _ => hp j)
      (fun j hj => hpj_lt j (Finset.mem_erase.mp hj).1) hsum_s hden_s
    rwa [hcard] at h
  -- Exact monotonicity in `Q1` gives `hg2 ≥ 0`
  have hg2 : 0 ≤ (9 * ρ * (1 - p0) - 1) * A + (18 * ρ - 4) * Q1 - 2 := by
    have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hp0_lo' : 5 / 18 ≤ p0 := hp0_lo
    have hp0_hi' : p0 < 4 / 9 := hp0_hi
    have h1mp0 : 0 < 1 - p0 := by linarith
    have h1m2p0 : 0 < 1 - 2 * p0 := by linarith
    have hd_inner : 0 < (d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0) := by
      have : 0 < 5 * (d : ℝ) * (1 - 2 * p0) := by positivity
      linarith
    have hden_big : 0 < 9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0)) := by positivity
    -- Substitute `A = 2*(Q1 + 1)/(4 - 9*p0)` and simplify
    have hlhs_eq : (4 - 9 * p0) * ((9 * ρ * (1 - p0) - 1) * A + (18 * ρ - 4) * Q1 - 2) =
        2 * (9 * ρ * ((1 - p0) + 5 * (1 - 2 * p0) * Q1) - (5 - 9 * p0 + 9 * (1 - 2 * p0) * Q1)) := by
      dsimp only [A]
      calc _ = (9 * ρ * (1 - p0) - 1) * ((4 - 9 * p0) * (2 * (Q1 + 1) / (4 - 9 * p0))) +
            (4 - 9 * p0) * ((18 * ρ - 4) * Q1 - 2) := by ring
        _ = (9 * ρ * (1 - p0) - 1) * (2 * (Q1 + 1)) + (4 - 9 * p0) * ((18 * ρ - 4) * Q1 - 2) := by
            rw [mul_div_cancel₀ _ (ne_of_gt h4m9)]
        _ = _ := by ring
    have hρ_gt : 1 / 5 ≤ ρ := by
      have hge15 : (1 / 5 : ℝ) ≤ ((d : ℝ) * (1 - p0) * (9 - 18 * p0) +
            (5 - 9 * p0) * ((d : ℝ) - 6 + 6 * p0)) /
          (9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0))) := by
        rw [div_le_div_iff₀ (by norm_num) hden_big]; nlinarith
      linarith
    have hmon_coeff : 0 ≤ (45 * ρ - 9) * (1 - 2 * p0) := by nlinarith
    let Qmin : ℝ := (d : ℝ) * (1 - p0) / ((d : ℝ) - 6 + 6 * p0)
    have hQ_ge : Qmin ≤ Q1 := by
      dsimp only [Qmin]; convert hQ1_cs using 2; ring
    have hstep1 : 9 * ρ * ((1 - p0) + 5 * (1 - 2 * p0) * Qmin) - (5 - 9 * p0 + 9 * (1 - 2 * p0) * Qmin) ≤
        9 * ρ * ((1 - p0) + 5 * (1 - 2 * p0) * Q1) - (5 - 9 * p0 + 9 * (1 - 2 * p0) * Q1) := by
      have := mul_le_mul_of_nonneg_left hQ_ge hmon_coeff; linarith
    have hstep0 : 0 ≤ 9 * ρ * ((1 - p0) + 5 * (1 - 2 * p0) * Qmin) - (5 - 9 * p0 + 9 * (1 - 2 * p0) * Qmin) := by
      have hρ' := (div_le_iff₀ hden_big).mp hρ
      have hmul : ((d : ℝ) - 6 + 6 * p0) *
          (9 * ρ * ((1 - p0) + 5 * (1 - 2 * p0) * Qmin) - (5 - 9 * p0 + 9 * (1 - 2 * p0) * Qmin)) =
          ρ * (9 * (1 - p0) * ((d : ℝ) - 6 + 6 * p0 + 5 * (d : ℝ) * (1 - 2 * p0))) -
          ((d : ℝ) * (1 - p0) * (9 - 18 * p0) + (5 - 9 * p0) * ((d : ℝ) - 6 + 6 * p0)) := by
        dsimp only [Qmin]
        calc _ = (45 * ρ - 9) * (1 - 2 * p0) * (((d : ℝ) - 6 + 6 * p0) * ((d : ℝ) * (1 - p0) / ((d : ℝ) - 6 + 6 * p0))) +
              ((d : ℝ) - 6 + 6 * p0) * (9 * ρ * (1 - p0) - (5 - 9 * p0)) := by ring
          _ = (45 * ρ - 9) * (1 - 2 * p0) * ((d : ℝ) * (1 - p0)) +
              ((d : ℝ) - 6 + 6 * p0) * (9 * ρ * (1 - p0) - (5 - 9 * p0)) := by
              rw [mul_div_cancel₀ _ (ne_of_gt hden_d)]
          _ = _ := by ring
      nlinarith
    nlinarith
  exact pin0_general_identity hd p y hp hp_sum hcenter A q ρ hA_pos (by linarith)
    hq0 hq_nn hq_cap1 hq_cap2 hg1 hg2

/-- Standalone pure-real quadratic identity for Lemma 4 Basis 2 (zero Fin/Finset context). -/
private lemma lemma4_basis2_hdist (E D S p0 p1 p2 z0 z1 z2 w01 w02 u0 u1 u2 W012 U01 : ℝ) :
    162 * E * D * (U01 * ((z0 + z0 + z1) / 3) ^ 2 + W012 * ((z0 + z1 + z2) / 3) ^ 2 +
      (1 / 9 : ℝ) * (w01 * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        w02 * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        0 * ((z1 + z2) ^ 2 * (1 - S) - 2 * (z1 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u0 * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u1 * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u2 * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
        p0 * z0 ^ 2 - p1 * z1 ^ 2 - p2 * z2 ^ 2)) =
    (162 * E * D * U01) * ((z0 + z0 + z1) / 3) ^ 2 + (162 * E * D * W012) * ((z0 + z1 + z2) / 3) ^ 2 +
    (1 / 9 : ℝ) * ((162 * E * D * w01) * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
      (162 * E * D * w02) * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
      (162 * E * D * u0) * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
      (162 * E * D * u1) * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
      (162 * E * D * u2) * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
      162 * E * D * (p0 * z0 ^ 2 + p1 * z1 ^ 2 + p2 * z2 ^ 2)) := by ring

private lemma lemma4_basis2_hquad (S p0 p1 p2 z0 z1 z2 a01 a02 au0 au1 au2 a012 au01 aed : ℝ) :
    au01 * ((z0 + z0 + z1) / 3) ^ 2 + a012 * ((z0 + z1 + z2) / 3) ^ 2 +
      (1 / 9 : ℝ) * (a01 * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        a02 * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        au0 * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        au1 * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        au2 * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
        aed * (p0 * z0 ^ 2 + p1 * z1 ^ 2 + p2 * z2 ^ 2)) =
    (1 / 9 : ℝ) * (
      (a01 * (1 - S - 2 * p0) + a012 + a02 * (1 - S - 2 * p0) - aed * p0 + au0 * (4 - 4 * S - 4 * p0) + 4 * au01) * z0 ^ 2 +
      (a01 * (2 - 2 * S - 2 * p0 - 2 * p1) + 2 * a012 - 2 * a02 * p1 - 4 * au0 * p1 + 4 * au01 - 4 * au1 * p0) * (z0 * z1) +
      (-2 * a01 * p2 + 2 * a012 + a02 * (2 - 2 * S - 2 * p0 - 2 * p2) - 4 * au0 * p2 - 4 * au2 * p0) * (z0 * z2) +
      (a01 * (1 - S - 2 * p1) + a012 - aed * p1 + au01 + au1 * (4 - 4 * S - 4 * p1)) * z1 ^ 2 +
      (-2 * a01 * p2 + 2 * a012 - 2 * a02 * p1 - 4 * au1 * p2 - 4 * au2 * p1) * (z1 * z2) +
      (a012 + a02 * (1 - S - 2 * p2) - aed * p2 + au2 * (4 - 4 * S - 4 * p2)) * z2 ^ 2) := by ring

lemma lemma4_basis2_quad (p0 p1 p2 z0 z1 z2 : ℝ)
    (hD : (1 - (p0 + p1 + p2)) * (2 - 3 * (p0 + p1 + p2)) ≠ 0)
    (hE : 2 - 3 * p0 - 3 * p2 ≠ 0) :
    let S := p0 + p1 + p2
    let D := (1 - S) * (2 - 3 * S)
    let E := 2 - 3 * p0 - 3 * p2
    let N12 := 27 * p0 ^ 2 + 27 * p0 * (p1 + p2) - 30 * p0 + 54 * p1 * p2 - 18 * (p1 + p2) + 8
    let w01 := (4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2) / (9 * D)
    let w02 := p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2) / (3 * E * D)
    let u0 := (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
        324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16) /
      (18 * E * D)
    let u1 := (6 * p1 - 1) * (4 - 9 * p0 - 9 * p2) / (18 * D)
    let u2 := p2 * (2 - 9 * p1) * (6 * p2 - 1) / (6 * E * D)
    let W012 := p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2) / (3 * E)
    let U01 := -N12 / (9 * E)
    U01 * ((z0 + z0 + z1) / 3) ^ 2 + W012 * ((z0 + z1 + z2) / 3) ^ 2 +
      (1 / 9 : ℝ) * (w01 * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        w02 * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        0 * ((z1 + z2) ^ 2 * (1 - S) - 2 * (z1 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u0 * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u1 * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
        u2 * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
        p0 * z0 ^ 2 - p1 * z1 ^ 2 - p2 * z2 ^ 2) = 0 := by
  intro S D E N12 w01 w02 u0 u1 u2 W012 U01
  have hD' : D ≠ 0 := hD
  have hE' : E ≠ 0 := hE
  have hED : 162 * E * D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hE') hD'
  apply mul_left_cancel₀ hED
  rw [mul_zero]
  have hw01 : 162 * E * D * w01 = 18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2)) := by
    dsimp only [w01]; field_simp [hD']; ring
  have hw02 : 162 * E * D * w02 = 54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2)) := by
    dsimp only [w02]; field_simp [hD', hE']; ring
  have hu0 : 162 * E * D * u0 = 9 * (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
      324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16) := by
    dsimp only [u0]; field_simp [hD', hE']; ring
  have hu1 : 162 * E * D * u1 = 9 * E * ((6 * p1 - 1) * (4 - 9 * p0 - 9 * p2)) := by
    dsimp only [u1]; field_simp [hD']; ring
  have hu2 : 162 * E * D * u2 = 27 * (p2 * (2 - 9 * p1) * (6 * p2 - 1)) := by
    dsimp only [u2]; field_simp [hD', hE']; ring
  have hW012 : 162 * E * D * W012 = 54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2)) := by
    dsimp only [W012]; field_simp [hE']; ring
  have hU01 : 162 * E * D * U01 = 18 * D * (-N12) := by
    dsimp only [U01]; field_simp [hE']; ring
  rw [lemma4_basis2_hdist E D S p0 p1 p2 z0 z1 z2 w01 w02 u0 u1 u2 W012 U01]
  rw [hw01, hw02, hu0, hu1, hu2, hW012, hU01]
  rw [lemma4_basis2_hquad S p0 p1 p2 z0 z1 z2
    (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2)))
    (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2)))
    (9 * (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
      324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16))
    (9 * E * ((6 * p1 - 1) * (4 - 9 * p0 - 9 * p2)))
    (27 * (p2 * (2 - 9 * p1) * (6 * p2 - 1)))
    (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2)))
    (18 * D * (-N12))
    (162 * E * D)]
  have hc200 : (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2))) * (1 - S - 2 * p0) +
      (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) +
      (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2))) * (1 - S - 2 * p0) -
      (162 * E * D) * p0 +
      (9 * (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
        324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16)) * (4 - 4 * S - 4 * p0) +
      4 * (18 * D * (-N12)) = 0 := by
    dsimp only [N12, D, E, S]; ring
  have hc110 : (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2))) * (2 - 2 * S - 2 * p0 - 2 * p1) +
      2 * (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) -
      2 * (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2))) * p1 -
      4 * (9 * (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
        324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16)) * p1 +
      4 * (18 * D * (-N12)) -
      4 * (9 * E * ((6 * p1 - 1) * (4 - 9 * p0 - 9 * p2))) * p0 = 0 := by
    dsimp only [N12, D, E, S]; ring
  have hc101 : -2 * (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2))) * p2 +
      2 * (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) +
      (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2))) * (2 - 2 * S - 2 * p0 - 2 * p2) -
      4 * (9 * (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
        324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16)) * p2 -
      4 * (27 * (p2 * (2 - 9 * p1) * (6 * p2 - 1))) * p0 = 0 := by
    dsimp only [D, E, S]; ring
  have hc020 : (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2))) * (1 - S - 2 * p1) +
      (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) -
      (162 * E * D) * p1 +
      (18 * D * (-N12)) +
      (9 * E * ((6 * p1 - 1) * (4 - 9 * p0 - 9 * p2))) * (4 - 4 * S - 4 * p1) = 0 := by
    dsimp only [N12, D, E, S]; ring
  have hc011 : -2 * (18 * E * ((4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2))) * p2 +
      2 * (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) -
      2 * (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2))) * p1 -
      4 * (9 * E * ((6 * p1 - 1) * (4 - 9 * p0 - 9 * p2))) * p2 -
      4 * (27 * (p2 * (2 - 9 * p1) * (6 * p2 - 1))) * p1 = 0 := by
    dsimp only [D, E, S]; ring
  have hc002 : (54 * D * (p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2))) +
      (54 * (p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2))) * (1 - S - 2 * p2) -
      (162 * E * D) * p2 +
      (27 * (p2 * (2 - 9 * p1) * (6 * p2 - 1))) * (4 - 4 * S - 4 * p2) = 0 := by
    dsimp only [D, E, S]; ring
  rw [hc200, hc110, hc101, hc020, hc011, hc002]; ring

/-- Standalone pure-real sum identities for Lemma 4 Basis 2 (zero Fin context). -/
lemma lemma4_basis2_sums (p0 p1 p2 : ℝ)
    (hD : (1 - (p0 + p1 + p2)) * (2 - 3 * (p0 + p1 + p2)) ≠ 0)
    (hE : 2 - 3 * p0 - 3 * p2 ≠ 0) :
    let S := p0 + p1 + p2
    let D := (1 - S) * (2 - 3 * S)
    let E := 2 - 3 * p0 - 3 * p2
    let N12 := 27 * p0 ^ 2 + 27 * p0 * (p1 + p2) - 30 * p0 + 54 * p1 * p2 - 18 * (p1 + p2) + 8
    let w01 := (4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2) / (9 * D)
    let w02 := p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2) / (3 * E * D)
    let u0 := (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
        324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16) /
      (18 * E * D)
    let u1 := (6 * p1 - 1) * (4 - 9 * p0 - 9 * p2) / (18 * D)
    let u2 := p2 * (2 - 9 * p1) * (6 * p2 - 1) / (6 * E * D)
    let W012 := p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2) / (3 * E)
    let U01 := -N12 / (9 * E)
    (w01 + w02 + 0 + u0 + u1 + u2 = 1) ∧ ((1 - S) + W012 + U01 = 5 / 9) := by
  intro S D E N12 w01 w02 u0 u1 u2 W012 U01
  have hD' : D ≠ 0 := hD
  have hE' : E ≠ 0 := hE
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (18 : ℝ) ≠ 0) hE') hD')
    dsimp only [w01, w02, u0, u1, u2]
    field_simp [hD', hE']; dsimp only [D, E, S]; ring
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hE')
    dsimp only [W012, U01]
    field_simp [hE']; dsimp only [N12, E, S]; ring

/-- Standalone pure-real nonnegativity of `u0` numerator in Lemma 4 Basis 2 (zero Fin context). -/
lemma lemma4_basis2_u0_num_nonneg {p0 p1 p2 : ℝ}
    (hp2 : 1 / 6 ≤ p2) (hp12 : p2 ≤ p1) (hp01 : p1 ≤ p0) (hS01 : p0 + p1 < 4 / 9) :
    0 ≤ 9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
      324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 +
      81 * p2 ^ 2 - 72 * p2 + 16 := by
  let s := 4 / 9 - p0 - p1
  let b := p1 - p2
  let c := p2 - 1 / 6
  have hs : 0 < s := by dsimp only [s]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hbc : b + c ≤ 1 / 18 := by dsimp only [b, c]; linarith
  have hrew : 9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
      324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16 =
      s * (4 - 27 * b - 54 * c + 9 * s + 162 * b ^ 2 + 486 * b * c + 324 * c ^ 2) +
      (9 * b * c + 324 * b ^ 2 * c + 162 * b ^ 3) +
      (7 / 36 - 6 * c + 63 * c ^ 2 - 324 * c ^ 3 - 27 * b ^ 2 - 162 * b * c ^ 2) := by
    dsimp only [s, b, c]; ring
  rw [hrew]
  have hpart1 : 0 ≤ s * (4 - 27 * b - 54 * c + 9 * s + 162 * b ^ 2 + 486 * b * c + 324 * c ^ 2) := by
    refine mul_nonneg (le_of_lt hs) ?_
    have : 0 ≤ 162 * b ^ 2 + 486 * b * c + 324 * c ^ 2 := by positivity
    linarith
  have hpart2 : 0 ≤ 9 * b * c + 324 * b ^ 2 * c + 162 * b ^ 3 := by positivity
  have hpart3 : 0 ≤ 7 / 36 - 6 * c + 63 * c ^ 2 - 324 * c ^ 3 - 27 * b ^ 2 - 162 * b * c ^ 2 := by
    have hb_le : b ≤ 1 / 18 - c := by linarith
    have hb2 : b ^ 2 ≤ (1 / 18 - c) ^ 2 := by nlinarith
    have hbc2 : b * c ^ 2 ≤ (1 / 18 - c) * c ^ 2 := mul_le_mul_of_nonneg_right hb_le (sq_nonneg c)
    have hfac : 7 / 36 - 6 * c + 63 * c ^ 2 - 324 * c ^ 3 - 27 * (1 / 18 - c) ^ 2 - 162 * (1 / 18 - c) * c ^ 2 =
        (1 / 18 - c) * (162 * (c - 1 / 18) ^ 2 + 3 / 2) := by ring
    have hpos : 0 ≤ (1 / 18 - c) * (162 * (c - 1 / 18) ^ 2 + 3 / 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- Standalone pure-real Basis 2 weights & identities for Lemma 4 (zero Fin context, zero unification blowup). -/
lemma lemma4_basis2_exists {p0 p1 p2 : ℝ}
    (hp2 : 1 / 6 ≤ p2) (hp12 : p2 ≤ p1) (hp01 : p1 ≤ p0) (hS01 : p0 + p1 < 4 / 9)
    (hN12 : 27 * p0 ^ 2 + 27 * p0 * (p1 + p2) - 30 * p0 + 54 * p1 * p2 - 18 * (p1 + p2) + 8 < 0) :
    let S := p0 + p1 + p2
    ∃ w01 w02 u0 u1 u2 W012 U01 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ 0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ W012 ∧ 0 ≤ U01 ∧
      w01 + w02 + 0 + u0 + u1 + u2 = 1 ∧ (1 - S) + W012 + U01 = 5 / 9 ∧
      ∀ z0 z1 z2 : ℝ,
        U01 * ((z0 + z0 + z1) / 3) ^ 2 + W012 * ((z0 + z1 + z2) / 3) ^ 2 +
        (1 / 9 : ℝ) * (w01 * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          w02 * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          0 * ((z1 + z2) ^ 2 * (1 - S) - 2 * (z1 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u0 * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u1 * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u2 * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
          p0 * z0 ^ 2 - p1 * z1 ^ 2 - p2 * z2 ^ 2) = 0 := by
  intro S
  have h1mS : 0 < 1 - S := by dsimp only [S]; linarith
  have h2m3S : 0 < 2 - 3 * S := by dsimp only [S]; linarith
  let D : ℝ := (1 - S) * (2 - 3 * S)
  let E : ℝ := 2 - 3 * p0 - 3 * p2
  have hD_pos : 0 < D := mul_pos h1mS h2m3S
  have hE_pos : 0 < E := by dsimp only [E]; linarith
  let N12 : ℝ := 27 * p0 ^ 2 + 27 * p0 * (p1 + p2) - 30 * p0 + 54 * p1 * p2 - 18 * (p1 + p2) + 8
  let w01 := (4 - 9 * p0 - 9 * p2) * (4 - 3 * p0 - 9 * p1 - 3 * p2) / (9 * D)
  let w02 := p2 * (2 - 9 * p1) * (4 - 3 * p0 - 3 * p1 - 9 * p2) / (3 * E * D)
  let u0 := (9 * p0 ^ 2 - 162 * p0 * p1 ^ 2 - 162 * p0 * p1 * p2 + 126 * p0 * p1 + 54 * p0 * p2 - 30 * p0 -
      324 * p1 ^ 2 * p2 + 108 * p1 ^ 2 - 324 * p1 * p2 ^ 2 + 351 * p1 * p2 - 84 * p1 + 81 * p2 ^ 2 - 72 * p2 + 16) /
    (18 * E * D)
  let u1 := (6 * p1 - 1) * (4 - 9 * p0 - 9 * p2) / (18 * D)
  let u2 := p2 * (2 - 9 * p1) * (6 * p2 - 1) / (6 * E * D)
  let W012 := p2 * (4 - 9 * p0 + 9 * p1 - 9 * p2) / (3 * E)
  let U01 := -N12 / (9 * E)
  have hsums := lemma4_basis2_sums p0 p1 p2 (ne_of_gt hD_pos) (ne_of_gt hE_pos)
  refine ⟨w01, w02, u0, u1, u2, W012, U01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsums.1, hsums.2, ?_⟩
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  · exact div_nonneg (lemma4_basis2_u0_num_nonneg hp2 hp12 hp01 hS01) (by positivity)
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · exact div_nonneg (by dsimp only [N12]; linarith only [hN12]) (by positivity)
  · intro z0 z1 z2
    exact lemma4_basis2_quad p0 p1 p2 z0 z1 z2 (ne_of_gt hD_pos) (ne_of_gt hE_pos)

/-- Lemma 4 (Exact `|A| = 3` Dual, Bases 1 & 2, all `d ≥ 4`):
if `p 0 + p 1 < 4/9` and `1/6 ≤ p 2`, achieve `ρ = 1/5`. -/
lemma lemma4_A3 {d : ℕ} (hd : 4 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hS01_lt : p ⟨0, by omega⟩ + p ⟨1, by omega⟩ < 4 / 9)
    (hp2_ge : 1 / 6 ≤ p ⟨2, by omega⟩) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 5 : ℝ) * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  let i2 : Fin (d + 1) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let p0 := p i0; let p1 := p i1; let p2 := p i2
  have hp01 : p1 ≤ p0 := hsort i0 i1 (Fin.mk_le_mk.mpr (by omega))
  have hp12 : p2 ≤ p1 := hsort i1 i2 (Fin.mk_le_mk.mpr (by omega))
  have hp1_lt : p1 < 2 / 9 := by linarith
  have hp2_lt : p2 < 2 / 9 := by linarith
  let S := p0 + p1 + p2
  have hS_lo : 1 / 2 ≤ S := by dsimp only [S]; linarith
  have hS_hi : S < 2 / 3 := by dsimp only [S]; linarith
  have h1mS : 0 < 1 - S := by linarith
  have h2m3S : 0 < 2 - 3 * S := by linarith
  let D : ℝ := (1 - S) * (2 - 3 * S)
  have hD_pos : 0 < D := mul_pos h1mS h2m3S
  let N12 : ℝ := 27 * p0 ^ 2 + 27 * p0 * (p1 + p2) - 30 * p0 + 54 * p1 * p2 - 18 * (p1 + p2) + 8
  -- Shift variables `t0 ≥ t1 ≥ t2 ≥ 0`, `t0 + t1 < 1/9`
  let t0 := p0 - 1 / 6; let t1 := p1 - 1 / 6; let t2 := p2 - 1 / 6
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht12 : t2 ≤ t1 := by dsimp only [t1, t2]; linarith
  have ht01 : t1 ≤ t0 := by dsimp only [t0, t1]; linarith
  have ht01_lt : t0 + t1 < 1 / 9 := by dsimp only [t0, t1]; linarith
  -- Common tail-sum helper for any `(w01, w02, w12, u0, u1, u2, W012, U01)`
  have htail_p : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) = 1 - S := by
    have hrew : ∀ j : Fin (d + 1),
        p j = (if j = i0 then p j else 0) + (if j = i1 then p j else 0) + (if j = i2 then p j else 0) +
          (if j = i0 ∨ j = i1 ∨ j = i2 then 0 else p j) := by
      intro j; by_cases h0 : j = i0
      · subst h0; simp [h01, h02]
      · by_cases h1 : j = i1
        · subst h1; simp [h0, h12]
        · by_cases h2 : j = i2
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrew j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i0 p, Finset.sum_ite_eq' Finset.univ i1 p,
      Finset.sum_ite_eq' Finset.univ i2 p] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum; dsimp only [S, p0, p1, p2]; linarith
  have hA3_eval : ∀ (w01 w02 w12 u0 u1 u2 W012 U01 : ℝ),
      0 ≤ w01 → 0 ≤ w02 → 0 ≤ w12 → 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ W012 → 0 ≤ U01 →
      w01 + w02 + w12 + u0 + u1 + u2 = 1 →
      (1 - S) + W012 + U01 = 5 / 9 →
      (∀ (z0 z1 z2 : ℝ),
        U01 * ((z0 + z0 + z1) / 3) ^ 2 + W012 * ((z0 + z1 + z2) / 3) ^ 2 +
        (1 / 9 : ℝ) * (w01 * ((z0 + z1) ^ 2 * (1 - S) - 2 * (z0 + z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          w02 * ((z0 + z2) ^ 2 * (1 - S) - 2 * (z0 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          w12 * ((z1 + z2) ^ 2 * (1 - S) - 2 * (z1 + z2) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u0 * ((2 * z0) ^ 2 * (1 - S) - 2 * (2 * z0) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u1 * ((2 * z1) ^ 2 * (1 - S) - 2 * (2 * z1) * (p0 * z0 + p1 * z1 + p2 * z2)) +
          u2 * ((2 * z2) ^ 2 * (1 - S) - 2 * (2 * z2) * (p0 * z0 + p1 * z1 + p2 * z2)) -
          p0 * z0 ^ 2 - p1 * z1 ^ 2 - p2 * z2 ^ 2) = 0) →
      ∃ J : Fin 3 → Fin (d + 1),
        normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 5 : ℝ) * ∑ i, p i * normSq (y i) := by
    intro w01 w02 w12 u0 u1 u2 W012 U01 hw01 hw02 hw12 hu0 hu1 hu2 hW012 hU01 hsum1 hZeq hquad
    let W : Bool ⊕ (Fin 6 × Fin (d + 1)) → ℝ := fun o =>
      match o with
      | Sum.inl false => U01
      | Sum.inl true => W012
      | Sum.inr (t, j) =>
        if j = i0 ∨ j = i1 ∨ j = i2 then 0 else (![w01, w02, w12, u0, u1, u2] t) * p j
    let trip : Bool ⊕ (Fin 6 × Fin (d + 1)) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
      match o with
      | Sum.inl false => (i0, i0, i1)
      | Sum.inl true => (i0, i1, i2)
      | Sum.inr (t, j) =>
        ![(i0, i1, j), (i0, i2, j), (i1, i2, j), (i0, i0, j), (i1, i1, j), (i2, i2, j)] t
    have hW_nn : ∀ k, 0 ≤ W k := by
      intro k; rcases k with b | ⟨t, j⟩
      · cases b <;> dsimp only [W] <;> assumption
      · dsimp only [W]; split_ifs
        · exact le_refl 0
        · fin_cases t <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
            exact mul_nonneg (by assumption) (hp j)
    have hpull : ∀ coeff : ℝ,
        ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else coeff * p j) = coeff * (1 - S) := by
      intro coeff; rw [← htail_p, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
    have hZ : ∑ k, W k = 5 / 9 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, Fin.sum_univ_six]
      simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hpull w01, hpull w02, hpull w12, hpull u0, hpull u1, hpull u2]
      calc W012 + U01 + (w01 * (1 - S) + w02 * (1 - S) + w12 * (1 - S) +
            u0 * (1 - S) + u1 * (1 - S) + u2 * (1 - S))
          = (w01 + w02 + w12 + u0 + u1 + u2) * (1 - S) + W012 + U01 := by ring
        _ = 5 / 9 := by rw [hsum1, one_mul, hZeq]
    have havg : ∑ k, W k * normSq3 y (trip k).1 (trip k).2.1 (trip k).2.2 ≤
        (∑ k, W k) * ((1 / 5 : ℝ) * ∑ i, p i * normSq (y i)) := by
      rw [hZ, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, Fin.sum_univ_six]
      simp only [W, trip, normSq3, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcoord : ∀ c : Fin d,
          W012 * ((y i0 c + y i1 c + y i2 c) / 3) ^ 2 + U01 * ((y i0 c + y i0 c + y i1 c) / 3) ^ 2 +
          ((∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else w01 * p j) * ((y i0 c + y i1 c + y j c) / 3) ^ 2) +
           (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else w02 * p j) * ((y i0 c + y i2 c + y j c) / 3) ^ 2) +
           (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else w12 * p j) * ((y i1 c + y i2 c + y j c) / 3) ^ 2) +
           (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u0 * p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2) +
           (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u1 * p j) * ((y i1 c + y i1 c + y j c) / 3) ^ 2) +
           (∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u2 * p j) * ((y i2 c + y i2 c + y j c) / 3) ^ 2)) =
          (1 / 9 : ℝ) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := by
        intro c
        have htail_y : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) * y j c =
            -(p0 * y i0 c + p1 * y i1 c + p2 * y i2 c) := by
          have hrew : ∀ j : Fin (d + 1),
              p j * y j c = (if j = i0 then p j * y j c else 0) + (if j = i1 then p j * y j c else 0) +
                (if j = i2 then p j * y j c else 0) + (if j = i0 ∨ j = i1 ∨ j = i2 then 0 else p j) * y j c := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01, h02]
            · by_cases h1 : j = i1
              · subst h1; simp [h0, h12]
              · by_cases h2 : j = i2
                · subst h2; simp [h0, h1]
                · simp [h0, h1, h2]
          have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrew j)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1,
            Finset.sum_ite_eq' Finset.univ i2] at hs
          simp only [Finset.mem_univ, ↓reduceIte] at hs; dsimp only [p0, p1, p2]; linarith [hcenter c]
        have htail_sq : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) * (y j c) ^ 2 =
            (∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2 := by
          have hrew : ∀ j : Fin (d + 1),
              p j * (y j c) ^ 2 = (if j = i0 then p j * (y j c) ^ 2 else 0) +
                (if j = i1 then p j * (y j c) ^ 2 else 0) + (if j = i2 then p j * (y j c) ^ 2 else 0) +
                (if j = i0 ∨ j = i1 ∨ j = i2 then 0 else p j) * (y j c) ^ 2 := by
            intro j; by_cases h0 : j = i0
            · subst h0; simp [h01, h02]
            · by_cases h1 : j = i1
              · subst h1; simp [h0, h12]
              · by_cases h2 : j = i2
                · subst h2; simp [h0, h1]
                · simp [h0, h1, h2]
          have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrew j)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1,
            Finset.sum_ite_eq' Finset.univ i2] at hs
          simp only [Finset.mem_univ, ↓reduceIte] at hs; dsimp only [p0, p1, p2]; linarith
        have hexp : ∀ coeff a0 : ℝ,
            ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else coeff * p j) * ((a0 + y j c) / 3) ^ 2 =
              (1 / 9 : ℝ) * coeff * (a0 ^ 2 * (1 - S) - 2 * a0 * (p0 * y i0 c + p1 * y i1 c + p2 * y i2 c) +
                ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2)) := by
          intro coeff a0
          have h1 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else coeff * p j) * ((a0 + y j c) / 3) ^ 2 =
              ((1 / 9 : ℝ) * coeff) *
                (a0 ^ 2 * (∑ j, if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) +
                 2 * a0 * (∑ j, (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) * y j c) +
                 ∑ j, (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else p j) * (y j c) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
          rw [h1, htail_p, htail_y, htail_sq]; ring
        have h00 := hexp w01 (y i0 c + y i1 c)
        have h01' := hexp w02 (y i0 c + y i2 c)
        have h02' := hexp w12 (y i1 c + y i2 c)
        have h03 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u0 * p j) * ((y i0 c + y i0 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * u0 * ((2 * y i0 c) ^ 2 * (1 - S) - 2 * (2 * y i0 c) * (p0 * y i0 c + p1 * y i1 c + p2 * y i2 c) +
              ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2)) := by
          rw [← hexp u0 (2 * y i0 c)]; exact Finset.sum_congr rfl (fun j _ => by ring)
        have h04 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u1 * p j) * ((y i1 c + y i1 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * u1 * ((2 * y i1 c) ^ 2 * (1 - S) - 2 * (2 * y i1 c) * (p0 * y i0 c + p1 * y i1 c + p2 * y i2 c) +
              ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2)) := by
          rw [← hexp u1 (2 * y i1 c)]; exact Finset.sum_congr rfl (fun j _ => by ring)
        have h05 : ∑ j : Fin (d + 1), (if j = i0 ∨ j = i1 ∨ j = i2 then (0 : ℝ) else u2 * p j) * ((y i2 c + y i2 c + y j c) / 3) ^ 2 =
            (1 / 9 : ℝ) * u2 * ((2 * y i2 c) ^ 2 * (1 - S) - 2 * (2 * y i2 c) * (p0 * y i0 c + p1 * y i1 c + p2 * y i2 c) +
              ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2)) := by
          rw [← hexp u2 (2 * y i2 c)]; exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [h00, h01', h02', h03, h04, h05]
        have hq := hquad (y i0 c) (y i1 c) (y i2 c)
        have hVc_rew : (1 / 9 : ℝ) * (w01 + w02 + w12 + u0 + u1 + u2) *
            ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2) =
            (1 / 9 : ℝ) * ((∑ i : Fin (d + 1), p i * (y i c) ^ 2) - p0 * (y i0 c) ^ 2 - p1 * (y i1 c) ^ 2 - p2 * (y i2 c) ^ 2) := by
          rw [hsum1]; ring
        linarith
      have htot := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hcoord c)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      have hcomm_fn : ∀ (f : Fin (d + 1) → ℝ) (g : Fin (d + 1) → Fin d → ℝ),
          ∑ c : Fin d, ∑ j : Fin (d + 1), f j * g j c =
            ∑ j : Fin (d + 1), f j * ∑ c : Fin d, g j c := fun f g => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      rw [hcomm_fn, hcomm_fn, hcomm_fn, hcomm_fn, hcomm_fn, hcomm_fn, hcomm_fn] at htot
      linarith
    exact exists_fin3_of_weighted_triples y W trip hW_nn (by linarith) havg
  -- Split on Basis 1 (`N12 ≥ 0`) vs Basis 2 (`N12 < 0`)
  by_cases hN12 : 0 ≤ N12
  · let w01 := (54 * p0 * p1 + 27 * p0 * p2 - 18 * p0 + 27 * p1 * p2 - 18 * p1 + 27 * p2 ^ 2 - 30 * p2 + 8) / (9 * D)
    let w02 := (27 * p0 * p1 + 54 * p0 * p2 - 18 * p0 + 27 * p1 ^ 2 + 27 * p1 * p2 - 30 * p1 - 18 * p2 + 8) / (9 * D)
    let w12 := N12 / (9 * D)
    let u0 := (6 * p0 - 1) * (4 - 9 * p1 - 9 * p2) / (18 * D)
    let u1 := (6 * p1 - 1) * (4 - 9 * p0 - 9 * p2) / (18 * D)
    let u2 := (6 * p2 - 1) * (4 - 9 * p0 - 9 * p1) / (18 * D)
    let W012 := S - 4 / 9
    refine hA3_eval w01 w02 w12 u0 u1 u2 W012 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (le_refl 0) ?_ ?_ ?_
    · refine div_nonneg ?_ (by positivity)
      have hid : 54 * p0 * p1 + 27 * p0 * p2 - 18 * p0 + 27 * p1 * p2 - 18 * p1 + 27 * p2 ^ 2 - 30 * p2 + 8 - N12 =
          (3 / 2 : ℝ) * (t0 - t2) * (5 - 18 * t0 + 18 * t1 - 18 * t2) := by
        dsimp only [N12, t0, t1, t2]; ring
      nlinarith
    · refine div_nonneg ?_ (by positivity)
      have hid : 27 * p0 * p1 + 54 * p0 * p2 - 18 * p0 + 27 * p1 ^ 2 + 27 * p1 * p2 - 30 * p1 - 18 * p2 + 8 - N12 =
          (3 / 2 : ℝ) * (t0 - t1) * (5 - 18 * t0 - 18 * t1 + 18 * t2) := by
        dsimp only [N12, t0, t1, t2]; ring
      nlinarith
    · exact div_nonneg hN12 (by positivity)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · dsimp only [W012]; linarith
    · apply mul_left_cancel₀ (show 18 * D ≠ 0 by positivity)
      dsimp only [w01, w02, w12, u0, u1, u2]
      field_simp [ne_of_gt hD_pos]; dsimp only [N12, D, S]; ring
    · dsimp only [W012]; ring
    · intro z0 z1 z2
      apply mul_left_cancel₀ (show 162 * D ≠ 0 by positivity)
      dsimp only [w01, w02, w12, u0, u1, u2, W012]
      field_simp [ne_of_gt hD_pos]; dsimp only [N12, D, S]; ring
  · push Not at hN12
    obtain ⟨w01, w02, u0, u1, u2, W012, U01, hw01, hw02, hu0, hu1, hu2, hW012, hU01, hsum1, hZeq, hquad⟩ :=
      lemma4_basis2_exists hp2_ge hp12 hp01 hS01_lt hN12
    exact hA3_eval w01 w02 0 u0 u1 u2 W012 U01 hw01 hw02 (le_refl 0) hu0 hu1 hu2 hW012 hU01 hsum1 hZeq hquad


end MathStudio.PS1D_ColumnN3_Exact
