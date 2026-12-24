import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open BigOperators Finset

namespace MathStudio.PS1_COLT25_MeanSelection

/-- Empirical mean of a finite multiset `x : Fin N → Fin d → ℝ`. -/
noncomputable def meanVec {N d : ℕ} (x : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  fun c => (∑ k : Fin N, x k c) / (N : ℝ)

/-- Mean squared Euclidean loss `L_D(h) = (1/N) ∑_k ‖x_k - h‖₂²`. -/
noncomputable def sqLoss {N d : ℕ} (x : Fin N → Fin d → ℝ) (h : Fin d → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ c : Fin d, (x k c - h c) ^ 2) / (N : ℝ)

private def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, (v c) ^ 2

private lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Centered coordinates sum to zero across `Fin N`. -/
private lemma sum_centered_eq_zero {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) (c : Fin d) :
    ∑ k : Fin N, (x k c - meanVec x c) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [meanVec]
  field_simp [hNne]
  ring

/-- Exact bias-variance decomposition for `sqLoss`. -/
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

/-- Support-reduction linear-algebra pivot (Carathéodory on the lower boundary):
Any zero-mean probability distribution on `s ⊆ Fin N` can be reduced to a subset `s' ⊆ s`
with `s'.card ≤ d + 1` preserving zero mean and not increasing expected squared norm. -/
private lemma exists_sparse_weights {N d : ℕ} (y : Fin N → Fin d → ℝ) (V : ℝ) :
    ∀ (m : ℕ) (s : Finset (Fin N)) (p : Fin N → ℝ),
      s.card = m →
      (∀ k ∈ s, 0 ≤ p k) →
      (∑ k ∈ s, p k = 1) →
      (∀ c : Fin d, ∑ k ∈ s, p k * y k c = 0) →
      (∑ k ∈ s, p k * normSq (y k) ≤ V) →
      ∃ (s' : Finset (Fin N)) (p' : Fin N → ℝ),
        s'.card ≤ d + 1 ∧
        (∀ k ∈ s', 0 ≤ p' k) ∧
        (∑ k ∈ s', p' k = 1) ∧
        (∀ c : Fin d, ∑ k ∈ s', p' k * y k c = 0) ∧
        (∑ k ∈ s', p' k * normSq (y k) ≤ V) := by
  intro m
  induction m with
  | zero =>
    intro s p hcard _ hsum _ _
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    simp at hsum
  | succ m ih =>
    intro s p hcard hp_nn hsum hmean hvar
    by_cases hle : m + 1 ≤ d + 1
    · exact ⟨s, p, hcard ▸ hle, hp_nn, hsum, hmean, hvar⟩
    · have hgt : d + 1 < s.card := by omega
      by_cases hzero : ∃ k₀ ∈ s, p k₀ = 0
      · obtain ⟨k₀, hk₀s, hpk₀⟩ := hzero
        have hcard' : (s.erase k₀).card = m := by
          rw [Finset.card_erase_of_mem hk₀s, hcard]; omega
        refine ih (s.erase k₀) p hcard'
          (fun k hk => hp_nn k (Finset.mem_of_mem_erase hk)) ?_ ?_ ?_
        · have := Finset.add_sum_erase s p hk₀s
          linarith
        · intro c
          have := Finset.add_sum_erase s (fun k => p k * y k c) hk₀s
          rw [hpk₀, zero_mul, zero_add] at this
          linarith [hmean c]
        · have := Finset.add_sum_erase s (fun k => p k * normSq (y k)) hk₀s
          rw [hpk₀, zero_mul, zero_add] at this
          linarith
      · push Not at hzero
        have hp_pos : ∀ k ∈ s, 0 < p k := fun k hk => lt_of_le_of_ne (hp_nn k hk) (Ne.symm (hzero k hk))
        let L : (s → ℝ) →ₗ[ℝ] (Option (Fin d) → ℝ) :=
          { toFun := fun v opt =>
              match opt with
              | none => ∑ k : s, v k
              | some c => ∑ k : s, v k * y k.1 c
            map_add' := fun v w => by
              ext opt
              cases opt with
              | none => simp [Finset.sum_add_distrib]
              | some c => simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              ext opt
              cases opt with
              | none => simp [Finset.mul_sum]
              | some c =>
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        have hnotinj : ¬ Function.Injective L := by
          intro hinj
          have hr1 : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (s → ℝ) :=
            LinearMap.finrank_range_of_inj hinj
          have hr2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Option (Fin d) → ℝ) :=
            Submodule.finrank_le (LinearMap.range L)
          have h1 : Module.finrank ℝ (s → ℝ) = s.card := by
            rw [Module.finrank_pi, Fintype.card_coe]
          have h2 : Module.finrank ℝ (Option (Fin d) → ℝ) = d + 1 := by
            rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin]
          omega
        have hexv : ∃ v : s → ℝ, v ≠ 0 ∧ L v = 0 := by
          by_contra hall
          push Not at hall
          apply hnotinj
          intro a b hab
          have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have hzero_ab : a - b = 0 := by
            by_contra hne
            exact hall (a - b) hne hsub
          exact sub_eq_zero.mp hzero_ab
        obtain ⟨v0, hv0_ne, hv0_ker⟩ := hexv
        have hv_exists : ∃ v : s → ℝ,
            v ≠ 0 ∧
            (∑ k : s, v k = 0) ∧
            (∀ c : Fin d, ∑ k : s, v k * y k.1 c = 0) ∧
            (∑ k : s, v k * normSq (y k.1) ≤ 0) := by
          have hv0_sum : ∑ k : s, v0 k = 0 := congrFun hv0_ker none
          have hv0_mean : ∀ c : Fin d, ∑ k : s, v0 k * y k.1 c = 0 := fun c => congrFun hv0_ker (some c)
          by_cases hle0 : ∑ k : s, v0 k * normSq (y k.1) ≤ 0
          · exact ⟨v0, hv0_ne, hv0_sum, hv0_mean, hle0⟩
          · refine ⟨-v0, neg_ne_zero.mpr hv0_ne, ?_, ?_, ?_⟩
            · rw [show (∑ k : s, (-v0) k) = -(∑ k : s, v0 k) by
                simp only [Pi.neg_apply, Finset.sum_neg_distrib], hv0_sum, neg_zero]
            · intro c
              rw [show (∑ k : s, (-v0) k * y k.1 c) = -(∑ k : s, v0 k * y k.1 c) by
                simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib], hv0_mean c, neg_zero]
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
              linarith
        obtain ⟨v, hv_ne, hv_sum, hv_mean, hv_var⟩ := hv_exists
        have hneg_nonempty : (Finset.univ.filter (fun k : s => v k < 0)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hv_nn : ∀ k : s, 0 ≤ v k := by
            intro k
            by_contra hlt
            push Not at hlt
            have hkmem : k ∈ Finset.univ.filter (fun k : s => v k < 0) := by simp [hlt]
            rw [hempty] at hkmem
            simp at hkmem
          have hv_all0 : ∀ k : s, v k = 0 := by
            intro k
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv_nn j)).mp hv_sum k (Finset.mem_univ k)
          exact hv_ne (funext hv_all0)
        obtain ⟨kstar, hkstar_mem, hkstar_min⟩ :=
          Finset.exists_min_image (Finset.univ.filter (fun k : s => v k < 0))
            (fun k : s => p k.1 / (-v k)) hneg_nonempty
        have hvkstar_neg : v kstar < 0 := (Finset.mem_filter.mp hkstar_mem).2
        have hneg_vkstar_pos : 0 < -v kstar := by linarith
        let θ : ℝ := p kstar.1 / (-v kstar)
        have hθ_pos : 0 < θ := div_pos (hp_pos kstar.1 kstar.2) hneg_vkstar_pos
        let p' : Fin N → ℝ := fun k => if hk : k ∈ s then p k + θ * v ⟨k, hk⟩ else 0
        have hp'_kstar : p' kstar.1 = 0 := by
          simp only [p', kstar.2, ↓reduceDIte, θ]
          have hne : -v kstar ≠ 0 := ne_of_gt hneg_vkstar_pos
          have hcancel : (p kstar.1 / (-v kstar)) * (-v kstar) = p kstar.1 := div_mul_cancel₀ _ hne
          linarith
        have hp'_nn : ∀ k ∈ s, 0 ≤ p' k := by
          intro k hk
          simp only [p', hk, ↓reduceDIte]
          by_cases hvk : v ⟨k, hk⟩ < 0
          · have hmem : (⟨k, hk⟩ : s) ∈ Finset.univ.filter (fun j : s => v j < 0) := by simp [hvk]
            have hle_ratio : θ ≤ p k / (-v ⟨k, hk⟩) := hkstar_min ⟨k, hk⟩ hmem
            have hpos_neg : 0 < -v ⟨k, hk⟩ := by linarith
            have hmul : θ * (-v ⟨k, hk⟩) ≤ p k := (le_div_iff₀ hpos_neg).mp hle_ratio
            linarith
          · push Not at hvk
            have h1 : 0 ≤ θ * v ⟨k, hk⟩ := mul_nonneg (le_of_lt hθ_pos) hvk
            linarith [hp_nn k hk]
        have hp'_sum_s : ∑ k ∈ s, p' k = 1 := by
          have hrew : ∑ k ∈ s, p' k = ∑ k : s, (p k.1 + θ * v k) := by
            rw [← Finset.sum_attach s p']
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp [p', k.2]
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero]
          have hcoe : (∑ k : s, p k.1) = ∑ k ∈ s, p k := Finset.sum_coe_sort s p
          rw [hcoe, hsum]
        have hp'_mean_s : ∀ c : Fin d, ∑ k ∈ s, p' k * y k c = 0 := by
          intro c
          have hrew : ∑ k ∈ s, p' k * y k c = ∑ k : s, (p k.1 * y k.1 c + θ * (v k * y k.1 c)) := by
            rw [← Finset.sum_attach s (fun k => p' k * y k c)]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [p', k.2, ↓reduceDIte]; ring
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_mean c, mul_zero, add_zero]
          have hcoe : (∑ k : s, p k.1 * y k.1 c) = ∑ k ∈ s, p k * y k c :=
            Finset.sum_coe_sort s (fun k => p k * y k c)
          rw [hcoe, hmean c]
        have hp'_var_s : ∑ k ∈ s, p' k * normSq (y k) ≤ V := by
          have hrew :
              ∑ k ∈ s, p' k * normSq (y k) =
                ∑ k : s, (p k.1 * normSq (y k.1) + θ * (v k * normSq (y k.1))) := by
            rw [← Finset.sum_attach s (fun k => p' k * normSq (y k))]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [p', k.2, ↓reduceDIte]; ring
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hcoe : (∑ k : s, p k.1 * normSq (y k.1)) = ∑ k ∈ s, p k * normSq (y k) :=
            Finset.sum_coe_sort s (fun k => p k * normSq (y k))
          have h2 : θ * ∑ k : s, v k * normSq (y k.1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ_pos) hv_var
          linarith
        have hcard' : (s.erase kstar.1).card = m := by
          rw [Finset.card_erase_of_mem kstar.2, hcard]; omega
        refine ih (s.erase kstar.1) p' hcard'
          (fun k hk => hp'_nn k (Finset.mem_of_mem_erase hk)) ?_ ?_ ?_
        · have := Finset.add_sum_erase s p' kstar.2
          rw [hp'_kstar, zero_add] at this
          linarith
        · intro c
          have := Finset.add_sum_erase s (fun k => p' k * y k c) kstar.2
          rw [hp'_kstar, zero_mul, zero_add] at this
          linarith [hp'_mean_s c]
        · have := Finset.add_sum_erase s (fun k => p' k * normSq (y k)) kstar.2
          rw [hp'_kstar, zero_mul, zero_add] at this
          linarith

/-- Core Star Midpoint Identity: for zero-mean weighted points `(s, p, y)` and any `k ∈ s`,
`∑_{j ∈ s \ {k}} p_j ‖(y_k + y_j)/2‖² = ((1 - 4 p_k)/4) ‖y_k‖² + (1/4) ∑_{i ∈ s} p_i ‖y_i‖²`. -/
private lemma star_midpoint_identity {N d : ℕ} (s : Finset (Fin N)) (p : Fin N → ℝ)
    (y : Fin N → Fin d → ℝ) (hsum : ∑ j ∈ s, p j = 1)
    (hmean : ∀ c : Fin d, ∑ j ∈ s, p j * y j c = 0) (k : Fin N) (hk : k ∈ s) :
    ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) =
      ((1 - 4 * p k) / 4) * normSq (y k) + (1 / 4) * ∑ i ∈ s, p i * normSq (y i) := by
  have hall :
      ∑ j ∈ s, p j * normSq (fun c => (y k c + y j c) / 2) =
        (1 / 4) * normSq (y k) + (1 / 4) * ∑ j ∈ s, p j * normSq (y j) := by
    unfold normSq
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ c : Fin d,
        ∑ j ∈ s, p j * ((y k c + y j c) / 2) ^ 2 =
          (1 / 4) * (y k c) ^ 2 + (1 / 4) * ∑ j ∈ s, p j * (y j c) ^ 2 := by
      intro c
      have hexp : ∀ j ∈ s,
          p j * ((y k c + y j c) / 2) ^ 2 =
            ((y k c) ^ 2 / 4) * p j + ((y k c) / 2) * (p j * y j c) + (1 / 4) * (p j * (y j c) ^ 2) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hmean c]
      ring
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have herase := Finset.add_sum_erase s (fun j => p j * normSq (fun c => (y k c + y j c) / 2)) hk
  have hdiag : normSq (fun c => (y k c + y k c) / 2) = normSq (y k) := by
    unfold normSq; refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [hdiag] at herase
  linarith

/-- Theorem 1 (COLT 2025 Exact All-d Upper Bound for n = 2):
For all d ≥ 1 and every nonempty finite multiset D ⊂ ℝ^d, there exist i, j ∈ D (with replacement)
whose midpoint achieves loss ≤ max(4/3, (3d-1)/(2d)) * L_D*. -/
theorem mean_selection_n2_upper {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ i j : Fin N,
      sqLoss x (fun c => (x i c + x j c) / 2) ≤
        max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) * sqLoss x (meanVec x) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let y : Fin N → Fin d → ℝ := fun k c => x k c - meanVec x c
  let V0 : ℝ := sqLoss x (meanVec x)
  have hV0_eq : ∑ k : Fin N, (1 / (N : ℝ)) * normSq (y k) = V0 := by
    unfold V0 sqLoss normSq y
    rw [← Finset.mul_sum]
    field_simp [hN_ne]
  have hmean0 : ∀ c : Fin d, ∑ k : Fin N, (1 / (N : ℝ)) * y k c = 0 := by
    intro c
    rw [← Finset.mul_sum, sum_centered_eq_zero hN x c, mul_zero]
  have hsum0 : ∑ k : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  obtain ⟨s, p, hscard, hp_nn, hpsum, hpmean, hpvar⟩ :=
    exists_sparse_weights y V0 N Finset.univ (fun _ => 1 / (N : ℝ))
      (by simp)
      (fun _ _ => by positivity)
      hsum0 hmean0 (le_of_eq hV0_eq)
  let V : ℝ := ∑ k ∈ s, p k * normSq (y k)
  let C : ℝ := max (1 / 3 : ℝ) (((d : ℝ) - 1) / (2 * (d : ℝ)))
  have hC_ge_third : (1 / 3 : ℝ) ≤ C := le_max_left _ _
  have hC_ge_simp : ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ C := le_max_right _ _
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg (fun k hk => mul_nonneg (hp_nn k hk) (normSq_nonneg _))
  have hpair : ∃ i j : Fin N, normSq (fun c => (y i c + y j c) / 2) ≤ C * V := by
    by_cases hheavy : ∃ k ∈ s, (1 / 4 : ℝ) ≤ p k
    · obtain ⟨k, hks, hpk⟩ := hheavy
      by_contra hno
      push Not at hno
      have hstar := star_midpoint_identity s p y hpsum hpmean k hks
      have hkk : C * V < normSq (y k) := by
        have h0 := hno k k
        have hdiag : normSq (fun c => (y k c + y k c) / 2) = normSq (y k) := by
          unfold normSq; refine Finset.sum_congr rfl (fun c _ => by ring)
        rwa [hdiag] at h0
      have hkj : ∀ j ∈ s.erase k,
          p j * (C * V) ≤ p j * normSq (fun c => (y k c + y j c) / 2) := fun j hj =>
        mul_le_mul_of_nonneg_left (le_of_lt (hno k j)) (hp_nn j (Finset.mem_of_mem_erase hj))
      have hsum_erase_p : ∑ j ∈ s.erase k, p j = 1 - p k := by
        have := Finset.add_sum_erase s p hks; linarith
      have hsum_ge : (1 - p k) * (C * V) ≤ ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) := by
        calc (1 - p k) * (C * V) = (∑ j ∈ s.erase k, p j) * (C * V) := by rw [hsum_erase_p]
          _ = ∑ j ∈ s.erase k, p j * (C * V) := by rw [Finset.sum_mul]
          _ ≤ ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) := Finset.sum_le_sum hkj
      have hstrict : C * V < ((4 * p k - 1) / 3) * normSq (y k) +
          (4 / 3) * ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) := by
        by_cases hp_eq : p k = 1 / 4
        · have hpos_sum : 0 < ∑ j ∈ s.erase k, p j := by linarith
          have hex_pos : ∃ j ∈ s.erase k, 0 < p j := by
            by_contra hall0
            push Not at hall0
            have hle0 : ∑ j ∈ s.erase k, p j ≤ 0 := Finset.sum_nonpos (fun j hj => hall0 j hj)
            linarith
          obtain ⟨j0, hj0, hpj0⟩ := hex_pos
          have hsum_strict :
              (1 - p k) * (C * V) < ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) := by
            rw [← hsum_erase_p, Finset.sum_mul]
            exact Finset.sum_lt_sum hkj ⟨j0, hj0, mul_lt_mul_of_pos_left (hno k j0) hpj0⟩
          rw [hp_eq] at hsum_strict ⊢
          linarith
        · have hpos_w : 0 < (4 * p k - 1) / 3 := by
            have : 1 / 4 < p k := lt_of_le_of_ne hpk (Ne.symm hp_eq)
            linarith
          have hdiag_lt : ((4 * p k - 1) / 3) * (C * V) < ((4 * p k - 1) / 3) * normSq (y k) :=
            mul_lt_mul_of_pos_left hkk hpos_w
          linarith
      have hcomb : ((4 * p k - 1) / 3) * normSq (y k) +
          (4 / 3) * ∑ j ∈ s.erase k, p j * normSq (fun c => (y k c + y j c) / 2) = (1 / 3) * V := by
        rw [hstar]; ring
      have hCV : (1 / 3) * V ≤ C * V := mul_le_mul_of_nonneg_right hC_ge_third hV_nonneg
      linarith
    · push Not at hheavy
      have hdenom_pos : ∀ k ∈ s, 0 < 1 - 4 * p k := fun k hk => by linarith [hheavy k hk]
      have hs_ge5 : 5 ≤ s.card := by
        have hlt : (1 : ℝ) < (s.card : ℝ) * (1 / 4 : ℝ) := by
          calc (1 : ℝ) = ∑ k ∈ s, p k := hpsum.symm
            _ < ∑ _k ∈ s, (1 / 4 : ℝ) := by
              have hne : s.Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                subst hempty; simp at hpsum
              exact Finset.sum_lt_sum_of_nonempty hne (fun k hk => hheavy k hk)
            _ = (s.card : ℝ) * (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        have h4 : (4 : ℝ) < (s.card : ℝ) := by linarith
        have h4nat : 4 < s.card := by exact_mod_cast h4
        omega
      let S1 : ℝ := ∑ k ∈ s, p k / (1 - 4 * p k)
      let S2 : ℝ := ∑ k ∈ s, (p k) ^ 2 / (1 - 4 * p k)
      let Z : ℝ := S1 - S2
      have hcheb : S1 ≤ (s.card : ℝ) * S2 := by
        have hsq_nn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s,
            (p a - p b) ^ 2 / ((1 - 4 * p a) * (1 - 4 * p b)) :=
          Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
            div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hdenom_pos a ha)) (le_of_lt (hdenom_pos b hb)))))
        have hident : ∀ a ∈ s, ∀ b ∈ s,
            (p a - p b) ^ 2 / ((1 - 4 * p a) * (1 - 4 * p b)) =
              (p a) ^ 2 / (1 - 4 * p a) - p a * (p b / (1 - 4 * p b))
              - p b * (p a / (1 - 4 * p a)) + (p b) ^ 2 / (1 - 4 * p b) := by
          intro a ha b hb
          have ha' : 1 - 4 * p a ≠ 0 := ne_of_gt (hdenom_pos a ha)
          have hb' : 1 - 4 * p b ≠ 0 := ne_of_gt (hdenom_pos b hb)
          apply mul_left_cancel₀ (mul_ne_zero ha' hb')
          have hL : ((1 - 4 * p a) * (1 - 4 * p b)) * ((p a - p b) ^ 2 / ((1 - 4 * p a) * (1 - 4 * p b))) =
              (p a - p b) ^ 2 := mul_div_cancel₀ _ (mul_ne_zero ha' hb')
          rw [hL]
          have h1 : (1 - 4 * p a) * ((p a) ^ 2 / (1 - 4 * p a)) = (p a) ^ 2 := mul_div_cancel₀ _ ha'
          have h2 : (1 - 4 * p b) * ((p b) ^ 2 / (1 - 4 * p b)) = (p b) ^ 2 := mul_div_cancel₀ _ hb'
          have h3 : (1 - 4 * p a) * (p a / (1 - 4 * p a)) = p a := mul_div_cancel₀ _ ha'
          have h4 : (1 - 4 * p b) * (p b / (1 - 4 * p b)) = p b := mul_div_cancel₀ _ hb'
          have hR : ((1 - 4 * p a) * (1 - 4 * p b)) *
              ((p a) ^ 2 / (1 - 4 * p a) - p a * (p b / (1 - 4 * p b))
               - p b * (p a / (1 - 4 * p a)) + (p b) ^ 2 / (1 - 4 * p b)) =
              (1 - 4 * p b) * ((1 - 4 * p a) * ((p a) ^ 2 / (1 - 4 * p a)))
              - (1 - 4 * p a) * p a * ((1 - 4 * p b) * (p b / (1 - 4 * p b)))
              - (1 - 4 * p b) * p b * ((1 - 4 * p a) * (p a / (1 - 4 * p a)))
              + (1 - 4 * p a) * ((1 - 4 * p b) * ((p b) ^ 2 / (1 - 4 * p b))) := by ring
          rw [hR, h1, h2, h3, h4]
          ring
        have hsum_eq :
            ∑ a ∈ s, ∑ b ∈ s, (p a - p b) ^ 2 / ((1 - 4 * p a) * (1 - 4 * p b)) =
              2 * ((s.card : ℝ) * S2 - S1) := by
          have h1 :
              ∑ a ∈ s, ∑ b ∈ s, (p a - p b) ^ 2 / ((1 - 4 * p a) * (1 - 4 * p b)) =
              ∑ a ∈ s, ∑ b ∈ s,
                ((p a) ^ 2 / (1 - 4 * p a) - p a * (p b / (1 - 4 * p b))
                 - p b * (p a / (1 - 4 * p a)) + (p b) ^ 2 / (1 - 4 * p b)) :=
            Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hident a ha b hb))
          rw [h1]
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul, hpsum, one_mul]
          unfold S1 S2
          ring
        linarith
      have h1plusS1 : 1 + S1 = 2 * S1 - 4 * S2 := by
        have hterm : ∀ k ∈ s,
            p k + p k / (1 - 4 * p k) = 2 * (p k / (1 - 4 * p k)) - 4 * ((p k) ^ 2 / (1 - 4 * p k)) := by
          intro k hk
          have hne : 1 - 4 * p k ≠ 0 := ne_of_gt (hdenom_pos k hk)
          apply mul_left_cancel₀ hne
          have h1 : (1 - 4 * p k) * (p k / (1 - 4 * p k)) = p k := mul_div_cancel₀ _ hne
          have h2 : (1 - 4 * p k) * ((p k) ^ 2 / (1 - 4 * p k)) = (p k) ^ 2 := mul_div_cancel₀ _ hne
          calc (1 - 4 * p k) * (p k + p k / (1 - 4 * p k))
              = (1 - 4 * p k) * p k + (1 - 4 * p k) * (p k / (1 - 4 * p k)) := by ring
            _ = (1 - 4 * p k) * p k + p k := by rw [h1]
            _ = 2 * p k - 4 * (p k) ^ 2 := by ring
            _ = 2 * ((1 - 4 * p k) * (p k / (1 - 4 * p k))) - 4 * ((1 - 4 * p k) * ((p k) ^ 2 / (1 - 4 * p k))) := by
                rw [h1, h2]
            _ = (1 - 4 * p k) * (2 * (p k / (1 - 4 * p k)) - 4 * ((p k) ^ 2 / (1 - 4 * p k))) := by ring
        have htot : ∑ k ∈ s, (p k + p k / (1 - 4 * p k)) =
            ∑ k ∈ s, (2 * (p k / (1 - 4 * p k)) - 4 * ((p k) ^ 2 / (1 - 4 * p k))) :=
          Finset.sum_congr rfl hterm
        rw [Finset.sum_add_distrib, hpsum, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum] at htot
        simpa [S1, S2] using htot
      have hZ_eq :
          ∑ k ∈ s, ∑ j ∈ s.erase k, (p k * p j / (1 - 4 * p k)) = Z := by
        have hinner : ∀ k ∈ s,
            ∑ j ∈ s.erase k, (p k * p j / (1 - 4 * p k)) =
              p k / (1 - 4 * p k) - (p k) ^ 2 / (1 - 4 * p k) := by
          intro k hk
          have hre : ∀ j ∈ s.erase k, p k * p j / (1 - 4 * p k) = (p k / (1 - 4 * p k)) * p j := by
            intro j _; ring
          rw [Finset.sum_congr rfl hre, ← Finset.mul_sum]
          have her := Finset.add_sum_erase s p hk
          have hsub : ∑ j ∈ s.erase k, p j = 1 - p k := by linarith
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
      have hZ_pos : 0 < Z := by
        have hex_pos : ∃ k ∈ s, 0 < p k := by
          by_contra hall0
          push Not at hall0
          have : ∑ k ∈ s, p k ≤ 0 := Finset.sum_nonpos (fun k hk => hall0 k hk)
          linarith
        obtain ⟨k0, hk0s, hpk0⟩ := hex_pos
        have hterm_nn : ∀ k ∈ s, 0 ≤ p k * (1 - p k) / (1 - 4 * p k) := fun k hk =>
          div_nonneg (mul_nonneg (hp_nn k hk) (by linarith [hheavy k hk])) (le_of_lt (hdenom_pos k hk))
        have hterm_pos : 0 < p k0 * (1 - p k0) / (1 - 4 * p k0) :=
          div_pos (mul_pos hpk0 (by linarith [hheavy k0 hk0s])) (hdenom_pos k0 hk0s)
        have hZ_rew : Z = ∑ k ∈ s, p k * (1 - p k) / (1 - 4 * p k) := by
          unfold Z S1 S2
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        rw [hZ_rew]
        exact Finset.sum_pos' hterm_nn ⟨k0, hk0s, hterm_pos⟩
      have hlhs_eq :
          ∑ k ∈ s, ∑ j ∈ s.erase k,
              (p k * p j / (1 - 4 * p k)) * normSq (fun c => (y k c + y j c) / 2) =
            ((1 + S1) / 4) * V := by
        have hinner : ∀ k ∈ s,
            ∑ j ∈ s.erase k,
                (p k * p j / (1 - 4 * p k)) * normSq (fun c => (y k c + y j c) / 2) =
              (1 / 4) * (p k * normSq (y k)) + (1 / 4) * (p k / (1 - 4 * p k)) * V := by
          intro k hk
          have hre : ∀ j ∈ s.erase k,
              (p k * p j / (1 - 4 * p k)) * normSq (fun c => (y k c + y j c) / 2) =
                (p k / (1 - 4 * p k)) * (p j * normSq (fun c => (y k c + y j c) / 2)) := by
            intro j _; ring
          rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, star_midpoint_identity s p y hpsum hpmean k hk]
          have hne : 1 - 4 * p k ≠ 0 := ne_of_gt (hdenom_pos k hk)
          have hcancel : (p k / (1 - 4 * p k)) * (1 - 4 * p k) = p k := div_mul_cancel₀ _ hne
          unfold V
          calc (p k / (1 - 4 * p k)) *
                (((1 - 4 * p k) / 4) * normSq (y k) + (1 / 4) * ∑ i ∈ s, p i * normSq (y i))
              = (1 / 4) * (((p k / (1 - 4 * p k)) * (1 - 4 * p k)) * normSq (y k))
                + (1 / 4) * (p k / (1 - 4 * p k)) * ∑ i ∈ s, p i * normSq (y i) := by ring
            _ = (1 / 4) * (p k * normSq (y k)) + (1 / 4) * (p k / (1 - 4 * p k)) * ∑ i ∈ s, p i * normSq (y i) := by
                rw [hcancel]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : ∑ k ∈ s, (1 / 4) * (p k / (1 - 4 * p k)) * V = (1 / 4) * S1 * V := by
          have : ∀ k ∈ s, (1 / 4) * (p k / (1 - 4 * p k)) * V = ((1 / 4) * V) * (p k / (1 - 4 * p k)) := by
            intro k _; ring
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
          unfold S1; ring
        rw [h2]
        unfold V; ring
      have hscard_m1_pos : (0 : ℝ) < (s.card : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs_ge5
        linarith
      have hfrac_le : ((s.card : ℝ) - 2) / (2 * ((s.card : ℝ) - 1)) ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
        have hle_r : (s.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hscard
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hcoeff_le : (1 + S1) / 4 ≤ C * Z := by
        have h1 : (1 + S1) / 4 ≤ (((s.card : ℝ) - 2) / (2 * ((s.card : ℝ) - 1))) * Z := by
          rw [h1plusS1]
          have hdiff :
              (((s.card : ℝ) - 2) / (2 * ((s.card : ℝ) - 1))) * (S1 - S2) - (2 * S1 - 4 * S2) / 4 =
                ((s.card : ℝ) * S2 - S1) / (2 * ((s.card : ℝ) - 1)) := by
            have hne : (s.card : ℝ) - 1 ≠ 0 := ne_of_gt hscard_m1_pos
            field_simp [hne]; ring
          have hnn : 0 ≤ ((s.card : ℝ) * S2 - S1) / (2 * ((s.card : ℝ) - 1)) :=
            div_nonneg (by linarith) (by linarith)
          unfold Z; linarith
        have h2 : (((s.card : ℝ) - 2) / (2 * ((s.card : ℝ) - 1))) * Z ≤ C * Z :=
          mul_le_mul_of_nonneg_right (le_trans hfrac_le hC_ge_simp) (le_of_lt hZ_pos)
        exact le_trans h1 h2
      by_contra hno
      push Not at hno
      have hstrict :
          Z * (C * V) <
            ∑ k ∈ s, ∑ j ∈ s.erase k,
              (p k * p j / (1 - 4 * p k)) * normSq (fun c => (y k c + y j c) / 2) := by
        have hex_pair : ∃ k ∈ s, ∃ j ∈ s.erase k, 0 < p k * p j / (1 - 4 * p k) := by
          by_contra hall0
          push Not at hall0
          have hZ_le0 : Z ≤ 0 := by
            rw [← hZ_eq]
            exact Finset.sum_nonpos (fun k hk => Finset.sum_nonpos (fun j hj => hall0 k hk j hj))
          linarith
        obtain ⟨k0, hk0s, j0, hj0e, hw0_pos⟩ := hex_pair
        have hrow_le : ∀ k ∈ s,
            (∑ j ∈ s.erase k, (p k * p j / (1 - 4 * p k))) * (C * V) ≤
              ∑ j ∈ s.erase k,
                (p k * p j / (1 - 4 * p k)) * normSq (fun c => (y k c + y j c) / 2) := by
          intro k hk
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hw_nn : 0 ≤ p k * p j / (1 - 4 * p k) :=
            div_nonneg (mul_nonneg (hp_nn k hk) (hp_nn j (Finset.mem_of_mem_erase hj)))
              (le_of_lt (hdenom_pos k hk))
          exact mul_le_mul_of_nonneg_left (le_of_lt (hno k j)) hw_nn
        have hrow_lt :
            (∑ j ∈ s.erase k0, (p k0 * p j / (1 - 4 * p k0))) * (C * V) <
              ∑ j ∈ s.erase k0,
                (p k0 * p j / (1 - 4 * p k0)) * normSq (fun c => (y k0 c + y j c) / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j0, hj0e, mul_lt_mul_of_pos_left (hno k0 j0) hw0_pos⟩
          have hw_nn : 0 ≤ p k0 * p j / (1 - 4 * p k0) :=
            div_nonneg (mul_nonneg (hp_nn k0 hk0s) (hp_nn j (Finset.mem_of_mem_erase hj)))
              (le_of_lt (hdenom_pos k0 hk0s))
          exact mul_le_mul_of_nonneg_left (le_of_lt (hno k0 j)) hw_nn
        rw [← hZ_eq, Finset.sum_mul]
        exact Finset.sum_lt_sum hrow_le ⟨k0, hk0s, hrow_lt⟩
      have hbound : ((1 + S1) / 4) * V ≤ (C * Z) * V :=
        mul_le_mul_of_nonneg_right hcoeff_le hV_nonneg
      linarith
  obtain ⟨i, j, hij⟩ := hpair
  refine ⟨i, j, ?_⟩
  rw [sqLoss_eq_bias_variance hN x (fun c => (x i c + x j c) / 2)]
  have hshift : normSq (fun c => (x i c + x j c) / 2 - meanVec x c) =
      normSq (fun c => (y i c + y j c) / 2) := by
    unfold normSq y; refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [hshift]
  have hC_nn : 0 ≤ C := le_trans (by norm_num) hC_ge_third
  have hV_le : C * V ≤ C * V0 := mul_le_mul_of_nonneg_left hpvar hC_nn
  have h1plusC : 1 + C = max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) := by
    unfold C
    rw [add_max]
    congr 1
    · norm_num
    · have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne]; ring
  rw [← h1plusC]
  linarith

/-- Theorem 2 (COLT 2025 Exact Matching All-d Lower Bound for n = 2):
For every d ≥ 1, there exists a finite multiset D ⊂ ℝ^d with L_D* > 0 for which every midpoint
(with replacement) incurs loss ≥ max(4/3, (3d-1)/(2d)) * L_D*. -/
theorem mean_selection_n2_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ (N : ℕ) (x : Fin N → Fin d → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧
      ∀ i j : Fin N,
        max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  by_cases hd3 : d ≤ 3
  · have hmax : max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) = 4 / 3 := by
      apply max_eq_left
      have hd_le3 : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    rw [hmax]
    let c0 : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hd⟩
    let x : Fin 4 → Fin d → ℝ := fun k c => if k = 3 ∧ c = c0 then 1 else 0
    have hm : ∀ c : Fin d, meanVec x c = if c = c0 then 1 / 4 else 0 := by
      intro c
      by_cases hc : c = c0
      · subst hc; simp [meanVec, x]
      · simp [meanVec, x, hc]
    have hloss : sqLoss x (meanVec x) = 3 / 16 := by
      unfold sqLoss
      rw [Finset.sum_comm]
      have hcoord : ∀ c : Fin d, ∑ k : Fin 4, (x k c - meanVec x c) ^ 2 =
          if c = c0 then 3 / 4 else 0 := by
        intro c
        by_cases hc : c = c0
        · subst hc; simp [x, hm, Fin.sum_univ_four]; norm_num
        · simp [x, hm, hc]
      simp_rw [hcoord]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    refine ⟨4, x, by omega, by rw [hloss]; norm_num, ?_⟩
    intro i j
    have h4 : 1 ≤ (4 : ℕ) := by omega
    rw [sqLoss_eq_bias_variance h4 x (fun c => (x i c + x j c) / 2), hloss]
    have hterm0 : (1 / 16 : ℝ) ≤ normSq (fun c => (x i c + x j c) / 2 - meanVec x c) := by
      have hle : ((x i c0 + x j c0) / 2 - meanVec x c0) ^ 2 ≤
          normSq (fun c => (x i c + x j c) / 2 - meanVec x c) := by
        unfold normSq
        exact Finset.single_le_sum
          (f := fun c : Fin d => ((x i c + x j c) / 2 - meanVec x c) ^ 2)
          (fun c _ => sq_nonneg _) (Finset.mem_univ c0)
      have hc0 : (1 / 16 : ℝ) ≤ ((x i c0 + x j c0) / 2 - meanVec x c0) ^ 2 := by
        rw [hm c0]; simp only [↓reduceIte]
        fin_cases i <;> fin_cases j <;> simp [x] <;> norm_num
      linarith
    linarith
  · have hd4 : 4 ≤ d := by omega
    have hmax : max (4 / 3 : ℝ) ((3 * (d : ℝ) - 1) / (2 * (d : ℝ))) =
        (3 * (d : ℝ) - 1) / (2 * (d : ℝ)) := by
      apply max_eq_right
      have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    rw [hmax]
    let α : ℝ := (1 + Real.sqrt ((d : ℝ) + 1)) / (d : ℝ)
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1_pos
    have hα_quad : (d : ℝ) * α ^ 2 = 2 * α + 1 := by
      have hsq : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (le_of_lt hd1_pos)
      unfold α
      field_simp [hd_ne]
      nlinarith [hsq]
    let x : Fin (d + 1) → Fin d → ℝ :=
      fun k c => if k.1 < d then (if k.1 = c.1 then 1 else 0) else α
    let m0 : ℝ := (1 + α) / ((d : ℝ) + 1)
    have hmean_x : ∀ c : Fin d, meanVec x c = m0 := by
      intro c
      unfold meanVec m0
      have hsum_k : ∑ k : Fin (d + 1), x k c = 1 + α := by
        rw [Fin.sum_univ_castSucc]
        have hlast : x (Fin.last d) c = α := by simp [x]
        rw [hlast]
        have hhead : ∑ k : Fin d, x k.castSucc c = 1 := by
          have heq : ∀ k : Fin d, x k.castSucc c = if k = c then 1 else 0 := by
            intro k
            simp [x, Fin.ext_iff]
          simp_rw [heq]
          simp
        rw [hhead]
      rw [hsum_k]
      push_cast
      rfl
    have hnorm_vert : ∀ k : Fin (d + 1), normSq (fun c => x k c - meanVec x c) = (d : ℝ) / ((d : ℝ) + 1) := by
      intro k
      unfold normSq
      simp_rw [hmean_x]
      by_cases hk : k.1 < d
      · let kc : Fin d := ⟨k.1, hk⟩
        have heq : ∀ c : Fin d, (x k c - m0) ^ 2 = if c = kc then (1 - m0) ^ 2 else m0 ^ 2 := by
          intro c
          by_cases hck : c = kc
          · subst hck; simp [x, hk, kc]
          · have hne : k.1 ≠ c.1 := fun h => hck (Fin.ext h.symm)
            simp [x, hk, hne, hck]
        simp_rw [heq]
        have hsum_if :
            ∑ c : Fin d, (if c = kc then (1 - m0) ^ 2 else m0 ^ 2) =
              (1 - m0) ^ 2 + ((d : ℝ) - 1) * m0 ^ 2 := by
          rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
          simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
            Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_one, one_mul]
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd
          rw [hcast]
        rw [hsum_if]
        unfold m0
        field_simp [hd1_ne]
        nlinarith [hα_quad]
      · have heq : ∀ c : Fin d, (x k c - m0) ^ 2 = (α - m0) ^ 2 := by
          intro c; simp [x, hk]
        simp_rw [heq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold m0
        field_simp [hd1_ne]
        nlinarith [hα_quad]
    have hloss : sqLoss x (meanVec x) = (d : ℝ) / ((d : ℝ) + 1) := by
      unfold sqLoss
      have hre : ∀ k : Fin (d + 1), ∑ c : Fin d, (x k c - meanVec x c) ^ 2 = (d : ℝ) / ((d : ℝ) + 1) :=
        fun k => hnorm_vert k
      simp_rw [hre]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hd1_ne]
    have hpair_dist : ∀ i j : Fin (d + 1), i ≠ j → normSq (fun c => x i c - x j c) = 2 := by
      intro i j hij
      unfold normSq
      by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
      · let ic : Fin d := ⟨i.1, hi⟩
        let jc : Fin d := ⟨j.1, hj⟩
        have hicj : ic ≠ jc := fun h => hij (Fin.ext (congrArg (fun z : Fin d => z.1) h))
        have heq : ∀ c : Fin d, (x i c - x j c) ^ 2 =
            (if c = ic then (1 : ℝ) else 0) + (if c = jc then (1 : ℝ) else 0) := by
          intro c
          by_cases hci : c = ic
          · subst hci
            have hne_j : j.1 ≠ ic.1 := fun h => hicj (Fin.ext h.symm)
            simp [x, hi, hj, ic, hicj, hne_j]
          · by_cases hcj : c = jc
            · subst hcj
              have hne_i : i.1 ≠ jc.1 := fun h => hicj (Fin.ext h)
              simp [x, hi, hj, jc, hci, hne_i]
            · have hne_i : i.1 ≠ c.1 := fun h => hci (Fin.ext h.symm)
              have hne_j : j.1 ≠ c.1 := fun h => hcj (Fin.ext h.symm)
              simp [x, hi, hj, hci, hcj, hne_i, hne_j]
        simp_rw [heq]
        rw [Finset.sum_add_distrib]
        simp
        norm_num
      · let ic : Fin d := ⟨i.1, hi⟩
        have heq : ∀ c : Fin d, (x i c - x j c) ^ 2 =
            if c = ic then (1 - α) ^ 2 else α ^ 2 := by
          intro c
          by_cases hci : c = ic
          · subst hci; simp [x, hi, hj, ic]
          · have hne_i : i.1 ≠ c.1 := fun h => hci (Fin.ext h.symm)
            simp [x, hi, hj, hci, hne_i]
        simp_rw [heq]
        rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
          Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_one, one_mul]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd
        rw [hcast]
        linarith [hα_quad]
      · let jc : Fin d := ⟨j.1, hj⟩
        have heq : ∀ c : Fin d, (x i c - x j c) ^ 2 =
            if c = jc then (α - 1) ^ 2 else α ^ 2 := by
          intro c
          by_cases hcj : c = jc
          · subst hcj; simp [x, hi, hj, jc]
          · have hne_j : j.1 ≠ c.1 := fun h => hcj (Fin.ext h.symm)
            simp [x, hi, hj, hcj, hne_j]
        simp_rw [heq]
        rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
          Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_one, one_mul]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd
        rw [hcast]
        linarith [hα_quad]
      · exfalso
        have hi_eq : i.1 = d := by omega
        have hj_eq : j.1 = d := by omega
        exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
    have hd1_ge1 : 1 ≤ d + 1 := by omega
    refine ⟨d + 1, x, hd1_ge1, ?_, ?_⟩
    · rw [hloss]; exact div_pos hd_pos hd1_pos
    · intro i j
      rw [sqLoss_eq_bias_variance hd1_ge1 x (fun c => (x i c + x j c) / 2), hloss]
      have hmid_lb : ((d : ℝ) - 1) / (2 * ((d : ℝ) + 1)) ≤
          normSq (fun c => (x i c + x j c) / 2 - meanVec x c) := by
        by_cases hij : i = j
        · subst hij
          have heq : normSq (fun c => (x i c + x i c) / 2 - meanVec x c) =
              normSq (fun c => x i c - meanVec x c) := by
            unfold normSq; refine Finset.sum_congr rfl (fun c _ => by ring)
          rw [heq, hnorm_vert i]
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        · have hpar :
              normSq (fun c => (x i c + x j c) / 2 - meanVec x c) =
                (1 / 2) * (normSq (fun c => x i c - meanVec x c) + normSq (fun c => x j c - meanVec x c))
                  - (1 / 4) * normSq (fun c => x i c - x j c) := by
            unfold normSq
            have hpt : ∀ c : Fin d,
                ((x i c + x j c) / 2 - meanVec x c) ^ 2 =
                  (1 / 2) * ((x i c - meanVec x c) ^ 2 + (x j c - meanVec x c) ^ 2)
                    - (1 / 4) * (x i c - x j c) ^ 2 := by
              intro c; ring
            simp_rw [hpt]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
          rw [hpar, hnorm_vert i, hnorm_vert j, hpair_dist i j hij]
          field_simp [hd1_ne]
          ring_nf
          exact le_refl _
      have hgoal_eq :
          (3 * (d : ℝ) - 1) / (2 * (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) =
            (d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) - 1) / (2 * ((d : ℝ) + 1)) := by
        field_simp [hd_ne, hd1_ne]; ring
      linarith

/-- 5 distinct integer points in ℤ⁴ for Theorem 3 (8 copies of apex + 3 copies of each tetrahedron vertex). -/
private def val5 : Fin 5 → Fin 4 → ℝ
  | 0, 0 => 3  | 0, 1 => 0  | 0, 2 => 0  | 0, 3 => 0
  | 1, 0 => -2 | 1, 1 => 4  | 1, 2 => 4  | 1, 3 => 4
  | 2, 0 => -2 | 2, 1 => 4  | 2, 2 => -4 | 2, 3 => -4
  | 3, 0 => -2 | 3, 1 => -4 | 3, 2 => 4  | 3, 3 => -4
  | 4, 0 => -2 | 4, 1 => -4 | 4, 2 => -4 | 4, 3 => 4

private def cls20 (k : Fin 20) : Fin 5 :=
  if k.1 < 8 then 0
  else if k.1 < 11 then 1
  else if k.1 < 14 then 2
  else if k.1 < 17 then 3
  else 4

private def x20 (k : Fin 20) (c : Fin 4) : ℝ := val5 (cls20 k) c

private lemma pair_normSq_val5 (a b : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 a c + val5 b c) / 2) := by
  unfold normSq
  fin_cases a <;> fin_cases b <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5_0 (b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 0 c + val5 b c + val5 e c) / 3) := by
  unfold normSq
  fin_cases b <;> fin_cases e <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5_1 (b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 1 c + val5 b c + val5 e c) / 3) := by
  unfold normSq
  fin_cases b <;> fin_cases e <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5_2 (b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 2 c + val5 b c + val5 e c) / 3) := by
  unfold normSq
  fin_cases b <;> fin_cases e <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5_3 (b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 3 c + val5 b c + val5 e c) / 3) := by
  unfold normSq
  fin_cases b <;> fin_cases e <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5_4 (b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 4 c + val5 b c + val5 e c) / 3) := by
  unfold normSq
  fin_cases b <;> fin_cases e <;> simp [val5, Fin.sum_univ_four] <;> norm_num

private lemma triple_normSq_val5 (a b e : Fin 5) :
    (64 / 9 : ℝ) ≤ normSq (fun c => (val5 a c + val5 b c + val5 e c) / 3) := by
  fin_cases a
  · exact triple_normSq_val5_0 b e
  · exact triple_normSq_val5_1 b e
  · exact triple_normSq_val5_2 b e
  · exact triple_normSq_val5_3 b e
  · exact triple_normSq_val5_4 b e

/-- Theorem 3 (COLT 2025 n = 3 Counterexample in ℝ⁴, covering both exact-3 and at-most-3):
There exists a finite multiset D ⊂ ℝ⁴ with L_D* > 0 for which every 1-, 2-, and 3-point average
(with replacement) incurs loss ≥ (943/783) * L_D* > (6/5) * L_D*. -/
theorem mean_selection_d4_n3_lower :
    ∃ (N : ℕ) (x : Fin N → Fin 4 → ℝ),
      1 ≤ N ∧ 0 < sqLoss x (meanVec x) ∧ (6 / 5 : ℝ) < 943 / 783 ∧
      (∀ i j : Fin N,
        (943 / 783 : ℝ) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c) / 2)) ∧
      (∀ i j k : Fin N,
        (943 / 783 : ℝ) * sqLoss x (meanVec x) ≤
          sqLoss x (fun c => (x i c + x j c + x k c) / 3)) := by
  have hm : ∀ c : Fin 4, meanVec x20 c = 0 := by
    intro c
    fin_cases c <;> simp [meanVec, x20, cls20, val5, Fin.sum_univ_succ] <;> norm_num
  have hloss : sqLoss x20 (meanVec x20) = 174 / 5 := by
    simp [sqLoss, hm, x20, cls20, val5, Fin.sum_univ_succ]
    norm_num
  have h20 : 1 ≤ (20 : ℕ) := by omega
  refine ⟨20, x20, h20, by rw [hloss]; norm_num, by norm_num, ?_, ?_⟩
  · intro i j
    rw [sqLoss_eq_bias_variance h20 x20 (fun c => (x20 i c + x20 j c) / 2), hloss]
    have hshift : normSq (fun c => (x20 i c + x20 j c) / 2 - meanVec x20 c) =
        normSq (fun c => (val5 (cls20 i) c + val5 (cls20 j) c) / 2) := by
      unfold normSq
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only
      rw [hm c, sub_zero]
      rfl
    rw [hshift]
    have hlb := pair_normSq_val5 (cls20 i) (cls20 j)
    linarith
  · intro i j k
    rw [sqLoss_eq_bias_variance h20 x20 (fun c => (x20 i c + x20 j c + x20 k c) / 3), hloss]
    have hshift : normSq (fun c => (x20 i c + x20 j c + x20 k c) / 3 - meanVec x20 c) =
        normSq (fun c => (val5 (cls20 i) c + val5 (cls20 j) c + val5 (cls20 k) c) / 3) := by
      unfold normSq
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only
      rw [hm c, sub_zero]
      rfl
    rw [hshift]
    have hlb := triple_normSq_val5 (cls20 i) (cls20 j) (cls20 k)
    linarith

end MathStudio.PS1_COLT25_MeanSelection
