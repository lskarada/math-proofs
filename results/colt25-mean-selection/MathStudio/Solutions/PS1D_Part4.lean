import MathStudio.Solutions.PS1D_Part3

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

/-- Choose `λ ∈ [0, 1]` so that `qhat_i = (1 - λ) p_i + λ qtM (d+1) p_i` satisfies
`∑ Φ(p_i, qhat_i) ≥ C_m` and either `λ = 0` or `∑ Φ(p_i, qhat_i) = C_m`. -/
lemma lemma8_choose_lambda {d : ℕ} (hd : 7 ≤ d)
    (p : Fin (d + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hp_lt : ∀ i, p i < 1 / 6) :
    let m := d + 1
    let Cm : ℝ := (m : ℝ) / ((m : ℝ) - 6)
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      let qhat := fun i => (1 - lam) * p i + lam * qtM m (p i)
      (Cm ≤ ∑ i, phiVal (p i) (qhat i)) ∧
      (0 < lam → ∑ i, phiVal (p i) (qhat i) = Cm) := by
  intro m Cm
  let A : ℝ := ∑ i, phiVal (p i) (p i)
  let B : ℝ := ∑ i, phiVal (p i) (qtM m (p i))
  have hm8 : 8 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm6_pos : (0 : ℝ) < (m : ℝ) - 6 := by
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    linarith
  have hB_ge : Cm ≤ B := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => qtM_phi_ge hm8 (hp i) (hp_lt i))
    have h2 : ∑ i : Fin (d + 1), (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (p i - 1 / (m : ℝ))) = Cm := by
      have hrew : ∀ i : Fin (d + 1),
          1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (p i - 1 / (m : ℝ)) =
          (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * p i + (1 / ((m : ℝ) - 6) - (m : ℝ) / ((m : ℝ) - 6) ^ 2) := fun i => by
        field_simp [ne_of_gt hm6_pos, ne_of_gt hm_pos]; ring
      rw [Finset.sum_congr rfl (fun i _ => hrew i), Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_eq : ((d + 1 : ℕ) : ℝ) = (m : ℝ) := rfl
      rw [hm_eq]; dsimp only [Cm]
      field_simp [ne_of_gt hm6_pos]; ring
    linarith only [h1, h2]
  have hphi_lin : ∀ lam : ℝ,
      ∑ i, phiVal (p i) ((1 - lam) * p i + lam * qtM m (p i)) = (1 - lam) * A + lam * B := by
    intro lam
    have hpt : ∀ i : Fin (d + 1),
        phiVal (p i) ((1 - lam) * p i + lam * qtM m (p i)) =
        (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM m (p i)) := fun i => by
      have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
      have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
      unfold phiVal; field_simp [h49, h49r]; ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hA_ge : Cm ≤ A
  · refine ⟨0, le_refl 0, by norm_num, ?_, fun h => (lt_irrefl 0 h).elim⟩
    dsimp only []; rw [hphi_lin 0]; linarith
  · push_neg at hA_ge
    have hBA : 0 < B - A := by linarith
    let lam := (Cm - A) / (B - A)
    have hlam0 : 0 < lam := div_pos (by linarith) hBA
    have hlam1 : lam ≤ 1 := by rw [div_le_one hBA]; linarith
    refine ⟨lam, le_of_lt hlam0, hlam1, ?_, fun _ => ?_⟩
    · dsimp only []; rw [hphi_lin lam]
      have heq : (1 - lam) * A + lam * B = Cm := by dsimp only [lam]; field_simp [ne_of_gt hBA]; ring
      linarith
    · dsimp only []; rw [hphi_lin lam]; dsimp only [lam]; field_simp [ne_of_gt hBA]; ring

/-- Core Eq 1 (Cross-Term Cancellation) and Eq 2 (Row `k*`) for Lemma 8:
If `I_- = {i | 0 < p i ∧ g i < 0}` is nonempty and `k* ∈ argmax_{I_-} p_k` (with `y = p k*`),
then `I_+ = {i | 0 < p i ∧ 0 ≤ g i}` is nonempty and there exists `i* ∈ I_+` such that
`(qhat k* / p k*) * (1 - 2 p i* - 2 y) * F(i*) < Qhat_+ - Qhat_-`,
where `F(i*) = 1 + 2 ∑_{k ∈ I_+ \ {i*}} p_k / (1 - 2 p i* - 2 p_k)`. -/
lemma lemma8_eq1_eq2 {d : ℕ}
    (p qhat g : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (hq_ge : ∀ i, p i ≤ qhat i)
    (hMg : ∀ i, p i * g i + ∑ k ∈ Finset.univ.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) = qhat i)
    (Im Ip : Finset (Fin (d + 1)))
    (hIm_def : Im = Finset.univ.filter (fun i => 0 < p i ∧ g i < 0))
    (hIp_def : Ip = Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i))
    (kstar : Fin (d + 1)) (hkstar : kstar ∈ Im)
    (hkstar_max : ∀ k ∈ Im, p k ≤ p kstar) :
    ∃ istar ∈ Ip,
      (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) *
        (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) <
      (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) := by
  have hIm_mem : ∀ k ∈ Im, 0 < p k ∧ g k < 0 := fun k hk => by
    rw [hIm_def] at hk; exact (Finset.mem_filter.mp hk).2
  have hIp_mem : ∀ i ∈ Ip, 0 < p i ∧ 0 ≤ g i := fun i hi => by
    rw [hIp_def] at hi; exact (Finset.mem_filter.mp hi).2
  have hdisj : Disjoint Ip Im := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    linarith [(hIp_mem i hi1).2, (hIm_mem i hi2).2]
  have hactive_union : ∀ k : Fin (d + 1), 0 < p k → k ∈ Ip ∨ k ∈ Im := by
    intro k hpk; by_cases hgk : 0 ≤ g k
    · left; rw [hIp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk, hgk⟩
    · right; rw [hIm_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk, lt_of_not_ge hgk⟩
  -- Helper: split a sum over `univ.erase i` into `Ip.erase i` + `Im.erase i` (dropping `p k = 0`)
  have hsplit_active : ∀ (i : Fin (d + 1)) (f : Fin (d + 1) → ℝ),
      (∀ k, p k = 0 → f k = 0) →
      ∑ k ∈ Finset.univ.erase i, f k = (∑ k ∈ Ip.erase i, f k) + (∑ k ∈ Im.erase i, f k) := by
    intro i f hf0
    have hdisj_e : Disjoint (Ip.erase i) (Im.erase i) :=
      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
    rw [← Finset.sum_union hdisj_e]
    symm; refine Finset.sum_subset ?_ (fun k hk hnot => ?_)
    · intro k hk; rcases Finset.mem_union.mp hk with h1 | h2
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2).1, Finset.mem_univ _⟩
    · have hpk0 : p k = 0 := by
        by_contra hne
        have hpos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hne)
        have hne_i : k ≠ i := (Finset.mem_erase.mp hk).1
        rcases hactive_union k hpos with h1 | h2
        · exact hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_i, h1⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_i, h2⟩))
      exact hf0 k hpk0
  -- Eq 2: Row kstar (strict inequality because `p kstar * g kstar < 0`!)
  have hpkstar_pos : 0 < p kstar := (hIm_mem kstar hkstar).1
  have hgkstar_neg : g kstar < 0 := (hIm_mem kstar hkstar).2
  have hEq2 : qhat kstar / p kstar < ∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar) := by
    have hM := hMg kstar
    have hsp := hsplit_active kstar
      (fun k => p kstar * p k * (g kstar + g k) / (1 - 2 * p kstar - 2 * p k))
      (fun k hpk0 => by rw [hpk0]; ring)
    rw [hsp] at hM
    have hIp_erase : Ip.erase kstar = Ip := Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj hkstar)
    rw [hIp_erase] at hM
    have hIm_le : ∑ k ∈ Im.erase kstar, p kstar * p k * (g kstar + g k) / (1 - 2 * p kstar - 2 * p k) ≤ 0 := by
      refine Finset.sum_nonpos (fun k hk => ?_)
      have hkm := hIm_mem k (Finset.mem_erase.mp hk).2
      have hden : 0 < 1 - 2 * p kstar - 2 * p k := by linarith [hp_lt kstar, hp_lt k]
      have hnum : p kstar * p k * (g kstar + g k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hpkstar_pos) (le_of_lt hkm.1)) (by linarith [hgkstar_neg, hkm.2])
      exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    have hIp_le : ∑ i ∈ Ip, p kstar * p i * (g kstar + g i) / (1 - 2 * p kstar - 2 * p i) ≤
        p kstar * ∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun i hi => ?_)
      have him := hIp_mem i hi
      have hden : 0 < 1 - 2 * p i - 2 * p kstar := by linarith [hp_lt i, hp_lt kstar]
      have hdeq : 1 - 2 * p kstar - 2 * p i = 1 - 2 * p i - 2 * p kstar := by ring
      rw [hdeq]
      have hdiff : p kstar * (p i * g i / (1 - 2 * p i - 2 * p kstar)) -
          p kstar * p i * (g kstar + g i) / (1 - 2 * p i - 2 * p kstar) =
          p kstar * p i * (-g kstar) / (1 - 2 * p i - 2 * p kstar) := by ring
      have hnn : 0 ≤ p kstar * p i * (-g kstar) / (1 - 2 * p i - 2 * p kstar) := by
        have : 0 < -g kstar := by linarith
        have := him.1
        positivity
      linarith only [hdiff, hnn]
    have hdiag_neg : p kstar * g kstar < 0 := mul_neg_of_pos_of_neg hpkstar_pos hgkstar_neg
    have hmul : qhat kstar < p kstar * ∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar) := by
      linarith only [hM, hIm_le, hIp_le, hdiag_neg]
    exact (div_lt_iff₀' hpkstar_pos).mpr hmul
  -- Eq 1: Cross-term cancellation `∑_{Ip} (M g)_i - ∑_{Im} (M g)_k`
  have hEq1 : ∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) ≤
      (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) := by
    have hsum_Ip : ∑ i ∈ Ip, qhat i =
        (∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) +
        (∑ i ∈ Ip, ∑ k ∈ Im, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k)) := by
      have h1 : ∀ i ∈ Ip, qhat i = p i * g i +
          (∑ k ∈ Ip.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k)) +
          (∑ k ∈ Im, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k)) := by
        intro i hi
        have hM := hMg i
        have hsp := hsplit_active i
          (fun k => p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k))
          (fun k hpk0 => by rw [hpk0]; ring)
        have hIm_e : Im.erase i = Im := Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisj hi)
        rw [hsp, hIm_e] at hM; linarith only [hM]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsym_Ip : ∑ i ∈ Ip, ∑ k ∈ Ip.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) =
          ∑ i ∈ Ip, p i * g i * (2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) := by
        have hsplit_g : ∀ i ∈ Ip, ∑ k ∈ Ip.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) =
            (∑ k ∈ Ip, if i ≠ k then p i * p k * g i / (1 - 2 * p i - 2 * p k) else 0) +
            (∑ k ∈ Ip, if i ≠ k then p i * p k * g k / (1 - 2 * p i - 2 * p k) else 0) := by
          intro i _
          have hfilt : Ip.filter (fun k => i ≠ k) = Ip.erase i := by ext k; simp [ne_comm, and_comm]
          rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [Finset.sum_congr rfl hsplit_g, Finset.sum_add_distrib]
        have hswap : (∑ i ∈ Ip, ∑ k ∈ Ip, if i ≠ k then p i * p k * g k / (1 - 2 * p i - 2 * p k) else (0 : ℝ)) =
            ∑ i ∈ Ip, ∑ k ∈ Ip, if i ≠ k then p i * p k * g i / (1 - 2 * p i - 2 * p k) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          by_cases hik : i ≠ k
          · rw [if_pos hik, if_pos hik.symm]
            have : 1 - 2 * p k - 2 * p i = 1 - 2 * p i - 2 * p k := by ring
            rw [this]; ring
          · have hik' : ¬ k ≠ i := fun h => hik h.symm
            rw [if_neg hik, if_neg hik']
        rw [hswap, ← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfilt : Ip.filter (fun k => i ≠ k) = Ip.erase i := by ext k; simp [ne_comm, and_comm]
        rw [← Finset.sum_filter, hfilt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      have hcomb : (∑ i ∈ Ip, p i * g i) +
          (∑ i ∈ Ip, p i * g i * (2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) =
          ∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith only [hsym_Ip, hcomb]
    have hsum_Im : ∑ k ∈ Im, qhat k ≤
        ∑ i ∈ Ip, ∑ k ∈ Im, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) := by
      have h1 : ∀ k ∈ Im, qhat k ≤ ∑ i ∈ Ip, p k * p i * (g k + g i) / (1 - 2 * p k - 2 * p i) := by
        intro k hk
        have hM := hMg k
        have hsp := hsplit_active k
          (fun j => p k * p j * (g k + g j) / (1 - 2 * p k - 2 * p j))
          (fun j hpj0 => by rw [hpj0]; ring)
        have hIp_e : Ip.erase k = Ip := Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj hk)
        rw [hsp, hIp_e] at hM
        have hkm := hIm_mem k hk
        have hdiag : p k * g k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hkm.1) (le_of_lt hkm.2)
        have hIm_le : ∑ j ∈ Im.erase k, p k * p j * (g k + g j) / (1 - 2 * p k - 2 * p j) ≤ 0 := by
          refine Finset.sum_nonpos (fun j hj => ?_)
          have hjm := hIm_mem j (Finset.mem_erase.mp hj).2
          have hden : 0 < 1 - 2 * p k - 2 * p j := by linarith [hp_lt k, hp_lt j]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hkm.1) (le_of_lt hjm.1)) (by linarith [hkm.2, hjm.2])) (le_of_lt hden)
        linarith only [hM, hdiag, hIm_le]
      calc ∑ k ∈ Im, qhat k
          ≤ ∑ k ∈ Im, ∑ i ∈ Ip, p k * p i * (g k + g i) / (1 - 2 * p k - 2 * p i) := Finset.sum_le_sum h1
        _ = ∑ i ∈ Ip, ∑ k ∈ Im, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
            have : 1 - 2 * p k - 2 * p i = 1 - 2 * p i - 2 * p k := by ring
            rw [this]; ring
    linarith only [hsum_Ip, hsum_Im]
  -- Combine Eq 1 and Eq 2 by contradiction to extract `istar ∈ Ip`!
  have hb_pos : 0 < qhat kstar / p kstar := by
    have : 0 < qhat kstar := lt_of_lt_of_le hpkstar_pos (hq_ge kstar)
    exact div_pos this hpkstar_pos
  let b : ℝ := qhat kstar / p kstar
  let Qdiff : ℝ := (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k)
  have hQdiff_nn : 0 ≤ Qdiff := by
    have hnn : 0 ≤ ∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have him := hIp_mem i hi
      have hF : 0 ≤ 1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) := by
        have hsum_nn : 0 ≤ ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
        linarith
      exact mul_nonneg (mul_nonneg (le_of_lt him.1) him.2) hF
    linarith only [hEq1, hnn]
  by_contra hall
  push_neg at hall
  have hsum_ineq : Qdiff * (∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar)) ≤
      b * (∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have him := hIp_mem i hi
    have hden : 0 < 1 - 2 * p i - 2 * p kstar := by linarith [hp_lt i, hp_lt kstar]
    have hmul := mul_le_mul_of_nonneg_left (hall i hi) (div_nonneg (mul_nonneg (le_of_lt him.1) him.2) (le_of_lt hden))
    have hL : p i * g i / (1 - 2 * p i - 2 * p kstar) * Qdiff = Qdiff * (p i * g i / (1 - 2 * p i - 2 * p kstar)) := by ring
    have hR : p i * g i / (1 - 2 * p i - 2 * p kstar) *
        (b * (1 - 2 * p i - 2 * p kstar) * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) =
        b * (p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) := by
      have hc := div_mul_cancel₀ (p i * g i) (ne_of_gt hden)
      calc p i * g i / (1 - 2 * p i - 2 * p kstar) *
            (b * (1 - 2 * p i - 2 * p kstar) * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)))
          = (p i * g i / (1 - 2 * p i - 2 * p kstar) * (1 - 2 * p i - 2 * p kstar)) *
            (b * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) := by ring
        _ = (p i * g i) * (b * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) := by rw [hc]
        _ = b * (p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k))) := by ring
    linarith only [hmul, hL, hR]
  have hlt_zero : 0 = Qdiff ∨ 0 < Qdiff := eq_or_lt_of_le hQdiff_nn
  rcases hlt_zero with hQ0 | hQpos
  · have hEq1_0 : ∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) = 0 := by
      have hnn : 0 ≤ ∑ i ∈ Ip, p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) := by
        refine Finset.sum_nonneg (fun i hi => ?_)
        have him := hIp_mem i hi
        have hF : 0 ≤ 1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) := by
          have : 0 ≤ ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) :=
            Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
          linarith
        exact mul_nonneg (mul_nonneg (le_of_lt him.1) him.2) hF
      linarith only [hEq1, hQ0, hnn]
    have hEq2_0 : ∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have him := hIp_mem i hi
      have hF_pos : 0 < 1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) := by
        have : 0 ≤ ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
        linarith
      have hterm0 : p i * g i * (1 + 2 * ∑ k ∈ Ip.erase i, p k / (1 - 2 * p i - 2 * p k)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
          have hjm := hIp_mem j hj
          have : 0 ≤ 1 + 2 * ∑ k ∈ Ip.erase j, p k / (1 - 2 * p j - 2 * p k) := by
            have : 0 ≤ ∑ k ∈ Ip.erase j, p k / (1 - 2 * p j - 2 * p k) :=
              Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt j, hp_lt k]))
            linarith
          exact mul_nonneg (mul_nonneg (le_of_lt hjm.1) hjm.2) this)).mp hEq1_0 i hi
      have hpg0 : p i * g i = 0 := (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hF_pos)
      rw [hpg0, zero_div]
    linarith only [hEq2, hEq2_0, hb_pos]
  · have hbound : Qdiff * (∑ i ∈ Ip, p i * g i / (1 - 2 * p i - 2 * p kstar)) ≤ b * Qdiff :=
      le_trans hsum_ineq (mul_le_mul_of_nonneg_left hEq1 (le_of_lt hb_pos))
    nlinarith only [hQpos, hEq2, hbound]

/-! ### Wave 3B Part 1: Universal Lemma 8 Core Helpers & Tier 1 (`d ≥ 17`) -/

/-- Universal 1-step `λ`-elimination for Lemma 8: eliminates `R2` and `λ` completely whenever
`f1(1) > 0` and `(B_hi - Cm) * f1(0) + (Cm - A_hi) * f1(1) > 0`. -/
lemma lemma8_comb_pos {lam A B A_hi B_hi Cm f1_0 f1_1 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA : A ≤ A_hi) (hB : B ≤ B_hi) (hAC : A_hi < Cm)
    (hPhi_ge : Cm ≤ (1 - lam) * A + lam * B)
    (h11 : 0 < f1_1)
    (hcomb : 0 < (B_hi - Cm) * f1_0 + (Cm - A_hi) * f1_1) :
    0 < (1 - lam) * f1_0 + lam * f1_1 := by
  have hPhi_hi : Cm ≤ (1 - lam) * A_hi + lam * B_hi := by nlinarith
  by_cases h1 : lam = 1
  · rw [h1]; linarith
  have h1m : 0 < 1 - lam := by linarith [lt_of_le_of_ne hlam1 h1]
  have hlam_pos : 0 < lam := by
    by_contra h
    have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
    rw [h0] at hPhi_hi; linarith
  have hBC : Cm < B_hi := by
    have hdiff : (1 - lam) * (Cm - A_hi) ≤ lam * (B_hi - Cm) := by linarith
    have hpos1 : 0 < (1 - lam) * (Cm - A_hi) := mul_pos h1m (by linarith)
    nlinarith only [hdiff, hpos1, hlam_pos]
  have hmul : (B_hi - Cm) * ((1 - lam) * f1_0 + lam * f1_1) =
      (1 - lam) * ((B_hi - Cm) * f1_0 + (Cm - A_hi) * f1_1) +
      ((1 - lam) * A_hi + lam * B_hi - Cm) * f1_1 := by ring
  have hpos : 0 < (B_hi - Cm) * ((1 - lam) * f1_0 + lam * f1_1) := by
    rw [hmul]
    have ht1 : 0 < (1 - lam) * ((B_hi - Cm) * f1_0 + (Cm - A_hi) * f1_1) := mul_pos h1m hcomb
    have ht2 : 0 ≤ ((1 - lam) * A_hi + lam * B_hi - Cm) * f1_1 := mul_nonneg (by linarith) (le_of_lt h11)
    linarith
  nlinarith only [hBC, hpos]

/-- Universal `λ_0`-split lemma (works for ANY real `lam0` without needing `0 ≤ lam0 ≤ 1`!):
if `f1(1) > 0`, `f1(lam0) > 0`, `f2(0) > 0`, and `f2(lam0) > 0`, then for every `lam ∈ [0, 1]`,
either `f1(lam) > 0` or `f2(lam) > 0`. -/
lemma lemma8_lam_split {lam lam0 f1_0 f1_1 f2_0 f2_1 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hf11 : 0 < f1_1) (hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1)
    (hf20 : 0 < f2_0) (hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1) :
    0 < (1 - lam) * f1_0 + lam * f1_1 ∨ 0 < (1 - lam) * f2_0 + lam * f2_1 := by
  by_cases h : lam ≤ lam0
  · right
    by_cases h0 : lam = 0
    · rw [h0]; linarith
    · have hlp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
      have hl0p : 0 < lam0 := lt_of_lt_of_le hlp h
      have hid : lam0 * ((1 - lam) * f2_0 + lam * f2_1) =
          lam * ((1 - lam0) * f2_0 + lam0 * f2_1) + (lam0 - lam) * f2_0 := by ring
      nlinarith
  · left
    push_neg at h
    by_cases h1 : lam = 1
    · rw [h1]; linarith
    · have h1l : 0 < 1 - lam := by linarith [lt_of_le_of_ne hlam1 h1]
      have h1l0 : 0 < 1 - lam0 := by linarith
      have hid : (1 - lam0) * ((1 - lam) * f1_0 + lam * f1_1) =
          (1 - lam) * ((1 - lam0) * f1_0 + lam0 * f1_1) + (lam - lam0) * f1_1 := by ring
      nlinarith

/-- Universal upper bound `qtM m x ≤ (64 / 10) * x` for all `m ≥ 8` and `x ∈ [0, 161 / 1000]`. -/
lemma qtM_le_64_10 {m : ℕ} (hm : 8 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 161 / 1000) :
    qtM m x ≤ (64 / 10 : ℝ) * x := by
  have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by linarith
  have h1x : 0 < 1 - x := by linarith
  unfold qtM; split_ifs with h
  · have h16 : (1 : ℝ) - 6 * x ≥ 1 / 4 := by
      have : x * (m : ℝ) ≤ 1 := (le_div_iff₀ hm_pos).mp h
      nlinarith [hx0, hm_r, this]
    rw [div_le_iff₀ (by linarith : 0 < 1 - 6 * x)]; nlinarith
  · refine max_le (by linarith) ?_
    unfold qMinM
    rw [div_le_iff₀ (by positivity : 0 < ((m : ℝ) - 6) ^ 2 * (1 - x))]
    set dm : ℝ := (m : ℝ) - 8
    have hdm : 0 ≤ dm := by dsimp only [dm]; linarith
    have hid : (64 / 10 : ℝ) * x * (((m : ℝ) - 6) ^ 2 * (1 - x)) -
        ((m : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * (m : ℝ) * x + 6 * x - 8) =
        dm ^ 2 * (x * (27 - 17 * x) / 5) +
        dm * (x * (28 + 112 * x) / 5) +
        (832 * x ^ 2 - 382 * x + 40) / 5 := by dsimp only [dm]; ring
    have hc2 : 0 ≤ x * (27 - 17 * x) / 5 := by nlinarith
    have hc1 : 0 ≤ x * (28 + 112 * x) / 5 := by nlinarith
    have hc0 : 0 ≤ (832 * x ^ 2 - 382 * x + 40) / 5 := by
      have hu : 0 ≤ 161 / 1000 - x := by linarith
      have hsq : 832 * x ^ 2 - 382 * x + 40 =
          832 * (161 / 1000 - x) ^ 2 + (114096 / 1000) * (161 / 1000 - x) + 64272 / 1000000 := by ring
      nlinarith only [hu, hsq, sq_nonneg (161 / 1000 - x)]
    have hnn : 0 ≤ dm ^ 2 * (x * (27 - 17 * x) / 5) + dm * (x * (28 + 112 * x) / 5) +
        (832 * x ^ 2 - 382 * x + 40) / 5 := by positivity
    linarith only [hid, hnn]

/-- Universal small-`P` elimination for Lemma 8: whenever `P = ∑_{I_+} p_i ≤ 161 / 1000`
and all `p_i ≤ 161 / 1000` (`d ≥ 7`), the inequality from `lemma8_eq1_eq2` is impossible! -/
lemma lemma8_small_P {d : ℕ} (hd : 7 ≤ d)
    (p qhat : Fin (d + 1) → ℝ) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (hq_def : ∀ i, qhat i = (1 - lam) * p i + lam * qtM (d + 1) (p i))
    (Im Ip : Finset (Fin (d + 1))) (hdisj : Disjoint Ip Im)
    (hsum_part : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1)
    (hP_le : ∑ i ∈ Ip, p i ≤ 161 / 1000)
    (kstar : Fin (d + 1)) (hkstar : kstar ∈ Im) (hpkstar_pos : 0 < p kstar)
    (istar : Fin (d + 1)) (histar : istar ∈ Ip)
    (hcontra : (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) *
        (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) <
      (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k)) : False := by
  have hm8 : 8 ≤ d + 1 := by omega
  have hqt_ge : ∀ i, p i ≤ qhat i := fun i => by
    rw [hq_def i]
    have h1 := (qtM_bounds hm8 (hp i) (by linarith [hp_hi i])).1
    nlinarith
  have hq_hi : ∀ i, qhat i ≤ (64 / 10 : ℝ) * p i := fun i => by
    rw [hq_def i]
    have h1 := qtM_le_64_10 hm8 (hp i) (hp_hi i)
    nlinarith [hp i, hlam0, hlam1, h1]
  have hQp : ∑ i ∈ Ip, qhat i ≤ (64 / 10 : ℝ) * (161 / 1000) := by
    calc ∑ i ∈ Ip, qhat i ≤ ∑ i ∈ Ip, (64 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hq_hi i)
      _ = (64 / 10 : ℝ) * ∑ i ∈ Ip, p i := by rw [← Finset.mul_sum]
      _ ≤ (64 / 10 : ℝ) * (161 / 1000) := by nlinarith
  have hQm : 1 - (161 / 1000 : ℝ) ≤ ∑ k ∈ Im, qhat k := by
    have h1 : ∑ k ∈ Im, p k ≤ ∑ k ∈ Im, qhat k := Finset.sum_le_sum (fun k _ => hqt_ge k)
    linarith
  have hLHS_ge : (356 / 1000 : ℝ) ≤
      (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) *
        (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
    have hbt : 1 ≤ qhat kstar / p kstar := (one_le_div hpkstar_pos).mpr (hqt_ge kstar)
    have hfac : (356 / 1000 : ℝ) ≤ 1 - 2 * p istar - 2 * p kstar := by
      linarith [hp_hi istar, hp_hi kstar]
    have hF : 1 ≤ 1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) := by
      have hnn : 0 ≤ ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) :=
        Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_hi istar, hp_hi k]))
      linarith
    have hstep1 : (356 / 1000 : ℝ) ≤ (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) := by
      nlinarith only [hbt, hfac]
    nlinarith only [hstep1, hF]
  linarith

/-- `qMinM m x` is decreasing in `m` for `8 ≤ m1 ≤ m2` and `1 / m1 ≤ x < 1 / 6`,
hence `qtM m x` is decreasing in `m` for ALL `8 ≤ m1 ≤ m2` and ALL `x ∈ [0, 1 / 6)`. -/
lemma qtM_anti_m {m1 m2 : ℕ} (hm1 : 8 ≤ m1) (hm12 : m1 ≤ m2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    qtM m2 x ≤ qtM m1 x := by
  have hm2 : 8 ≤ m2 := le_trans hm1 hm12
  have hm1_r : (8 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1
  have hm12_r : (m1 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm12
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m2 : ℝ) := by linarith
  have hm16 : (0 : ℝ) < (m1 : ℝ) - 6 := by linarith
  have hm26 : (0 : ℝ) < (m2 : ℝ) - 6 := by linarith
  have h1x : 0 < 1 - x := by linarith
  by_cases h1 : x ≤ 1 / (m1 : ℝ)
  · have hqt1 : qtM m1 x = x / (1 - 6 * x) := by unfold qtM; rw [if_pos h1]
    rw [hqt1]; exact (qtM_bounds hm2 hx0 hx1).2
  · push_neg at h1
    have h2 : ¬ x ≤ 1 / (m2 : ℝ) := by
      push_neg
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hm1_pos hm12_r) h1
    have hqt1 : qtM m1 x = max x (qMinM m1 x) := by unfold qtM; rw [if_neg (not_le.mpr h1)]
    have hqt2 : qtM m2 x = max x (qMinM m2 x) := by unfold qtM; rw [if_neg h2]
    rw [hqt1, hqt2]
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    unfold qMinM
    have hid : ((m1 : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * (m1 : ℝ) * x + 6 * x - 8) / (((m1 : ℝ) - 6) ^ 2 * (1 - x)) -
        ((m2 : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * (m2 : ℝ) * x + 6 * x - 8) / (((m2 : ℝ) - 6) ^ 2 * (1 - x)) =
        2 * ((m2 : ℝ) - (m1 : ℝ)) * (4 - 9 * x) * (((m1 : ℝ) * x - 1) * ((m2 : ℝ) - 6) + ((m2 : ℝ) * x - 1) * ((m1 : ℝ) - 6)) /
          (((m1 : ℝ) - 6) ^ 2 * ((m2 : ℝ) - 6) ^ 2 * (1 - x)) := by
      field_simp [ne_of_gt hm16, ne_of_gt hm26, ne_of_gt h1x]; ring
    have hmx1 : 0 < (m1 : ℝ) * x - 1 := by
      have : 1 < x * (m1 : ℝ) := (div_lt_iff₀ hm1_pos).mp h1
      linarith
    have hmx2 : 0 < (m2 : ℝ) * x - 1 := by nlinarith
    have h49 : 0 < 4 - 9 * x := by linarith
    have hdm : 0 ≤ (m2 : ℝ) - (m1 : ℝ) := by linarith
    have hnn : 0 ≤ 2 * ((m2 : ℝ) - (m1 : ℝ)) * (4 - 9 * x) *
        (((m1 : ℝ) * x - 1) * ((m2 : ℝ) - 6) + ((m2 : ℝ) * x - 1) * ((m1 : ℝ) - 6)) /
        (((m1 : ℝ) - 6) ^ 2 * ((m2 : ℝ) - 6) ^ 2 * (1 - x)) := by positivity
    linarith only [hid, hnn]

/-- Exact slope monotonicity of `Φ(x, qtM m x)` for `8 ≤ m ≤ 35`:
for any `0 ≤ x ≤ u < 1 / 6` with `u > 0`, `phiVal x (qtM m x) ≤ (phiVal u (qtM m u) / u) * x`. -/
lemma phiVal_qtM_le_slope {m : ℕ} (hm8 : 8 ≤ m) (hm35 : m ≤ 35)
    {x u : ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u) (hu_pos : 0 < u) (hu1 : u < 1 / 6) :
    phiVal x (qtM m x) ≤ (phiVal u (qtM m u) / u) * x := by
  have hm_r8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by linarith
  have hphi_eq : ∀ z : ℝ, 0 ≤ z → z < 1 / 6 →
      phiVal z (qtM m z) =
        if z ≤ 1 / (m : ℝ) then z / (1 - 6 * z)
        else 1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (z - 1 / (m : ℝ)) := by
    intro z hz0 hz1
    have h16 : 0 < 1 - 6 * z := by linarith
    have h16r : 1 - z * 6 ≠ 0 := by linarith
    have h49 : 0 < 4 - 9 * z := by linarith
    have h49r : 4 - z * 9 ≠ 0 := by linarith
    have h1z : 0 < 1 - z := by linarith
    unfold qtM phiVal; split_ifs with h
    · field_simp [ne_of_gt h49, h49r, ne_of_gt h16, h16r]; ring
    · push_neg at h
      rw [max_eq_right (qMinM_ge_self hm8 hm35 (le_of_lt h) (le_of_lt hz1))]
      unfold qMinM
      field_simp [ne_of_gt h49, h49r, ne_of_gt h1z, ne_of_gt hm6, ne_of_gt hm_pos]; ring
  rw [hphi_eq x hx0 (lt_of_le_of_lt hxu hu1), hphi_eq u (le_of_lt hu_pos) hu1]
  have h16x : 0 < 1 - 6 * x := by linarith
  have h16u : 0 < 1 - 6 * u := by linarith
  by_cases hx_le : x ≤ 1 / (m : ℝ) <;> by_cases hu_le : u ≤ 1 / (m : ℝ)
  · rw [if_pos hx_le, if_pos hu_le]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h16x hu_pos]
    have hcancel : u / (1 - 6 * u) * x * (1 - 6 * x) - x * u =
        x * u * (6 * (u - x)) / (1 - 6 * u) := by
      have h16ur : 1 - u * 6 ≠ 0 := by linarith
      field_simp [ne_of_gt h16u, h16ur]; ring
    have hnn : 0 ≤ x * u * (6 * (u - x)) / (1 - 6 * u) := by
      have : 0 ≤ u - x := by linarith
      positivity
    linarith only [hcancel, hnn]
  · rw [if_pos hx_le, if_neg hu_le]
    push_neg at hu_le
    have hstep1 : x / (1 - 6 * x) ≤ ((m : ℝ) / ((m : ℝ) - 6)) * x := by
      have hmx : x * (m : ℝ) ≤ 1 := (le_div_iff₀ hm_pos).mp hx_le
      have hid : ((m : ℝ) / ((m : ℝ) - 6)) * x - x / (1 - 6 * x) =
          6 * x * (1 - (m : ℝ) * x) / (((m : ℝ) - 6) * (1 - 6 * x)) := by
        have h16xr : 1 - x * 6 ≠ 0 := by linarith
        field_simp [ne_of_gt hm6, ne_of_gt h16x, h16xr]; ring
      have hnn : 0 ≤ 6 * x * (1 - (m : ℝ) * x) / (((m : ℝ) - 6) * (1 - 6 * x)) := by
        have : 0 ≤ 1 - (m : ℝ) * x := by linarith
        positivity
      linarith only [hid, hnn]
    have hstep2 : (m : ℝ) / ((m : ℝ) - 6) ≤
        (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (u - 1 / (m : ℝ))) / u := by
      have hmu : 1 < u * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hu_le
      have hid : (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (u - 1 / (m : ℝ))) / u -
          (m : ℝ) / ((m : ℝ) - 6) =
          6 * ((m : ℝ) * u - 1) / (((m : ℝ) - 6) ^ 2 * u) := by
        field_simp [ne_of_gt hm6, ne_of_gt hm_pos, ne_of_gt hu_pos]; ring
      have hnn : 0 ≤ 6 * ((m : ℝ) * u - 1) / (((m : ℝ) - 6) ^ 2 * u) := by
        have : 0 ≤ (m : ℝ) * u - 1 := by linarith
        positivity
      linarith only [hid, hnn]
    nlinarith
  · exact absurd (le_trans hxu hu_le) hx_le
  · rw [if_neg hx_le, if_neg hu_le]
    push_neg at hx_le hu_le
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (le_of_lt hx_le)
    have hid : (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (u - 1 / (m : ℝ))) / u * x -
        (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (x - 1 / (m : ℝ))) =
        6 * (u - x) / (((m : ℝ) - 6) ^ 2 * u) := by
      field_simp [ne_of_gt hm6, ne_of_gt hm_pos, ne_of_gt hu_pos]; ring
    have hnn : 0 ≤ 6 * (u - x) / (((m : ℝ) - 6) ^ 2 * u) := by
      have : 0 ≤ u - x := by linarith
      positivity
    linarith only [hid, hnn]

/-- Universal upper bound on `A = ∑ phiVal (p i) (p i)`: `A ≤ 1 + 6 * τ / (4 - 9 * τ)`. -/
lemma phiVal_self_sum_le {d : ℕ} (p : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {τ : ℝ} (hτ_hi : τ < 4 / 9) (hp_hi : ∀ i, p i ≤ τ) :
    ∑ i, phiVal (p i) (p i) ≤ 1 + 6 * τ / (4 - 9 * τ) := by
  have h49τ : 0 < 4 - 9 * τ := by linarith
  have hpt : ∀ i : Fin (d + 1), phiVal (p i) (p i) ≤ p i + (6 * τ / (4 - 9 * τ)) * p i := by
    intro i
    have hsub := phiVal_self_sub (lt_of_le_of_lt (hp_hi i) hτ_hi)
    have h49i : 0 < 4 - 9 * p i := by linarith [hp_hi i]
    have hle : 6 * (p i) ^ 2 / (4 - 9 * p i) ≤ (6 * τ / (4 - 9 * τ)) * p i := by
      have hid : (6 * τ / (4 - 9 * τ)) * p i - 6 * (p i) ^ 2 / (4 - 9 * p i) =
          24 * p i * (τ - p i) / ((4 - 9 * τ) * (4 - 9 * p i)) := by
        have h49τr : 4 - τ * 9 ≠ 0 := by linarith
        have h49ir : 4 - p i * 9 ≠ 0 := by linarith
        field_simp [ne_of_gt h49τ, h49τr, ne_of_gt h49i, h49ir]; ring
      have hnn : 0 ≤ 24 * p i * (τ - p i) / ((4 - 9 * τ) * (4 - 9 * p i)) := by
        have : 0 ≤ p i := hp i; have : 0 ≤ τ - p i := by linarith [hp_hi i]
        positivity
      linarith only [hid, hnn]
    linarith only [hsub, hle]
  calc ∑ i, phiVal (p i) (p i)
      ≤ ∑ i, (p i + (6 * τ / (4 - 9 * τ)) * p i) := Finset.sum_le_sum (fun i _ => hpt i)
    _ = (∑ i, p i) + (6 * τ / (4 - 9 * τ)) * (∑ i, p i) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 + 6 * τ / (4 - 9 * τ) := by rw [hp_sum]; ring

/-- Cauchy-Schwarz / Titu lower bound on `F(i*)`:
for `Ip` with `P = ∑_{Ip} p_i`, `i* ∈ Ip`, `r = |Ip \ {i*}| ≥ 1`, and `r ≤ r_hi`:
`1 + 2 * (P - p i*) / (1 - 2 * p i* - 2 * (P - p i*) / r_hi) ≤ F(i*)`. -/
lemma lemma8_F_lower {d : ℕ}
    (p : Fin (d + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (Ip : Finset (Fin (d + 1))) (istar : Fin (d + 1)) (histar : istar ∈ Ip)
    (hP_gt : p istar < ∑ i ∈ Ip, p i)
    {r_hi : ℝ} (hr_le : ((Ip.erase istar).card : ℝ) ≤ r_hi) :
    let P := ∑ i ∈ Ip, p i
    let x := p istar
    1 + 2 * (P - x) / (1 - 2 * x - 2 * (P - x) / r_hi) ≤
      1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * x - 2 * p k) := by
  intro P x
  let S := Ip.erase istar
  have hS_sum : ∑ k ∈ S, p k = P - x := by
    have := Finset.add_sum_erase Ip p histar
    dsimp only [P, x, S]; linarith
  have hPx_pos : 0 < P - x := by linarith
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_sum; linarith
  have hr_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS_ne
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_pos hr_le
  -- Apply `sum_sq_div_ge` to active subset `S_pos = S.filter (0 < p ·)`
  let Spos := S.filter (fun k => 0 < p k)
  have hSpos_p : ∑ k ∈ Spos, p k = P - x := by
    rw [← hS_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
    exact le_antisymm (not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩))) (hp k)
  have hSpos_sum_eq : ∑ k ∈ S, p k / (1 - 2 * x - 2 * p k) =
      ∑ k ∈ Spos, (p k) ^ 2 / (p k * (1 - 2 * x - 2 * p k)) := by
    have h1 : ∑ k ∈ S, p k / (1 - 2 * x - 2 * p k) =
        ∑ k ∈ Spos, p k / (1 - 2 * x - 2 * p k) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
      have h0 : p k = 0 := le_antisymm (not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩))) (hp k)
      rw [h0, zero_div]
    rw [h1]; refine Finset.sum_congr rfl (fun k hk => ?_)
    have hpk : 0 < p k := (Finset.mem_filter.mp hk).2
    have hd : 0 < 1 - 2 * x - 2 * p k := by linarith [hp_lt istar, hp_lt k]
    field_simp [ne_of_gt hpk, ne_of_gt hd]
  have hSpos_ne : Spos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hSpos_p; linarith
  have hV_pos : 0 < ∑ k ∈ Spos, p k * (1 - 2 * x - 2 * p k) := by
    refine Finset.sum_pos (fun k hk => ?_) hSpos_ne
    have hpk : 0 < p k := (Finset.mem_filter.mp hk).2
    have hd : 0 < 1 - 2 * x - 2 * p k := by linarith [hp_lt istar, hp_lt k]
    positivity
  have htitu := sum_sq_div_ge Spos p (fun k => p k * (1 - 2 * x - 2 * p k))
    (fun k hk => by
      have hpk : 0 < p k := (Finset.mem_filter.mp hk).2
      have hd : 0 < 1 - 2 * x - 2 * p k := by linarith [hp_lt istar, hp_lt k]
      positivity) hV_pos
  rw [hSpos_p] at htitu
  -- Upper bound denominator `∑_{Spos} p_k (1 - 2 x - 2 p_k)` via Cauchy-Schwarz on `∑ p_k^2`
  have hcs_sq : (P - x) ^ 2 / r_hi ≤ ∑ k ∈ Spos, (p k) ^ 2 := by
    have hcs := sum_sq_div_ge Spos p (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
      (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_pos.mpr hSpos_ne)
    rw [hSpos_p, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hdiv1 : ∑ k ∈ Spos, (p k) ^ 2 / (1 : ℝ) = ∑ k ∈ Spos, (p k) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => div_one _)
    rw [hdiv1] at hcs
    have hcard_le : (Spos.card : ℝ) ≤ r_hi := by
      have : Spos.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      have : (Spos.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast this
      linarith
    have hcard_pos : (0 : ℝ) < (Spos.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSpos_ne
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hcard_pos hcard_le) hcs
  have hV_le : ∑ k ∈ Spos, p k * (1 - 2 * x - 2 * p k) ≤ (P - x) * (1 - 2 * x - 2 * (P - x) / r_hi) := by
    have hexp : ∑ k ∈ Spos, p k * (1 - 2 * x - 2 * p k) =
        (1 - 2 * x) * (∑ k ∈ Spos, p k) - 2 * ∑ k ∈ Spos, (p k) ^ 2 := by
      have hpt : ∀ k ∈ Spos, p k * (1 - 2 * x - 2 * p k) = (1 - 2 * x) * p k - 2 * (p k) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hSpos_p]
    have hring : (P - x) * (1 - 2 * x - 2 * (P - x) / r_hi) = (1 - 2 * x) * (P - x) - 2 * ((P - x) ^ 2 / r_hi) := by
      field_simp [ne_of_gt hr_hi_pos]
    linarith only [hcs_sq, hring]
  have hden_pos : 0 < 1 - 2 * x - 2 * (P - x) / r_hi := by
    have : 0 < (P - x) * (1 - 2 * x - 2 * (P - x) / r_hi) := lt_of_lt_of_le hV_pos hV_le
    nlinarith
  have hstep : (P - x) / (1 - 2 * x - 2 * (P - x) / r_hi) ≤ (P - x) ^ 2 / ∑ k ∈ Spos, p k * (1 - 2 * x - 2 * p k) := by
    have heq : (P - x) / (1 - 2 * x - 2 * (P - x) / r_hi) =
        (P - x) ^ 2 / ((P - x) * (1 - 2 * x - 2 * (P - x) / r_hi)) := by
      field_simp [ne_of_gt hPx_pos, ne_of_gt hden_pos]
    rw [heq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hV_pos hV_le
  have hS_ge : (P - x) / (1 - 2 * x - 2 * (P - x) / r_hi) ≤ ∑ k ∈ Ip.erase istar, p k / (1 - 2 * x - 2 * p k) := by
    rw [hSpos_sum_eq]; exact le_trans hstep htitu
  dsimp only [P, x] at hS_ge ⊢
  rw [mul_div_assoc]; linarith only [hS_ge]

/-- Monotonicity of `(1 - 2 * x - 2 * y) * (1 + 2 * (P - x) / (1 - 2 * x - 2 * (P - x) / r))` in `x`:
minimized at `x = τ` for all `0 ≤ x ≤ τ ≤ 161 / 1000`, `0 ≤ y ≤ τ`, `1 ≤ r`, `τ ≤ P ≤ min 1 ((r + 1) * τ)`. -/
lemma lemma8_F_mono_x {x y τ P r : ℝ}
    (hx0 : 0 ≤ x) (hxτ : x ≤ τ) (hτ_hi : τ ≤ 161 / 1000)
    (hy0 : 0 ≤ y) (hyτ : y ≤ τ) (hr1 : 1 ≤ r)
    (hP_lo : τ ≤ P) (hP_hi1 : P ≤ 1) (hP_hir : P ≤ (r + 1) * τ) :
    (1 - 2 * τ - 2 * y) * (1 + 2 * (P - τ) / (1 - 2 * τ - 2 * (P - τ) / r)) ≤
      (1 - 2 * x - 2 * y) * (1 + 2 * (P - x) / (1 - 2 * x - 2 * (P - x) / r)) := by
  have hr_pos : 0 < r := by linarith
  have hDt_pos : 0 < 1 - 2 * τ - 2 * (P - τ) / r := by
    have h1 : (P - τ) / r ≤ τ := (div_le_iff₀ hr_pos).mpr (by nlinarith only [hP_hir])
    rw [mul_div_assoc]; linarith [hτ_hi, h1]
  have hDx_pos : 0 < 1 - 2 * x - 2 * (P - x) / r := by
    have h1 : (P - x) / r ≤ τ + (τ - x) / r := by
      rw [div_le_iff₀ hr_pos]
      have : (τ + (τ - x) / r) * r = τ * r + (τ - x) := by field_simp [ne_of_gt hr_pos]
      nlinarith only [hP_hir, this]
    have h2 : (τ - x) / r ≤ τ - x := div_le_self (by linarith) hr1
    rw [mul_div_assoc]; linarith [hτ_hi, hxτ, h1, h2]
  set q : ℝ := P - τ
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 - τ := by dsimp only [q]; linarith
  have hqr : q ≤ r * τ := by dsimp only [q]; nlinarith only [hP_hir]
  -- Q(x, y, q) is linear in x, linear in y, concave quadratic in q!
  let Q : ℝ → ℝ → ℝ → ℝ := fun x' y' q' =>
    r ^ 2 * (2 * q' * y' + 4 * τ * x' + 2 * τ * y' - 2 * τ - 2 * x' - y' + 1) +
    r * (-2 * q' ^ 2 + 4 * q' * x' - 2 * q' + 2 * τ ^ 2 - 2 * τ * x' - τ + x') +
    2 * q' * (q' + τ - x')
  have hdiff_id :
      (1 - 2 * x - 2 * y) * (1 + 2 * (P - x) / (1 - 2 * x - 2 * (P - x) / r)) -
      (1 - 2 * τ - 2 * y) * (1 + 2 * (P - τ) / (1 - 2 * τ - 2 * (P - τ) / r)) =
      4 * (τ - x) * Q x y q / ((r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * x) - 2 * (q + τ - x))) := by
    have hP_eq : P = τ + q := by dsimp only [q]; ring
    have h1 : 1 - 2 * τ - 2 * (P - τ) / r = (r * (1 - 2 * τ) - 2 * q) / r := by
      dsimp only [q]; field_simp [ne_of_gt hr_pos]
    have h2 : 1 - 2 * x - 2 * (P - x) / r = (r * (1 - 2 * x) - 2 * (q + τ - x)) / r := by
      dsimp only [q]; field_simp [ne_of_gt hr_pos]; ring
    have h1p : 0 < r * (1 - 2 * τ) - 2 * q :=
      (div_pos_iff_of_pos_right hr_pos).mp (by rw [← h1]; exact hDt_pos)
    have h2p : 0 < r * (1 - 2 * x) - 2 * (q + τ - x) :=
      (div_pos_iff_of_pos_right hr_pos).mp (by rw [← h2]; exact hDx_pos)
    have hterm_t : 1 + 2 * (P - τ) / (1 - 2 * τ - 2 * (P - τ) / r) =
        (r * (1 - 2 * τ) + 2 * (r - 1) * q) / (r * (1 - 2 * τ) - 2 * q) := by
      rw [h1, hP_eq]; rw [div_div_eq_mul_div]; rw [eq_div_iff (ne_of_gt h1p)]
      have : (1 : ℝ) * (r * (1 - 2 * τ) - 2 * q) + 2 * (τ + q - τ) * r = r * (1 - 2 * τ) + 2 * (r - 1) * q := by ring
      have hc := div_mul_cancel₀ (2 * (τ + q - τ) * r) (ne_of_gt h1p)
      calc (1 + 2 * (τ + q - τ) * r / (r * (1 - 2 * τ) - 2 * q)) * (r * (1 - 2 * τ) - 2 * q)
          = 1 * (r * (1 - 2 * τ) - 2 * q) + 2 * (τ + q - τ) * r / (r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * τ) - 2 * q) := by ring
        _ = 1 * (r * (1 - 2 * τ) - 2 * q) + 2 * (τ + q - τ) * r := by rw [hc]
        _ = r * (1 - 2 * τ) + 2 * (r - 1) * q := this
    have hterm_x : 1 + 2 * (P - x) / (1 - 2 * x - 2 * (P - x) / r) =
        (r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x)) / (r * (1 - 2 * x) - 2 * (q + τ - x)) := by
      rw [h2, hP_eq]; rw [div_div_eq_mul_div]; rw [eq_div_iff (ne_of_gt h2p)]
      have hc := div_mul_cancel₀ (2 * (τ + q - x) * r) (ne_of_gt h2p)
      calc (1 + 2 * (τ + q - x) * r / (r * (1 - 2 * x) - 2 * (q + τ - x))) * (r * (1 - 2 * x) - 2 * (q + τ - x))
          = 1 * (r * (1 - 2 * x) - 2 * (q + τ - x)) + 2 * (τ + q - x) * r / (r * (1 - 2 * x) - 2 * (q + τ - x)) * (r * (1 - 2 * x) - 2 * (q + τ - x)) := by ring
        _ = 1 * (r * (1 - 2 * x) - 2 * (q + τ - x)) + 2 * (τ + q - x) * r := by rw [hc]
        _ = r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x) := by ring
    rw [hterm_t, hterm_x]; dsimp only [Q]
    rw [eq_div_iff (ne_of_gt (mul_pos h1p h2p))]
    have hc1 := div_mul_cancel₀ (r * (1 - 2 * τ) + 2 * (r - 1) * q) (ne_of_gt h1p)
    have hc2 := div_mul_cancel₀ (r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x)) (ne_of_gt h2p)
    calc ((1 - 2 * x - 2 * y) * ((r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x)) / (r * (1 - 2 * x) - 2 * (q + τ - x))) -
          (1 - 2 * τ - 2 * y) * ((r * (1 - 2 * τ) + 2 * (r - 1) * q) / (r * (1 - 2 * τ) - 2 * q))) *
          ((r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * x) - 2 * (q + τ - x)))
        = (1 - 2 * x - 2 * y) * (r * (1 - 2 * τ) - 2 * q) *
            ((r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x)) / (r * (1 - 2 * x) - 2 * (q + τ - x)) * (r * (1 - 2 * x) - 2 * (q + τ - x))) -
          (1 - 2 * τ - 2 * y) * (r * (1 - 2 * x) - 2 * (q + τ - x)) *
            ((r * (1 - 2 * τ) + 2 * (r - 1) * q) / (r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * τ) - 2 * q)) := by ring
      _ = (1 - 2 * x - 2 * y) * (r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * x) + 2 * (r - 1) * (q + τ - x)) -
          (1 - 2 * τ - 2 * y) * (r * (1 - 2 * x) - 2 * (q + τ - x)) * (r * (1 - 2 * τ) + 2 * (r - 1) * q) := by rw [hc1, hc2]
      _ = 4 * (τ - x) * (r ^ 2 * (2 * q * y + 4 * τ * x + 2 * τ * y - 2 * τ - 2 * x - y + 1) +
            r * (-2 * q ^ 2 + 4 * q * x - 2 * q + 2 * τ ^ 2 - 2 * τ * x - τ + x) + 2 * q * (q + τ - x)) := by ring
  -- Prove `0 ≤ Q x' y' q'` at the 4 (x', y') corners for `q' = 0` and `q' = q_hi := min (1 - τ) (r * τ)`!
  have hQ_corners : ∀ x' ∈ ({0, τ} : Finset ℝ), ∀ y' ∈ ({0, τ} : Finset ℝ),
      0 ≤ Q x' y' 0 ∧ 0 ≤ Q x' y' (min (1 - τ) (r * τ)) := by
    intro x' hx' y' hy'
    have hτ0 : 0 ≤ τ := le_trans hx0 hxτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rw [hx', hy']
    · constructor
      · dsimp only [Q]; nlinarith only [hr1, hτ0, hτ_hi]
      · by_cases hm : 1 - τ ≤ r * τ
        · rw [min_eq_left hm]; dsimp only [Q]
          have hr5 : 5 ≤ r := by nlinarith only [hm, hτ0, hτ_hi]
          have hfac : r ^ 2 * (2 * (1 - τ) * 0 + 4 * τ * 0 + 2 * τ * 0 - 2 * τ - 2 * 0 - 0 + 1) +
              r * (-2 * (1 - τ) ^ 2 + 4 * (1 - τ) * 0 - 2 * (1 - τ) + 2 * τ ^ 2 - 2 * τ * 0 - τ + 0) +
              2 * (1 - τ) * (1 - τ + τ - 0) =
              (r - 5) ^ 2 * (1 - 2 * τ) + (r - 5) * (6 - 15 * τ) + (7 - 27 * τ) := by ring
          rw [hfac]
          have : 0 ≤ r - 5 := by linarith
          have : 0 ≤ 1 - 2 * τ := by linarith
          have : 0 ≤ 6 - 15 * τ := by linarith
          have : 0 ≤ 7 - 27 * τ := by linarith
          positivity
        · push_neg at hm; rw [min_eq_right (le_of_lt hm)]; dsimp only [Q]
          have hrt : r * τ ≤ 1 - τ := le_of_lt hm
          have hfac : r ^ 2 * (2 * (r * τ) * 0 + 4 * τ * 0 + 2 * τ * 0 - 2 * τ - 2 * 0 - 0 + 1) +
              r * (-2 * (r * τ) ^ 2 + 4 * (r * τ) * 0 - 2 * (r * τ) + 2 * τ ^ 2 - 2 * τ * 0 - τ + 0) +
              2 * (r * τ) * (r * τ + τ - 0) =
              r * (r * (1 - 4 * τ - 2 * τ * (r * τ - τ)) - τ * (1 - 4 * τ)) := by ring
          rw [hfac]
          have hinner : 1 - 6 * τ + 4 * τ ^ 2 ≤ 1 - 4 * τ - 2 * τ * (r * τ - τ) := by
            nlinarith only [hrt, hτ0]
          have hmain : 0 ≤ r * (1 - 4 * τ - 2 * τ * (r * τ - τ)) - τ * (1 - 4 * τ) := by
            nlinarith only [hinner, hr1, hτ0, hτ_hi]
          exact mul_nonneg (le_of_lt hr_pos) hmain
    · constructor
      · dsimp only [Q]; nlinarith only [hr1, hτ0, hτ_hi]
      · by_cases hm : 1 - τ ≤ r * τ
        · rw [min_eq_left hm]; dsimp only [Q]
          have hr5 : 5 ≤ r := by nlinarith only [hm, hτ0, hτ_hi]
          have hfac : r ^ 2 * (2 * (1 - τ) * τ + 4 * τ * 0 + 2 * τ * τ - 2 * τ - 2 * 0 - τ + 1) +
              r * (-2 * (1 - τ) ^ 2 + 4 * (1 - τ) * 0 - 2 * (1 - τ) + 2 * τ ^ 2 - 2 * τ * 0 - τ + 0) +
              2 * (1 - τ) * (1 - τ + τ - 0) =
              (r - 5) ^ 2 * (1 - τ) + (r - 5) * (6 - 5 * τ) + (7 - 2 * τ) := by ring
          rw [hfac]
          have : 0 ≤ r - 5 := by linarith
          have : 0 ≤ 1 - τ := by linarith
          have : 0 ≤ 6 - 5 * τ := by linarith
          have : 0 ≤ 7 - 2 * τ := by linarith
          positivity
        · push_neg at hm; rw [min_eq_right (le_of_lt hm)]; dsimp only [Q]
          have hfac : r ^ 2 * (2 * (r * τ) * τ + 4 * τ * 0 + 2 * τ * τ - 2 * τ - 2 * 0 - τ + 1) +
              r * (-2 * (r * τ) ^ 2 + 4 * (r * τ) * 0 - 2 * (r * τ) + 2 * τ ^ 2 - 2 * τ * 0 - τ + 0) +
              2 * (r * τ) * (r * τ + τ - 0) =
              r * (1 - 4 * τ) * (r * (1 - τ) - τ) := by ring
          rw [hfac]
          have h1 : 0 ≤ 1 - 4 * τ := by linarith
          have h2 : 0 ≤ r * (1 - τ) - τ := by nlinarith only [hr1, hτ0, hτ_hi]
          positivity
    · constructor
      · dsimp only [Q]; nlinarith only [hr1, hτ0, hτ_hi]
      · by_cases hm : 1 - τ ≤ r * τ
        · rw [min_eq_left hm]; dsimp only [Q]
          have hr5 : 5 ≤ r := by nlinarith only [hm, hτ0, hτ_hi]
          have hfac : r ^ 2 * (2 * (1 - τ) * 0 + 4 * τ * τ + 2 * τ * 0 - 2 * τ - 2 * τ - 0 + 1) +
              r * (-2 * (1 - τ) ^ 2 + 4 * (1 - τ) * τ - 2 * (1 - τ) + 2 * τ ^ 2 - 2 * τ * τ - τ + τ) +
              2 * (1 - τ) * (1 - τ + τ - τ) =
              (r - 5) ^ 2 * (1 - 2 * τ) ^ 2 + (r - 5) * (6 - 30 * τ + 34 * τ ^ 2) + (7 - 54 * τ + 72 * τ ^ 2) := by ring
          rw [hfac]
          have : 0 ≤ r - 5 := by linarith
          have : 0 ≤ 6 - 30 * τ + 34 * τ ^ 2 := by nlinarith only [hτ0, hτ_hi]
          have : 0 ≤ 7 - 54 * τ + 72 * τ ^ 2 := by nlinarith only [hτ0, hτ_hi]
          positivity
        · push_neg at hm; rw [min_eq_right (le_of_lt hm)]; dsimp only [Q]
          have hrt : r * τ ≤ 1 - τ := le_of_lt hm
          have hfac : r ^ 2 * (2 * (r * τ) * 0 + 4 * τ * τ + 2 * τ * 0 - 2 * τ - 2 * τ - 0 + 1) +
              r * (-2 * (r * τ) ^ 2 + 4 * (r * τ) * τ - 2 * (r * τ) + 2 * τ ^ 2 - 2 * τ * τ - τ + τ) +
              2 * (r * τ) * (r * τ + τ - τ) =
              r ^ 2 * (1 - 6 * τ + 10 * τ ^ 2 - 2 * r * τ ^ 2) := by ring
          rw [hfac]
          have hinner : 0 ≤ 1 - 6 * τ + 10 * τ ^ 2 - 2 * r * τ ^ 2 := by
            have : r * τ ^ 2 ≤ (1 - τ) * τ := by nlinarith only [hrt, hτ0]
            nlinarith only [this, hτ0, hτ_hi]
          exact mul_nonneg (sq_nonneg r) hinner
    · constructor
      · dsimp only [Q]; nlinarith only [hr1, hτ0, hτ_hi]
      · by_cases hm : 1 - τ ≤ r * τ
        · rw [min_eq_left hm]; dsimp only [Q]
          have hr5 : 5 ≤ r := by nlinarith only [hm, hτ0, hτ_hi]
          have hfac : r ^ 2 * (2 * (1 - τ) * τ + 4 * τ * τ + 2 * τ * τ - 2 * τ - 2 * τ - τ + 1) +
              r * (-2 * (1 - τ) ^ 2 + 4 * (1 - τ) * τ - 2 * (1 - τ) + 2 * τ ^ 2 - 2 * τ * τ - τ + τ) +
              2 * (1 - τ) * (1 - τ + τ - τ) =
              (r - 5) ^ 2 * (1 - 3 * τ + 4 * τ ^ 2) + (r - 5) * (6 - 20 * τ + 34 * τ ^ 2) + (7 - 29 * τ + 72 * τ ^ 2) := by ring
          rw [hfac]
          have : 0 ≤ r - 5 := by linarith
          have : 0 ≤ 1 - 3 * τ + 4 * τ ^ 2 := by nlinarith only [hτ0, hτ_hi]
          have : 0 ≤ 6 - 20 * τ + 34 * τ ^ 2 := by nlinarith only [hτ0, hτ_hi]
          have : 0 ≤ 7 - 29 * τ + 72 * τ ^ 2 := by nlinarith only [hτ0, hτ_hi]
          positivity
        · push_neg at hm; rw [min_eq_right (le_of_lt hm)]; dsimp only [Q]
          have hfac : r ^ 2 * (2 * (r * τ) * τ + 4 * τ * τ + 2 * τ * τ - 2 * τ - 2 * τ - τ + 1) +
              r * (-2 * (r * τ) ^ 2 + 4 * (r * τ) * τ - 2 * (r * τ) + 2 * τ ^ 2 - 2 * τ * τ - τ + τ) +
              2 * (r * τ) * (r * τ + τ - τ) =
              r ^ 2 * (1 - 3 * τ) * (1 - 4 * τ) := by ring
          rw [hfac]
          have : 0 ≤ 1 - 3 * τ := by linarith
          have : 0 ≤ 1 - 4 * τ := by linarith
          positivity
  -- Concavity in `q` lifts `[0, q_hi]` from endpoints `0` and `q_hi`:
  set qhi : ℝ := min (1 - τ) (r * τ)
  have hq_le : q ≤ qhi := le_min hq1 hqr
  have hQ_at_q : ∀ x' ∈ ({0, τ} : Finset ℝ), ∀ y' ∈ ({0, τ} : Finset ℝ), 0 ≤ Q x' y' q := by
    intro x' hx' y' hy'
    obtain ⟨h0, h1⟩ := hQ_corners x' hx' y' hy'
    by_cases hqhi0 : qhi = 0
    · have hqeq : q = 0 := le_antisymm (by linarith) hq0
      rw [hqeq]; exact h0
    · have hqhi_pos : 0 < qhi := lt_of_le_of_ne (le_trans hq0 hq_le) (Ne.symm hqhi0)
      have hconc : qhi * Q x' y' q = (qhi - q) * Q x' y' 0 + q * Q x' y' qhi +
          2 * (r - 1) * qhi * q * (qhi - q) := by dsimp only [Q]; ring
      have hnn : 0 ≤ qhi * Q x' y' q := by
        rw [hconc]
        have h1' : 0 ≤ qhi - q := by linarith
        have h2' : 0 ≤ r - 1 := by linarith
        have ht1 : 0 ≤ (qhi - q) * Q x' y' 0 := mul_nonneg h1' h0
        have ht2 : 0 ≤ q * Q x' y' qhi := mul_nonneg hq0 h1
        have ht3 : 0 ≤ 2 * (r - 1) * qhi * q * (qhi - q) := by positivity
        linarith only [ht1, ht2, ht3]
      nlinarith only [hqhi_pos, hnn]
  -- Bilinearity in `(x, y) ∈ [0, τ]^2` lifts from the 4 corners:
  have hQ_nn : 0 ≤ Q x y q := by
    by_cases hτ0 : τ = 0
    · have hx_eq : x = 0 := le_antisymm (by linarith) hx0
      have hy_eq : y = 0 := le_antisymm (by linarith) hy0
      rw [hx_eq, hy_eq]; exact hQ_at_q 0 (by simp) 0 (by simp)
    · have hτ_pos : 0 < τ := lt_of_le_of_ne (le_trans hx0 hxτ) (Ne.symm hτ0)
      have hbilin : τ ^ 2 * Q x y q =
          (τ - x) * (τ - y) * Q 0 0 q + (τ - x) * y * Q 0 τ q +
          x * (τ - y) * Q τ 0 q + x * y * Q τ τ q := by dsimp only [Q]; ring
      have h00 := hQ_at_q 0 (by simp) 0 (by simp)
      have h01 := hQ_at_q 0 (by simp) τ (by simp)
      have h10 := hQ_at_q τ (by simp) 0 (by simp)
      have h11 := hQ_at_q τ (by simp) τ (by simp)
      have hnn : 0 ≤ τ ^ 2 * Q x y q := by
        rw [hbilin]
        have : 0 ≤ τ - x := by linarith
        have : 0 ≤ τ - y := by linarith
        positivity
      have hτsq : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
      nlinarith only [hτsq, hnn]
  have hden1 : 0 < r * (1 - 2 * τ) - 2 * q := by
    have h1 : 1 - 2 * τ - 2 * (P - τ) / r = (r * (1 - 2 * τ) - 2 * q) / r := by
      dsimp only [q]; field_simp [ne_of_gt hr_pos]
    exact (div_pos_iff_of_pos_right hr_pos).mp (by rw [← h1]; exact hDt_pos)
  have hden2 : 0 < r * (1 - 2 * x) - 2 * (q + τ - x) := by
    have h2 : 1 - 2 * x - 2 * (P - x) / r = (r * (1 - 2 * x) - 2 * (q + τ - x)) / r := by
      dsimp only [q]; field_simp [ne_of_gt hr_pos]; ring
    exact (div_pos_iff_of_pos_right hr_pos).mp (by rw [← h2]; exact hDx_pos)
  have hdiff_nn : 0 ≤ 4 * (τ - x) * Q x y q / ((r * (1 - 2 * τ) - 2 * q) * (r * (1 - 2 * x) - 2 * (q + τ - x))) := by
    have : 0 ≤ τ - x := by linarith
    positivity
  linarith only [hdiff_id, hdiff_nn]

/-- Sharp `d = 7, km = 1` monotonicity with `+ pb / (1 - 2 * pb - 2 * x)` on `ll` (`pa, pb ∈ [0, 1/8]`, `r = 5`). -/
lemma lemma8_F_mono_x_d7_km1_ll {x pa pb : ℝ}
    (hx0 : 0 ≤ x) (hx_hi : x ≤ 161 / 1000)
    (hpa0 : 0 ≤ pa) (hpa_hi : pa ≤ 1 / 8) (hpb0 : 0 ≤ pb) (hpb_hi : pb ≤ 1 / 8)
    (hsum_lo : 34 / 1000 ≤ pa + pb) :
    let τ : ℝ := 161 / 1000
    let PJ : ℝ := 1 - pa - pb
    (1 - 2 * pa - 2 * τ) * (1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5) + pb / (1 - 2 * pb - 2 * τ)) ≤
      (1 - 2 * pa - 2 * x) * (1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5) + pb / (1 - 2 * pb - 2 * x)) := by
  intro τ PJ
  have hDt : 0 < 1 - 2 * τ - 2 * (PJ - τ) / 5 := by dsimp only [τ, PJ]; linarith
  have hDx : 0 < 1 - 2 * x - 2 * (PJ - x) / 5 := by dsimp only [τ, PJ]; linarith
  have hcb_t : 0 < 1 - 2 * pb - 2 * τ := by dsimp only [τ]; linarith
  have hcb_x : 0 < 1 - 2 * pb - 2 * x := by linarith
  -- Part 1: `(1 - 2 pa - 2 x) * F_5(x) - (1 - 2 pa - 2 τ) * F_5(τ) ≥ (τ - x)`!
  -- Because `Q(x, pa, PJ - τ) / (25 * hDt * hDx)` is ≥ 1.61 > 1!
  have hpart1 : (τ - x) ≤
      (1 - 2 * pa - 2 * x) * (1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5)) -
      (1 - 2 * pa - 2 * τ) * (1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5)) := by
    have h1 : 1 - 2 * τ - 2 * (PJ - τ) / 5 = (5 - 8 * τ - 2 * PJ) / 5 := by ring
    have h2 : 1 - 2 * x - 2 * (PJ - x) / 5 = (5 - 8 * x - 2 * PJ) / 5 := by ring
    have h1p : 0 < 5 - 8 * τ - 2 * PJ := by dsimp only [τ, PJ]; linarith
    have h2p : 0 < 5 - 8 * x - 2 * PJ := by dsimp only [PJ]; linarith
    have hid :
        (1 - 2 * pa - 2 * x) * (1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5)) -
        (1 - 2 * pa - 2 * τ) * (1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5)) - (τ - x) =
        (τ - x) * (4 * (25 * (2 * (PJ - τ) * pa + 4 * τ * x + 2 * τ * pa - 2 * τ - 2 * x - pa + 1) +
            5 * (-2 * (PJ - τ) ^ 2 + 4 * (PJ - τ) * x - 2 * (PJ - τ) + 2 * τ ^ 2 - 2 * τ * x - τ + x) +
            2 * (PJ - τ) * (PJ - x)) - (5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) /
          ((5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) := by
      have ht_eq : 1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5) = (5 - 18 * τ + 8 * PJ) / (5 - 8 * τ - 2 * PJ) := by
        rw [h1, div_div_eq_mul_div, eq_div_iff (ne_of_gt h1p)]
        have hc := div_mul_cancel₀ (2 * (PJ - τ) * 5) (ne_of_gt h1p)
        calc (1 + 2 * (PJ - τ) * 5 / (5 - 8 * τ - 2 * PJ)) * (5 - 8 * τ - 2 * PJ)
            = 1 * (5 - 8 * τ - 2 * PJ) + 2 * (PJ - τ) * 5 / (5 - 8 * τ - 2 * PJ) * (5 - 8 * τ - 2 * PJ) := by ring
          _ = 1 * (5 - 8 * τ - 2 * PJ) + 2 * (PJ - τ) * 5 := by rw [hc]
          _ = 5 - 18 * τ + 8 * PJ := by ring
      have hx_eq : 1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5) = (5 - 18 * x + 8 * PJ) / (5 - 8 * x - 2 * PJ) := by
        rw [h2, div_div_eq_mul_div, eq_div_iff (ne_of_gt h2p)]
        have hc := div_mul_cancel₀ (2 * (PJ - x) * 5) (ne_of_gt h2p)
        calc (1 + 2 * (PJ - x) * 5 / (5 - 8 * x - 2 * PJ)) * (5 - 8 * x - 2 * PJ)
            = 1 * (5 - 8 * x - 2 * PJ) + 2 * (PJ - x) * 5 / (5 - 8 * x - 2 * PJ) * (5 - 8 * x - 2 * PJ) := by ring
          _ = 1 * (5 - 8 * x - 2 * PJ) + 2 * (PJ - x) * 5 := by rw [hc]
          _ = 5 - 18 * x + 8 * PJ := by ring
      rw [ht_eq, hx_eq, eq_div_iff (ne_of_gt (mul_pos h1p h2p))]
      have hc1 := div_mul_cancel₀ (5 - 18 * τ + 8 * PJ) (ne_of_gt h1p)
      have hc2 := div_mul_cancel₀ (5 - 18 * x + 8 * PJ) (ne_of_gt h2p)
      calc ((1 - 2 * pa - 2 * x) * ((5 - 18 * x + 8 * PJ) / (5 - 8 * x - 2 * PJ)) -
            (1 - 2 * pa - 2 * τ) * ((5 - 18 * τ + 8 * PJ) / (5 - 8 * τ - 2 * PJ)) - (τ - x)) *
            ((5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ))
          = (1 - 2 * pa - 2 * x) * (5 - 8 * τ - 2 * PJ) * ((5 - 18 * x + 8 * PJ) / (5 - 8 * x - 2 * PJ) * (5 - 8 * x - 2 * PJ)) -
            (1 - 2 * pa - 2 * τ) * (5 - 8 * x - 2 * PJ) * ((5 - 18 * τ + 8 * PJ) / (5 - 8 * τ - 2 * PJ) * (5 - 8 * τ - 2 * PJ)) -
            (τ - x) * ((5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) := by ring
        _ = (1 - 2 * pa - 2 * x) * (5 - 8 * τ - 2 * PJ) * (5 - 18 * x + 8 * PJ) -
            (1 - 2 * pa - 2 * τ) * (5 - 8 * x - 2 * PJ) * (5 - 18 * τ + 8 * PJ) -
            (τ - x) * ((5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) := by rw [hc1, hc2]
        _ = (τ - x) * (4 * (25 * (2 * (PJ - τ) * pa + 4 * τ * x + 2 * τ * pa - 2 * τ - 2 * x - pa + 1) +
            5 * (-2 * (PJ - τ) ^ 2 + 4 * (PJ - τ) * x - 2 * (PJ - τ) + 2 * τ ^ 2 - 2 * τ * x - τ + x) +
            2 * (PJ - τ) * (PJ - x)) - (5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) := by ring
    have hnum_nn : 0 ≤ 4 * (25 * (2 * (PJ - τ) * pa + 4 * τ * x + 2 * τ * pa - 2 * τ - 2 * x - pa + 1) +
        5 * (-2 * (PJ - τ) ^ 2 + 4 * (PJ - τ) * x - 2 * (PJ - τ) + 2 * τ ^ 2 - 2 * τ * x - τ + x) +
        2 * (PJ - τ) * (PJ - x)) - (5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ) := by
      have hPJ_lo : (3 / 4 : ℝ) ≤ PJ := by dsimp only [PJ]; linarith
      have hPJ_hi : PJ ≤ 966 / 1000 := by dsimp only [PJ]; linarith
      have hexp2 : 4 * (25 * (2 * (PJ - (161 / 1000 : ℝ)) * pa + 4 * (161 / 1000) * x + 2 * (161 / 1000) * pa -
            2 * (161 / 1000) - 2 * x - pa + 1) +
          5 * (-2 * (PJ - (161 / 1000)) ^ 2 + 4 * (PJ - (161 / 1000)) * x - 2 * (PJ - (161 / 1000)) +
            2 * (161 / 1000) ^ 2 - 2 * (161 / 1000) * x - (161 / 1000) + x) +
          2 * (PJ - (161 / 1000)) * (PJ - x)) - (5 - 8 * (161 / 1000) - 2 * PJ) * (5 - 8 * x - 2 * PJ) =
          100 * (2 * PJ - 1) * pa + (56 * PJ - 12992 / 125) * x + (-36 * PJ ^ 2 - 1373 / 125 * PJ + 2623 / 50) := by
        ring
      dsimp only [τ]; rw [hexp2]
      have h1p' : 0 ≤ 100 * (2 * PJ - 1) * pa := by nlinarith only [hPJ_lo, hpa0]
      have h2p' : -(12 : ℝ) ≤ (56 * PJ - 12992 / 125) * x := by nlinarith only [hPJ_lo, hx0, hx_hi]
      have h3p' : (8 : ℝ) ≤ -36 * PJ ^ 2 - 1373 / 125 * PJ + 2623 / 50 := by nlinarith only [hPJ_lo, hPJ_hi]
      -- Wait: 8 - 12 = -4! Let's check: at x = 0.161, PJ = 0.75: (56*0.75 - 103.936)*0.161 = -9.97, and const at PJ=0.75 is +23.97!
      -- Use exact `nlinarith only` on `(56 * PJ - 12992 / 125) * x + (-36 * PJ ^ 2 - 1373 / 125 * PJ + 2623 / 50)`!
      have h23 : 0 ≤ (56 * PJ - 12992 / 125) * x + (-36 * PJ ^ 2 - 1373 / 125 * PJ + 2623 / 50) := by
        have hx_le : (56 * PJ - 12992 / 125) * (161 / 1000 : ℝ) ≤ (56 * PJ - 12992 / 125) * x := by
          nlinarith only [hPJ_hi, hx_hi]
        have hconst : 0 ≤ (56 * PJ - 12992 / 125) * (161 / 1000 : ℝ) + (-36 * PJ ^ 2 - 1373 / 125 * PJ + 2623 / 50) := by
          nlinarith only [hPJ_lo, hPJ_hi]
        linarith only [hx_le, hconst]
      linarith only [h1p', h23]
    have hnn : 0 ≤ (τ - x) * (4 * (25 * (2 * (PJ - τ) * pa + 4 * τ * x + 2 * τ * pa - 2 * τ - 2 * x - pa + 1) +
        5 * (-2 * (PJ - τ) ^ 2 + 4 * (PJ - τ) * x - 2 * (PJ - τ) + 2 * τ ^ 2 - 2 * τ * x - τ + x) +
        2 * (PJ - τ) * (PJ - x)) - (5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) /
        ((5 - 8 * τ - 2 * PJ) * (5 - 8 * x - 2 * PJ)) := by
      have : 0 ≤ τ - x := by dsimp only [τ]; linarith
      positivity
    linarith only [hid, hnn]
  -- Part 2: `pb * (1 - 2 pa - 2 τ) / (1 - 2 pb - 2 τ) - pb * (1 - 2 pa - 2 x) / (1 - 2 pb - 2 x) ≤ τ - x`!
  have hpart2 :
      (1 - 2 * pa - 2 * τ) * (pb / (1 - 2 * pb - 2 * τ)) -
      (1 - 2 * pa - 2 * x) * (pb / (1 - 2 * pb - 2 * x)) ≤ τ - x := by
    have hid : (1 - 2 * pa - 2 * τ) * (pb / (1 - 2 * pb - 2 * τ)) -
        (1 - 2 * pa - 2 * x) * (pb / (1 - 2 * pb - 2 * x)) =
        4 * pb * (pb - pa) * (τ - x) / ((1 - 2 * pb - 2 * τ) * (1 - 2 * pb - 2 * x)) := by
      have h1 : 1 - 2 * pb - 2 * τ ≠ 0 := ne_of_gt hcb_t
      have h2 : 1 - 2 * pb - 2 * x ≠ 0 := ne_of_gt hcb_x
      have h1r : 1 - pb * 2 - τ * 2 ≠ 0 := by linarith
      have h2r : 1 - pb * 2 - x * 2 ≠ 0 := by linarith
      field_simp [h1, h2, h1r, h2r]; ring
    rw [hid]
    have hcb_lo : (428 / 1000 : ℝ) ≤ 1 - 2 * pb - 2 * τ := by dsimp only [τ]; linarith
    have hcb_x_lo : (428 / 1000 : ℝ) ≤ 1 - 2 * pb - 2 * x := by linarith
    have hnum_le : 4 * pb * (pb - pa) ≤ (428 / 1000 : ℝ) * (428 / 1000) := by nlinarith only [hpa0, hpb0, hpb_hi]
    have hden_ge : (428 / 1000 : ℝ) * (428 / 1000) ≤ (1 - 2 * pb - 2 * τ) * (1 - 2 * pb - 2 * x) := by
      nlinarith only [hcb_lo, hcb_x_lo]
    have hdiv_le : 4 * pb * (pb - pa) / ((1 - 2 * pb - 2 * τ) * (1 - 2 * pb - 2 * x)) ≤ 1 := by
      rw [div_le_one (mul_pos hcb_t hcb_x)]; exact le_trans hnum_le hden_ge
    have htx : 0 ≤ τ - x := by dsimp only [τ]; linarith
    have heq : 4 * pb * (pb - pa) * (τ - x) / ((1 - 2 * pb - 2 * τ) * (1 - 2 * pb - 2 * x)) =
        (4 * pb * (pb - pa) / ((1 - 2 * pb - 2 * τ) * (1 - 2 * pb - 2 * x))) * (τ - x) := by ring
    rw [heq]; exact le_trans (mul_le_mul_of_nonneg_right hdiv_le htx) (by linarith)
  have hL : (1 - 2 * pa - 2 * τ) * (1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5) + pb / (1 - 2 * pb - 2 * τ)) =
      (1 - 2 * pa - 2 * τ) * (1 + 2 * (PJ - τ) / (1 - 2 * τ - 2 * (PJ - τ) / 5)) +
      (1 - 2 * pa - 2 * τ) * (pb / (1 - 2 * pb - 2 * τ)) := by ring
  have hR : (1 - 2 * pa - 2 * x) * (1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5) + pb / (1 - 2 * pb - 2 * x)) =
      (1 - 2 * pa - 2 * x) * (1 + 2 * (PJ - x) / (1 - 2 * x - 2 * (PJ - x) / 5)) +
      (1 - 2 * pa - 2 * x) * (pb / (1 - 2 * pb - 2 * x)) := by ring
  linarith only [hL, hR, hpart1, hpart2]

/-- Exact `R1` identity for Lemma 8: when `∑ phiVal (p i) (qhat i) = Cm`,
`(∑_{Ip} qhat) - (∑_{Im} qhat) = Cm - 2 * (∑_{Im} qhat) - (1 - lam) * (∑ 6 p_i^2/(4 - 9 p_i)) - lam * (∑ (phiVal p_i (qtM m p_i) - qtM m p_i))`. -/
lemma lemma8_R1_identity {d : ℕ} (hd : 7 ≤ d)
    (p qhat : Fin (d + 1) → ℝ) (lam Cm : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (hq_def : ∀ i, qhat i = (1 - lam) * p i + lam * qtM (d + 1) (p i))
    (hPhi_eq : ∑ i, phiVal (p i) (qhat i) = Cm)
    (Im Ip : Finset (Fin (d + 1))) (hdisj : Disjoint Ip Im)
    (hpart : ∀ i : Fin (d + 1), 0 < p i → i ∈ Ip ∨ i ∈ Im) :
    (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) =
      Cm - 2 * (∑ k ∈ Im, qhat k) -
      (1 - lam) * (∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i)) -
      lam * (∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i))) := by
  have hm8 : 8 ≤ d + 1 := by omega
  have hq0 : ∀ i, p i = 0 → qhat i = 0 := fun i hi => by
    rw [hq_def i, hi]
    have hqt0 : qtM (d + 1) 0 = 0 := by
      unfold qtM
      have hm_pos : (0 : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ) := by positivity
      rw [if_pos hm_pos]; norm_num
    rw [hqt0]; ring
  have hQ_sum : (∑ i ∈ Ip, qhat i) + (∑ k ∈ Im, qhat k) = ∑ i, qhat i := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
    have hpi0 : p i = 0 := by
      by_contra hne
      have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hne)
      rcases hpart i hpos with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    exact hq0 i hpi0
  have hsub : ∀ i : Fin (d + 1), phiVal (p i) (qhat i) - qhat i =
      (1 - lam) * (6 * (p i) ^ 2 / (4 - 9 * p i)) +
      lam * (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i)) := by
    intro i
    have h49 : 0 < 4 - 9 * p i := by linarith [hp_lt i]
    have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
    rw [hq_def i]; unfold phiVal; field_simp [ne_of_gt h49, h49r]; ring
  have hsum_sub : (∑ i, phiVal (p i) (qhat i)) - (∑ i, qhat i) =
      (1 - lam) * (∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i)) +
      lam * (∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hsub i),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [hPhi_eq, hQ_sum, hsum_sub]

/-- Exact 2-row elimination for `d = 7, |I_-| = 1`:
if `I_- = {a}`, `b ∈ I_+`, `g a + g b < 0`, `J = I_+ \ {b}`, then there exists `r > 0`
between `1` and `(1 - 2 p a - 2 τ) / (1 - 2 p b - 2 τ)` and `i* ∈ J` such that:
`(r * (qhat a / p a) + qhat b / p b) / (r / (1 - 2 p a - 2 p i*) + 1 / (1 - 2 p b - 2 p i*)) *
  (F_J(i*) + p b / (1 - 2 p i* - 2 p b)) < (∑_{J} qhat) - qhat a`. -/
lemma lemma8_d7_km1_elim
    (p qhat g : Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (hq_ge : ∀ i, p i ≤ qhat i)
    (hMg : ∀ i, p i * g i + ∑ k ∈ Finset.univ.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) = qhat i)
    (a b : Fin 8) (hab : a ≠ b) (hpa : 0 < p a) (hpb : 0 < p b)
    (hga : g a < 0) (hgb : 0 ≤ g b) (hgab : g a + g b < 0)
    (hothers : ∀ i, i ≠ a → 0 < p i → 0 ≤ g i)
    (J : Finset (Fin 8)) (hJ_def : J = (Finset.univ.filter (fun i => 0 < p i ∧ i ≠ a)).erase b) :
    let τ : ℝ := 161 / 1000
    ∃ r > 0,
      ((p a ≤ p b → 1 ≤ r ∧ r ≤ (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ)) ∧
       (p b ≤ p a → (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) ≤ r ∧ r ≤ 1)) ∧
      ∃ istar ∈ J,
        (r * (qhat a / p a) + qhat b / p b) /
          (r / (1 - 2 * p a - 2 * p istar) + 1 / (1 - 2 * p b - 2 * p istar)) *
          (1 + 2 * (∑ k ∈ J.erase istar, p k / (1 - 2 * p istar - 2 * p k)) +
            p b / (1 - 2 * p istar - 2 * p b)) <
        (∑ i ∈ J, qhat i) - qhat a := by
  intro τ
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  have hJ_mem : ∀ i ∈ J, 0 < p i ∧ i ≠ a ∧ i ≠ b ∧ 0 ≤ g i := fun i hi => by
    rw [hJ_def] at hi
    rcases Finset.mem_erase.mp hi with ⟨hnb, hf⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨hpi, hna⟩
    exact ⟨hpi, hna, hnb, hothers i hna hpi⟩
  have ha_notJ : a ∉ J := fun h => (hJ_mem a h).2.1 rfl
  have hb_notJ : b ∉ J := fun h => (hJ_mem b h).2.2.1 rfl
  -- Helper: split `univ.erase i` for `i = a`, `i = b`, or `i ∈ J`
  have hsplit_a : ∀ f : Fin 8 → ℝ, (∀ k, p k = 0 → f k = 0) →
      ∑ k ∈ Finset.univ.erase a, f k = f b + ∑ k ∈ J, f k := by
    intro f hf0
    have h1 := Finset.add_sum_erase (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    rw [← h1]; congr 1; symm
    refine Finset.sum_subset ?_ (fun k hk hnot => ?_)
    · intro k hk; have hm := hJ_mem k hk
      exact Finset.mem_erase.mpr ⟨hm.2.2.1, Finset.mem_erase.mpr ⟨hm.2.1, Finset.mem_univ k⟩⟩
    · have hpk0 : p k = 0 := by
        by_contra hne
        have hpos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hne)
        rcases Finset.mem_erase.mp hk with ⟨hkb, hka⟩
        have hna := (Finset.mem_erase.mp hka).1
        apply hnot; rw [hJ_def]
        exact Finset.mem_erase.mpr ⟨hkb, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos, hna⟩⟩
      exact hf0 k hpk0
  have hsplit_b : ∀ f : Fin 8 → ℝ, (∀ k, p k = 0 → f k = 0) →
      ∑ k ∈ Finset.univ.erase b, f k = f a + ∑ k ∈ J, f k := by
    intro f hf0
    have h1 := Finset.add_sum_erase (Finset.univ.erase b) f (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
    rw [← h1]; congr 1; symm
    refine Finset.sum_subset ?_ (fun k hk hnot => ?_)
    · intro k hk; have hm := hJ_mem k hk
      exact Finset.mem_erase.mpr ⟨hm.2.1, Finset.mem_erase.mpr ⟨hm.2.2.1, Finset.mem_univ k⟩⟩
    · have hpk0 : p k = 0 := by
        by_contra hne
        have hpos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hne)
        rcases Finset.mem_erase.mp hk with ⟨hka, hkb⟩
        have hnb := (Finset.mem_erase.mp hkb).1
        apply hnot; rw [hJ_def]
        exact Finset.mem_erase.mpr ⟨hnb, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos, hka⟩⟩
      exact hf0 k hpk0
  have hsplit_J : ∀ i ∈ J, ∀ f : Fin 8 → ℝ, (∀ k, p k = 0 → f k = 0) →
      ∑ k ∈ Finset.univ.erase i, f k = f a + f b + ∑ k ∈ J.erase i, f k := by
    intro i hi f hf0
    have him := hJ_mem i hi
    have h1 := Finset.add_sum_erase (Finset.univ.erase i) f (Finset.mem_erase.mpr ⟨him.2.1.symm, Finset.mem_univ a⟩)
    have h2 := Finset.add_sum_erase ((Finset.univ.erase i).erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨him.2.2.1.symm, Finset.mem_univ b⟩⟩)
    have h3 : ∑ k ∈ ((Finset.univ.erase i).erase a).erase b, f k = ∑ k ∈ J.erase i, f k := by
      symm; refine Finset.sum_subset ?_ (fun k hk hnot => ?_)
      · intro k hk; rcases Finset.mem_erase.mp hk with ⟨hki, hkJ⟩
        have hkm := hJ_mem k hkJ
        exact Finset.mem_erase.mpr ⟨hkm.2.2.1, Finset.mem_erase.mpr ⟨hkm.2.1, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩⟩
      · have hpk0 : p k = 0 := by
          by_contra hne
          have hpos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hne)
          rcases Finset.mem_erase.mp hk with ⟨hkb, hk1⟩
          rcases Finset.mem_erase.mp hk1 with ⟨hka, hk2⟩
          have hki := (Finset.mem_erase.mp hk2).1
          apply hnot; refine Finset.mem_erase.mpr ⟨hki, ?_⟩
          rw [hJ_def]; exact Finset.mem_erase.mpr ⟨hkb, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos, hka⟩⟩
        exact hf0 k hpk0
    linarith only [h1, h2, h3]
  -- Define `Da`, `Db`, `r = Db / Da`
  let Da : ℝ := 1 + ∑ i ∈ J, p i / (1 - 2 * p a - 2 * p i)
  let Db : ℝ := 1 + ∑ i ∈ J, p i / (1 - 2 * p b - 2 * p i)
  have hDa_pos : 0 < Da := by
    have : 0 ≤ ∑ i ∈ J, p i / (1 - 2 * p a - 2 * p i) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (hp i) (by linarith [hp_lt a, hp_lt i]))
    dsimp only [Da]; linarith
  have hDb_pos : 0 < Db := by
    have : 0 ≤ ∑ i ∈ J, p i / (1 - 2 * p b - 2 * p i) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (hp i) (by linarith [hp_lt b, hp_lt i]))
    dsimp only [Db]; linarith
  let r : ℝ := Db / Da
  have hr_pos : 0 < r := div_pos hDb_pos hDa_pos
  have hr_bounds :
      (p a ≤ p b → 1 ≤ r ∧ r ≤ (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ)) ∧
      (p b ≤ p a → (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) ≤ r ∧ r ≤ 1) := by
    have hca : 0 < 1 - 2 * p a - 2 * τ := by dsimp only [τ]; linarith [hp_hi a]
    have hcb : 0 < 1 - 2 * p b - 2 * τ := by dsimp only [τ]; linarith [hp_hi b]
    constructor
    · intro hle
      constructor
      · rw [one_le_div hDa_pos]; dsimp only [Da, Db]
        have hsum : ∑ i ∈ J, p i / (1 - 2 * p a - 2 * p i) ≤ ∑ i ∈ J, p i / (1 - 2 * p b - 2 * p i) :=
          Finset.sum_le_sum (fun i _ =>
            div_le_div_of_nonneg_left (hp i) (by linarith [hp_lt b, hp_lt i]) (by linarith [hle]))
        linarith
      · rw [div_le_iff₀ hDa_pos]
        have hfac : 1 ≤ (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) := (one_le_div hcb).mpr (by linarith)
        have hpt : ∀ i ∈ J, p i / (1 - 2 * p b - 2 * p i) ≤
            (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) * (p i / (1 - 2 * p a - 2 * p i)) := by
          intro i _
          have hdi : 0 < 1 - 2 * p b - 2 * p i := by linarith [hp_lt b, hp_lt i]
          have hda : 0 < 1 - 2 * p a - 2 * p i := by linarith [hp_lt a, hp_lt i]
          have hrat : (1 - 2 * p a - 2 * p i) / (1 - 2 * p b - 2 * p i) ≤
              (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) := by
            rw [div_le_div_iff₀ hdi hcb]
            have h1 : 0 ≤ p b - p a := by linarith
            have h2 : 0 ≤ τ - p i := by dsimp only [τ]; linarith [hp_hi i]
            nlinarith only [h1, h2]
          have h1 := mul_le_mul_of_nonneg_right hrat (div_nonneg (hp i) (le_of_lt hda))
          have hl : (1 - 2 * p a - 2 * p i) / (1 - 2 * p b - 2 * p i) * (p i / (1 - 2 * p a - 2 * p i)) =
              p i / (1 - 2 * p b - 2 * p i) := by field_simp [ne_of_gt hda, ne_of_gt hdi]
          linarith only [h1, hl]
        have hsum := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum] at hsum
        dsimp only [Da, Db]; nlinarith only [hfac, hsum]
    · intro hle
      constructor
      · rw [le_div_iff₀ hDa_pos]
        have hfac : (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) ≤ 1 := (div_le_one hcb).mpr (by linarith)
        have hpt : ∀ i ∈ J, (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) * (p i / (1 - 2 * p a - 2 * p i)) ≤
            p i / (1 - 2 * p b - 2 * p i) := by
          intro i _
          have hdi : 0 < 1 - 2 * p b - 2 * p i := by linarith [hp_lt b, hp_lt i]
          have hda : 0 < 1 - 2 * p a - 2 * p i := by linarith [hp_lt a, hp_lt i]
          have hrat : (1 - 2 * p a - 2 * τ) / (1 - 2 * p b - 2 * τ) ≤
              (1 - 2 * p a - 2 * p i) / (1 - 2 * p b - 2 * p i) := by
            rw [div_le_div_iff₀ hcb hdi]
            have h1 : 0 ≤ p a - p b := by linarith
            have h2 : 0 ≤ τ - p i := by dsimp only [τ]; linarith [hp_hi i]
            nlinarith only [h1, h2]
          have h1 := mul_le_mul_of_nonneg_right hrat (div_nonneg (hp i) (le_of_lt hda))
          have hr' : (1 - 2 * p a - 2 * p i) / (1 - 2 * p b - 2 * p i) * (p i / (1 - 2 * p a - 2 * p i)) =
              p i / (1 - 2 * p b - 2 * p i) := by field_simp [ne_of_gt hda, ne_of_gt hdi]
          linarith only [h1, hr']
        have hsum := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum] at hsum
        dsimp only [Da, Db]; nlinarith only [hfac, hsum]
      · rw [div_le_one hDa_pos]; dsimp only [Da, Db]
        have hsum : ∑ i ∈ J, p i / (1 - 2 * p b - 2 * p i) ≤ ∑ i ∈ J, p i / (1 - 2 * p a - 2 * p i) :=
          Finset.sum_le_sum (fun i _ =>
            div_le_div_of_nonneg_left (hp i) (by linarith [hp_lt a, hp_lt i]) (by linarith [hle]))
        linarith
  -- Row `a` + Row `b` combined (eliminating `t = g b` identically!):
  have hRowA : qhat a / p a + g b * Da < ∑ i ∈ J, p i * g i / (1 - 2 * p a - 2 * p i) := by
    have hMa := hMg a
    rw [hsplit_a _ (fun k hpk0 => by rw [hpk0]; ring)] at hMa
    have hab_neg : p a * p b * (g a + g b) / (1 - 2 * p a - 2 * p b) < 0 := by
      have hd : 0 < 1 - 2 * p a - 2 * p b := by linarith [hp_lt a, hp_lt b]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpa hpb) hgab) hd
    have hJ_split : ∑ i ∈ J, p a * p i * (g a + g i) / (1 - 2 * p a - 2 * p i) =
        p a * g a * (∑ i ∈ J, p i / (1 - 2 * p a - 2 * p i)) +
        p a * (∑ i ∈ J, p i * g i / (1 - 2 * p a - 2 * p i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hga_lt : p a * g a * Da < -(p a * g b * Da) := by
      have h1 : 0 < p a * Da := mul_pos hpa hDa_pos
      nlinarith only [h1, hgab]
    have hmul : qhat a + p a * g b * Da < p a * ∑ i ∈ J, p i * g i / (1 - 2 * p a - 2 * p i) := by
      dsimp only [Da] at hga_lt ⊢
      linarith only [hMa, hab_neg, hJ_split, hga_lt]
    have hdiv := (div_lt_iff₀' hpa).mpr hmul
    have hl : (qhat a + p a * g b * Da) / p a = qhat a / p a + g b * Da := by field_simp [ne_of_gt hpa]
    linarith only [hdiv, hl]
  have hRowB : qhat b / p b - g b * Db < ∑ i ∈ J, p i * g i / (1 - 2 * p b - 2 * p i) := by
    have hMb := hMg b
    rw [hsplit_b _ (fun k hpk0 => by rw [hpk0]; ring)] at hMb
    have hba_neg : p b * p a * (g b + g a) / (1 - 2 * p b - 2 * p a) < 0 := by
      have hd : 0 < 1 - 2 * p b - 2 * p a := by linarith [hp_lt a, hp_lt b]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpb hpa) (by linarith)) hd
    have hJ_split : ∑ i ∈ J, p b * p i * (g b + g i) / (1 - 2 * p b - 2 * p i) =
        p b * g b * (∑ i ∈ J, p i / (1 - 2 * p b - 2 * p i)) +
        p b * (∑ i ∈ J, p i * g i / (1 - 2 * p b - 2 * p i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hmul : qhat b - p b * g b * Db < p b * ∑ i ∈ J, p i * g i / (1 - 2 * p b - 2 * p i) := by
      dsimp only [Db]; linarith only [hMb, hba_neg, hJ_split]
    have hdiv := (div_lt_iff₀' hpb).mpr hmul
    have hl : (qhat b - p b * g b * Db) / p b = qhat b / p b - g b * Db := by field_simp [ne_of_gt hpb]
    linarith only [hdiv, hl]
  have hEq2 : r * (qhat a / p a) + qhat b / p b <
      ∑ i ∈ J, p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) := by
    have hcomb := add_lt_add (mul_lt_mul_of_pos_left hRowA hr_pos) hRowB
    have hrDa : r * Da = Db := div_mul_cancel₀ Db (ne_of_gt hDa_pos)
    have hL : r * (qhat a / p a + g b * Da) + (qhat b / p b - g b * Db) = r * (qhat a / p a) + qhat b / p b := by
      calc r * (qhat a / p a + g b * Da) + (qhat b / p b - g b * Db)
          = r * (qhat a / p a) + g b * (r * Da) + qhat b / p b - g b * Db := by ring
        _ = r * (qhat a / p a) + g b * Db + qhat b / p b - g b * Db := by rw [hrDa]
        _ = r * (qhat a / p a) + qhat b / p b := by ring
    have hR : r * (∑ i ∈ J, p i * g i / (1 - 2 * p a - 2 * p i)) +
        (∑ i ∈ J, p i * g i / (1 - 2 * p b - 2 * p i)) =
        ∑ i ∈ J, p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith only [hcomb, hL, hR]
  -- Eq 1: `∑_{i ∈ J} (M g)_i - (M g)_a`!
  have hEq1 : ∑ i ∈ J, p i * g i *
      (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) ≤
      (∑ i ∈ J, qhat i) - qhat a := by
    have hsum_J : ∑ i ∈ J, qhat i =
        (∑ i ∈ J, p i * g i * (1 + 2 * ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k))) +
        (∑ i ∈ J, p i * p a * (g i + g a) / (1 - 2 * p i - 2 * p a)) +
        (∑ i ∈ J, p i * p b * (g i + g b) / (1 - 2 * p i - 2 * p b)) := by
      have h1 : ∀ i ∈ J, qhat i =
          (p i * g i + ∑ k ∈ J.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k)) +
          p i * p a * (g i + g a) / (1 - 2 * p i - 2 * p a) +
          p i * p b * (g i + g b) / (1 - 2 * p i - 2 * p b) := by
        intro i hi; have hMi := hMg i
        rw [hsplit_J i hi _ (fun k hpk0 => by rw [hpk0]; ring)] at hMi; linarith only [hMi]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_add_distrib]
      have hsym : ∑ i ∈ J, ∑ k ∈ J.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) =
          ∑ i ∈ J, p i * g i * (2 * ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) := by
        have hsp : ∀ i ∈ J, ∑ k ∈ J.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) =
            (∑ k ∈ J, if i ≠ k then p i * p k * g i / (1 - 2 * p i - 2 * p k) else 0) +
            (∑ k ∈ J, if i ≠ k then p i * p k * g k / (1 - 2 * p i - 2 * p k) else 0) := by
          intro i _
          have hfilt : J.filter (fun k => i ≠ k) = J.erase i := by ext k; simp [ne_comm, and_comm]
          rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
        have hswap : (∑ i ∈ J, ∑ k ∈ J, if i ≠ k then p i * p k * g k / (1 - 2 * p i - 2 * p k) else (0 : ℝ)) =
            ∑ i ∈ J, ∑ k ∈ J, if i ≠ k then p i * p k * g i / (1 - 2 * p i - 2 * p k) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          by_cases hik : i ≠ k
          · rw [if_pos hik, if_pos hik.symm]
            have : 1 - 2 * p k - 2 * p i = 1 - 2 * p i - 2 * p k := by ring
            rw [this]; ring
          · have hik' : ¬ k ≠ i := fun h => hik h.symm
            rw [if_neg hik, if_neg hik']
        rw [hswap, ← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hfilt : J.filter (fun k => i ≠ k) = J.erase i := by ext k; simp [ne_comm, and_comm]
        rw [← Finset.sum_filter, hfilt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hsym, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hqa_le : qhat a ≤ ∑ i ∈ J, p i * p a * (g i + g a) / (1 - 2 * p i - 2 * p a) := by
      have hMa := hMg a
      rw [hsplit_a _ (fun k hpk0 => by rw [hpk0]; ring)] at hMa
      have hdiag : p a * g a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpa) (le_of_lt hga)
      have hab_le : p a * p b * (g a + g b) / (1 - 2 * p a - 2 * p b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hpa) (le_of_lt hpb)) (le_of_lt hgab))
          (by linarith [hp_lt a, hp_lt b])
      have hswap : ∑ k ∈ J, p a * p k * (g a + g k) / (1 - 2 * p a - 2 * p k) =
          ∑ i ∈ J, p i * p a * (g i + g a) / (1 - 2 * p i - 2 * p a) :=
        Finset.sum_congr rfl (fun i _ => by
          have : 1 - 2 * p a - 2 * p i = 1 - 2 * p i - 2 * p a := by ring
          rw [this]; ring)
      linarith only [hMa, hdiag, hab_le, hswap]
    have hpb_ge : ∑ i ∈ J, p i * g i * (p b / (1 - 2 * p i - 2 * p b)) ≤
        ∑ i ∈ J, p i * p b * (g i + g b) / (1 - 2 * p i - 2 * p b) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hdiff : p i * p b * (g i + g b) / (1 - 2 * p i - 2 * p b) -
          p i * g i * (p b / (1 - 2 * p i - 2 * p b)) =
          p i * p b * g b / (1 - 2 * p i - 2 * p b) := by ring
      have hnn : 0 ≤ p i * p b * g b / (1 - 2 * p i - 2 * p b) := by
        have := (hJ_mem i hi).1; have : 0 < 1 - 2 * p i - 2 * p b := by linarith [hp_lt i, hp_lt b]
        positivity
      linarith only [hdiff, hnn]
    have hcomb : (∑ i ∈ J, p i * g i * (1 + 2 * ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k))) +
        (∑ i ∈ J, p i * g i * (p b / (1 - 2 * p i - 2 * p b))) =
        ∑ i ∈ J, p i * g i * (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) +
          p b / (1 - 2 * p i - 2 * p b)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith only [hsum_J, hqa_le, hpb_ge, hcomb]
  -- Combine `hEq1` and `hEq2` to extract `istar ∈ J`!
  refine ⟨r, hr_pos, hr_bounds, ?_⟩
  let Bval : ℝ := r * (qhat a / p a) + qhat b / p b
  let Qdiff : ℝ := (∑ i ∈ J, qhat i) - qhat a
  have hBval_pos : 0 < Bval := by
    have h1 : 1 ≤ qhat a / p a := (one_le_div hpa).mpr (hq_ge a)
    have h2 : 1 ≤ qhat b / p b := (one_le_div hpb).mpr (hq_ge b)
    dsimp only [Bval]; nlinarith
  have hQdiff_nn : 0 ≤ Qdiff := by
    have hnn : 0 ≤ ∑ i ∈ J, p i * g i *
        (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have him := hJ_mem i hi
      have h1 : 0 ≤ ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k) :=
        Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
      have h2 : 0 ≤ p b / (1 - 2 * p i - 2 * p b) :=
        div_nonneg (le_of_lt hpb) (by linarith [hp_lt i, hp_lt b])
      have h3 : 0 ≤ 1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b) := by linarith
      exact mul_nonneg (mul_nonneg (le_of_lt him.1) him.2.2.2) h3
    dsimp only [Qdiff]; linarith only [hEq1, hnn]
  by_contra hall
  push_neg at hall
  have hsum_ineq : Qdiff * (∑ i ∈ J, p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i))) ≤
      Bval * (∑ i ∈ J, p i * g i *
        (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have him := hJ_mem i hi
    have hwi_pos : 0 < r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i) := by
      have : 0 < 1 - 2 * p a - 2 * p i := by linarith [hp_lt a, hp_lt i]
      have : 0 < 1 - 2 * p b - 2 * p i := by linarith [hp_lt b, hp_lt i]
      positivity
    have hmul := mul_le_mul_of_nonneg_left (hall i hi)
      (mul_nonneg (mul_nonneg (le_of_lt him.1) him.2.2.2) (le_of_lt hwi_pos))
    have hc := div_mul_cancel₀ Bval (ne_of_gt hwi_pos)
    have hL : p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) * Qdiff =
        Qdiff * (p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i))) := by ring
    have hR : p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) *
        (Bval / (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) *
          (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b))) =
        Bval * (p i * g i * (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) +
          p b / (1 - 2 * p i - 2 * p b))) := by
      calc p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) *
            (Bval / (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) *
              (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)))
          = p i * g i * (Bval / (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) *
              (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i))) *
              (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) := by ring
        _ = p i * g i * Bval * (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) +
              p b / (1 - 2 * p i - 2 * p b)) := by rw [hc]
        _ = Bval * (p i * g i * (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) +
              p b / (1 - 2 * p i - 2 * p b))) := by ring
    linarith only [hmul, hL, hR]
  rcases eq_or_lt_of_le hQdiff_nn with hQ0 | hQpos
  · have hEq1_0 : ∑ i ∈ J, p i * g i *
        (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) = 0 := by
      have hnn : 0 ≤ ∑ i ∈ J, p i * g i *
          (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) := by
        refine Finset.sum_nonneg (fun i hi => ?_)
        have him := hJ_mem i hi
        have h1 : 0 ≤ ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
        have h2 : 0 ≤ p b / (1 - 2 * p i - 2 * p b) := div_nonneg (le_of_lt hpb) (by linarith [hp_lt i, hp_lt b])
        exact mul_nonneg (mul_nonneg (le_of_lt him.1) him.2.2.2) (by linarith)
      dsimp only [Qdiff] at hQ0; linarith only [hEq1, hQ0, hnn]
    have hEq2_0 : ∑ i ∈ J, p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have him := hJ_mem i hi
      have hH_pos : 0 < 1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b) := by
        have h1 : 0 ≤ ∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt i, hp_lt k]))
        have h2 : 0 ≤ p b / (1 - 2 * p i - 2 * p b) := div_nonneg (le_of_lt hpb) (by linarith [hp_lt i, hp_lt b])
        linarith
      have hterm0 : p i * g i *
          (1 + 2 * (∑ k ∈ J.erase i, p k / (1 - 2 * p i - 2 * p k)) + p b / (1 - 2 * p i - 2 * p b)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
          have hjm := hJ_mem j hj
          have h1 : 0 ≤ ∑ k ∈ J.erase j, p k / (1 - 2 * p j - 2 * p k) :=
            Finset.sum_nonneg (fun k _ => div_nonneg (hp k) (by linarith [hp_lt j, hp_lt k]))
          have h2 : 0 ≤ p b / (1 - 2 * p j - 2 * p b) := div_nonneg (le_of_lt hpb) (by linarith [hp_lt j, hp_lt b])
          exact mul_nonneg (mul_nonneg (le_of_lt hjm.1) hjm.2.2.2) (by linarith))).mp hEq1_0 i hi
      have hpg0 : p i * g i = 0 := (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hH_pos)
      rw [hpg0, zero_mul]
    linarith only [hEq2, hEq2_0, hBval_pos]
  · have hbound : Qdiff * (∑ i ∈ J, p i * g i * (r / (1 - 2 * p a - 2 * p i) + 1 / (1 - 2 * p b - 2 * p i))) ≤
        Bval * Qdiff := le_trans hsum_ineq (mul_le_mul_of_nonneg_left hEq1 (le_of_lt hBval_pos))
    nlinarith only [hQpos, hEq2, hbound]

/-- Tier 1 of Lemma 8: complete 15-line proof for ALL `d ≥ 17` (`p_i ≤ 2 / 15`) with ZERO Bernstein! -/
lemma lemma8_dge17 {d : ℕ} (hd : 17 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 2 / 15) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  have hm8 : 8 ≤ d + 1 := by omega
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (by omega) p hp hp_sum hp_lt
  let qhat : Fin (d + 1) → ℝ := fun i => (1 - lam) * p i + lam * qtM (d + 1) (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds hm8 (hp i) (hp_lt i)).1; nlinarith
  have hq_cap : ∀ i, (1 - 6 * p i) * qhat i ≤ p i := fun i => by
    dsimp only [qhat]
    have h1 := (qtM_bounds hm8 (hp i) (hp_lt i)).2
    have h16 : 0 < 1 - 6 * p i := by linarith [hp_lt i]
    have h2 : (1 - 6 * p i) * qtM (d + 1) (p i) ≤ p i := (le_div_iff₀' h16).mp h1
    have h3 : (1 - 6 * p i) * p i ≤ p i := by nlinarith only [hp i]
    nlinarith only [hlam0, hlam1, h2, h3]
  have hq_zero : ∀ i, p i = 0 → qhat i = 0 := fun i hi => by
    dsimp only [qhat]; rw [hi]
    have hqt0 : qtM (d + 1) 0 = 0 := by unfold qtM; rw [if_pos (by positivity)]; norm_num
    rw [hqt0]; ring
  obtain ⟨g, _, hMg⟩ := lemma8_spd_solve p qhat hp hp_lt hq_zero
  refine lemma8_from_g_pair_nonneg (by omega) p y qhat g hp hp_sum hcenter hp_lt hq_cap hPhi_ge hMg ?_
  -- Prove EVERY active `i` has `0 ≤ g i` (so `0 ≤ g i + g j` trivially!)
  have hg_nn : ∀ i, 0 < p i → 0 ≤ g i := by
    by_contra hneg
    push_neg at hneg
    let Im := Finset.univ.filter (fun i => 0 < p i ∧ g i < 0)
    let Ip := Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i)
    have hIm_ne : Im.Nonempty := by
      rcases hneg with ⟨i0, hi0p, hi0g⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0p, hi0g⟩⟩
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Finset.exists_max_image Im p hIm_ne
    obtain ⟨istar, histar, hlt⟩ := lemma8_eq1_eq2 p qhat g hp hp_lt hq_ge hMg Im Ip rfl rfl kstar hkstar hkstar_max
    have hdisj : Disjoint Ip Im := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    have hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne
      have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hne)
      by_cases hgi : 0 ≤ g i
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩))
    let P := ∑ i ∈ Ip, p i
    have hP_le1 : P ≤ 1 := by
      have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k)
      dsimp only [P]; linarith
    -- Upper bound `Qhat_+ - Qhat_- ≤ 3 / 2 - 2 * (1 - P) = 2 * P - 1 / 2`!
    have hRHS_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤ 2 * P - 1 / 2 := by
      have hQm : 1 - P ≤ ∑ k ∈ Im, qhat k := by
        have h1 : ∑ k ∈ Im, p k ≤ ∑ k ∈ Im, qhat k := Finset.sum_le_sum (fun k _ => hq_ge k)
        dsimp only [P]; linarith
      by_cases hlam_z : lam = 0
      · have hQp : ∑ i ∈ Ip, qhat i = P := by
          refine Finset.sum_congr rfl (fun i _ => ?_); dsimp only [qhat]; rw [hlam_z]; ring
        linarith
      · have hlam_p : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_z)
        have hCm_le : ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6) ≤ 3 / 2 := by
          have hd18 : (18 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 18 ≤ d + 1)
          rw [div_le_iff₀ (by linarith)]; linarith
        have hQsum_le : (∑ i ∈ Ip, qhat i) + (∑ k ∈ Im, qhat k) ≤ 3 / 2 := by
          have h1 : (∑ i ∈ Ip, qhat i) + (∑ k ∈ Im, qhat k) = ∑ i, qhat i := by
            rw [← Finset.sum_union hdisj]
            refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
            have hpi0 : p i = 0 := by
              by_contra hne
              have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hne)
              by_cases hgi : 0 ≤ g i
              · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩))
              · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩))
            exact hq_zero i hpi0
          have h2 : ∑ i, qhat i ≤ ∑ i, phiVal (p i) (qhat i) :=
            Finset.sum_le_sum (fun i _ => by linarith [phiVal_sub_nonneg (by linarith [hp_lt i]) (hq_cap i)])
          linarith only [h1, h2, hPhi_eq hlam_p, hCm_le]
        linarith
    -- Lower bound LHS directly against `2 * P - 1 / 2`!
    have hLHS_ge : 2 * P - 1 / 2 ≤
        (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) *
          (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
      have hpkstar_pos : 0 < p kstar := (Finset.mem_filter.mp hkstar).2.1
      have hbt : 1 ≤ qhat kstar / p kstar := (one_le_div hpkstar_pos).mpr (hq_ge kstar)
      have hx0 : 0 ≤ p istar := hp istar
      have hx : p istar ≤ 2 / 15 := hp_hi istar
      have hy : p kstar ≤ 2 / 15 := hp_hi kstar
      have h12 : 11 / 15 - 2 * p istar ≤ 1 - 2 * p istar - 2 * p kstar := by linarith
      have h12_pos : 0 < 11 / 15 - 2 * p istar := by linarith
      have hS_p : ∑ k ∈ Ip.erase istar, p k = P - p istar := by
        have := Finset.add_sum_erase Ip p histar; dsimp only [P]; linarith
      have hd1 : 0 < 1 - 2 * p istar := by linarith
      have hF : 1 + 2 * (P - p istar) / (1 - 2 * p istar) ≤
          1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) := by
        have hstep1 : ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar) ≤
            ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) :=
          Finset.sum_le_sum (fun k _ =>
            div_le_div_of_nonneg_left (hp k) (by linarith [hp_lt istar, hp_lt k]) (by linarith [hp k]))
        have hpull : ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar) = (P - p istar) / (1 - 2 * p istar) := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hS_p]
        rw [hpull] at hstep1; rw [mul_div_assoc]; linarith
      have hF_nn : 0 ≤ 1 + 2 * (P - p istar) / (1 - 2 * p istar) := by
        have hP_ge_x : p istar ≤ P := by
          have := Finset.single_le_sum (fun i (_ : i ∈ Ip) => hp i) histar; dsimp only [P]; exact this
        have hdiv : 0 ≤ (P - p istar) / (1 - 2 * p istar) := div_nonneg (by linarith) (le_of_lt hd1)
        rw [mul_div_assoc]; linarith
      have hprod1 : 11 / 15 - 2 * p istar ≤ (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) := by
        nlinarith only [hbt, h12, h12_pos]
      have hprod2 : (11 / 15 - 2 * p istar) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) ≤
          (qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar) *
            (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hstepA : (11 / 15 - 2 * p istar) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) ≤
            ((qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar)) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) :=
          mul_le_mul_of_nonneg_right hprod1 hF_nn
        have hstepB : ((qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar)) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) ≤
            ((qhat kstar / p kstar) * (1 - 2 * p istar - 2 * p kstar)) *
              (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) :=
          mul_le_mul_of_nonneg_left hF (by linarith)
        exact le_trans hstepA hstepB
      have hkey : 2 * P - 1 / 2 ≤ (11 / 15 - 2 * p istar) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) := by
        have hrew : (11 / 15 - 2 * p istar) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) - (2 * P - 1 / 2) =
            (8 * (p istar) ^ 2 - 89 / 15 * p istar + 37 / 30 - 8 / 15 * P) / (1 - 2 * p istar) := by
          have hd1r : 1 - p istar * 2 ≠ 0 := by linarith
          field_simp [ne_of_gt hd1, hd1r]; ring
        have hnum : 0 ≤ 8 * (p istar) ^ 2 - 89 / 15 * p istar + 37 / 30 - 8 / 15 * P := by
          have h1 : 8 * (p istar) ^ 2 - 89 / 15 * p istar + 7 / 10 ≤
              8 * (p istar) ^ 2 - 89 / 15 * p istar + 37 / 30 - 8 / 15 * P := by linarith
          have h2 : 0 ≤ 8 * (p istar) ^ 2 - 89 / 15 * p istar + 7 / 10 := by
            have heq : 8 * (p istar) ^ 2 - 89 / 15 * p istar + 7 / 10 =
                8 * (2 / 15 - p istar) ^ 2 + (57 / 15) * (2 / 15 - p istar) + 23 / 450 := by ring
            rw [heq]
            have hdx : 0 ≤ 2 / 15 - p istar := by linarith
            positivity
          linarith
        have hdiv_nn : 0 ≤ (8 * (p istar) ^ 2 - 89 / 15 * p istar + 37 / 30 - 8 / 15 * P) / (1 - 2 * p istar) :=
          div_nonneg hnum (le_of_lt hd1)
        linarith only [hrew, hdiv_nn]
      linarith only [hprod2, hkey]
    linarith only [hlt, hRHS_le, hLHS_ge]
  intro i j hpi hpj _
  linarith [hg_nn i hpi, hg_nn j hpj]



/-! ### Wave 3B Part 3: Lemma 8 Dispatch Helpers, Tiers 2-4, and Theorem 5 Assembly -/

lemma lemma8_comb_linear_Cm {A B Cm_lo Cm_hi Cm L0 L1 c0 c1 : ℝ}
    (hlo : Cm_lo ≤ Cm) (hhi : Cm ≤ Cm_hi) (hspan : Cm_lo < Cm_hi)
    (hpos_lo : 0 < (B - Cm_lo) * (L0 - (Cm_lo - c0)) + (Cm_lo - A) * (L1 - (Cm_lo - c1)))
    (hpos_hi : 0 < (B - Cm_hi) * (L0 - (Cm_hi - c0)) + (Cm_hi - A) * (L1 - (Cm_hi - c1))) :
    0 < (B - Cm) * (L0 - (Cm - c0)) + (Cm - A) * (L1 - (Cm - c1)) := by
  have hid : (Cm_hi - Cm_lo) * ((B - Cm) * (L0 - (Cm - c0)) + (Cm - A) * (L1 - (Cm - c1))) =
      (Cm_hi - Cm) * ((B - Cm_lo) * (L0 - (Cm_lo - c0)) + (Cm_lo - A) * (L1 - (Cm_lo - c1))) +
      (Cm - Cm_lo) * ((B - Cm_hi) * (L0 - (Cm_hi - c0)) + (Cm_hi - A) * (L1 - (Cm_hi - c1))) := by ring
  have h1 : 0 ≤ Cm_hi - Cm := by linarith
  have h2 : 0 ≤ Cm - Cm_lo := by linarith
  have hpos : 0 < (Cm_hi - Cm_lo) * ((B - Cm) * (L0 - (Cm - c0)) + (Cm - A) * (L1 - (Cm - c1))) := by
    by_cases hEq : Cm = Cm_lo
    · rw [hEq] at hid ⊢; nlinarith only [hid, hspan, hpos_lo]
    · have h2p : 0 < Cm - Cm_lo := lt_of_le_of_ne h2 (Ne.symm (sub_ne_zero.mpr hEq))
      nlinarith only [hid, h1, h2p, hpos_lo, hpos_hi]
  exact pos_of_mul_pos_right hpos (by linarith)


lemma lemma8_qhat_div {lam yv q : ℝ} (hyv : yv ≠ 0) :
    ((1 - lam) * yv + lam * q) / yv = (1 - lam) + lam * (q / yv) := by
  rw [add_div, mul_div_assoc, div_self hyv, mul_one, mul_div_assoc]

lemma lemma8_lo_bt {y : ℝ} (hy : y ≠ 0) :
    (y / (1 - 6 * y)) / y = 1 / (1 - 6 * y) := by
  rw [div_div, mul_comm, ← div_div, div_self hy]

lemma lemma8_lo_sub {y : ℝ} (h : 1 - 6 * y ≠ 0) :
    y / (1 - 6 * y) - y = 6 * y ^ 2 / (1 - 6 * y) := by
  apply eq_div_of_mul_eq h; rw [sub_mul, div_mul_cancel₀ _ h]; ring

lemma lemma8_qMinM_mul {m : ℕ} {y : ℝ} (h1y : 1 - y ≠ 0) :
    qMinM m y * (1 - y) = ((m : ℝ) ^ 2 * y * (1 - 3 * y) + 4 * (m : ℝ) * y + 6 * y - 8) / (((m : ℝ) - 6) ^ 2) := by
  unfold qMinM; rw [div_mul_eq_div_div, div_mul_cancel₀ _ h1y]

lemma lemma8_qMinM_div_mul {m : ℕ} {y : ℝ} (h1y : 1 - y ≠ 0) (hy : y ≠ 0) :
    (qMinM m y / y) * ((1 - y) * y) = ((m : ℝ) ^ 2 * y * (1 - 3 * y) + 4 * (m : ℝ) * y + 6 * y - 8) / (((m : ℝ) - 6) ^ 2) := by
  calc (qMinM m y / y) * ((1 - y) * y) = (qMinM m y / y * y) * (1 - y) := by ring
    _ = qMinM m y * (1 - y) := by rw [div_mul_cancel₀ _ hy]
    _ = ((m : ℝ) ^ 2 * y * (1 - 3 * y) + 4 * (m : ℝ) * y + 6 * y - 8) / (((m : ℝ) - 6) ^ 2) := lemma8_qMinM_mul h1y

lemma lemma8_L0_mul {c a d : ℝ} (hd : d ≠ 0) :
    (c * (1 + a / d)) * d = c * (d + a) := by
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd]

lemma lemma8_r_endpoints {r ba bb ca cb cax cbx FJ Ft7 Q : ℝ}
    (hr : 0 < r) (hba : 0 ≤ ba) (hbb : 0 ≤ bb) (hca : 0 < ca) (hcb : 0 < cb) (hcax : 0 < cax) (hcbx : 0 < cbx)
    (hFJ : 0 < FJ) (hFt7 : 0 < Ft7)
    (hU : ca * Ft7 ≤ cax * FJ) (hV : cb * Ft7 ≤ cbx * FJ)
    (hr_btw : (1 ≤ r ∧ r ≤ ca / cb) ∨ (ca / cb ≤ r ∧ r ≤ 1))
    (hQ : (r * ba + bb) / (r / cax + 1 / cbx) * FJ < Q) :
    (ba + bb) * (ca * cb / (ca + cb)) * Ft7 < Q ∨
      (ca * ba + cb * bb) / 2 * Ft7 < Q := by
  have hU0 : 0 < ca * Ft7 := mul_pos hca hFt7
  have hV0 : 0 < cb * Ft7 := mul_pos hcb hFt7
  have hU_pos : 0 < cax * FJ := lt_of_lt_of_le hU0 hU
  have hV_pos : 0 < cbx * FJ := lt_of_lt_of_le hV0 hV
  have hD_rew : (r / cax + 1 / cbx) = (r / (cax * FJ) + 1 / (cbx * FJ)) * FJ := by
    field_simp [ne_of_gt hcax, ne_of_gt hcbx, ne_of_gt hFJ]
  have hD_pos : 0 < r / (cax * FJ) + 1 / (cbx * FJ) := by positivity
  have hD0_pos : 0 < r / (ca * Ft7) + 1 / (cb * Ft7) := by positivity
  have hD_le : r / (cax * FJ) + 1 / (cbx * FJ) ≤ r / (ca * Ft7) + 1 / (cb * Ft7) := by
    have h1 : r / (cax * FJ) ≤ r / (ca * Ft7) := div_le_div_of_nonneg_left (le_of_lt hr) hU0 hU
    have h2 : 1 / (cbx * FJ) ≤ 1 / (cb * Ft7) := div_le_div_of_nonneg_left (by norm_num) hV0 hV
    linarith
  have hQ_rew : (r * ba + bb) / (r / (cax * FJ) + 1 / (cbx * FJ)) < Q := by
    have heq : (r * ba + bb) / (r / cax + 1 / cbx) * FJ =
        (r * ba + bb) / (r / (cax * FJ) + 1 / (cbx * FJ)) := by
      rw [hD_rew]; field_simp [ne_of_gt hD_pos, ne_of_gt hFJ]
    linarith only [hQ, heq]
  -- If `r * ba + bb ≤ 0`, impossible unless `Q > 0`; wait, directly prove by contradiction!
  by_contra hboth; push_neg at hboth
  rcases hboth with ⟨h1, h2⟩
  have hD1 : 1 / (ca * Ft7) + 1 / (cb * Ft7) = (ca + cb) / (ca * cb * Ft7) := by
    field_simp [ne_of_gt hca, ne_of_gt hcb, ne_of_gt hFt7]; ring
  have hD2 : (ca / cb) / (ca * Ft7) + 1 / (cb * Ft7) = 2 / (cb * Ft7) := by
    field_simp [ne_of_gt hca, ne_of_gt hcb, ne_of_gt hFt7]; ring
  have haff1 : Q * (1 / (ca * Ft7) + 1 / (cb * Ft7)) ≤ 1 * ba + bb := by
    rw [hD1]
    have hpos_cc : 0 < ca + cb := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hpos_cc (mul_pos (mul_pos hca hcb) hFt7)))
    have hL : (ba + bb) * (ca * cb / (ca + cb)) * Ft7 * ((ca + cb) / (ca * cb * Ft7)) = 1 * ba + bb := by
      field_simp [ne_of_gt hca, ne_of_gt hcb, ne_of_gt hFt7, ne_of_gt hpos_cc]
    linarith only [hmul, hL]
  have haff2 : Q * ((ca / cb) / (ca * Ft7) + 1 / (cb * Ft7)) ≤ (ca / cb) * ba + bb := by
    rw [hD2]
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hcb hFt7)))
    have hL : (ca * ba + cb * bb) / 2 * Ft7 * (2 / (cb * Ft7)) = (ca / cb) * ba + bb := by
      field_simp [ne_of_gt hcb, ne_of_gt hFt7]
    linarith only [hmul, hL]
  -- Affine function `L(t) = (t * ba + bb) - Q * (t / U0 + 1 / V0)` is `≥ 0` at `t = 1` and `t = ca / cb`, hence at `r`!
  have haff_r : Q * (r / (ca * Ft7) + 1 / (cb * Ft7)) ≤ r * ba + bb := by
    let α : ℝ := ba - Q / (ca * Ft7)
    let β : ℝ := bb - Q / (cb * Ft7)
    have hL1 : 0 ≤ α * 1 + β := by
      dsimp only [α, β]
      have : Q * (1 / (ca * Ft7) + 1 / (cb * Ft7)) = Q / (ca * Ft7) * 1 + Q / (cb * Ft7) := by ring
      linarith only [haff1, this]
    have hL2 : 0 ≤ α * (ca / cb) + β := by
      dsimp only [α, β]
      have : Q * ((ca / cb) / (ca * Ft7) + 1 / (cb * Ft7)) = Q / (ca * Ft7) * (ca / cb) + Q / (cb * Ft7) := by ring
      linarith only [haff2, this]
    have hLr : 0 ≤ α * r + β := by
      rcases hr_btw with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · by_cases heq : (1 : ℝ) = ca / cb
        · have : r = 1 := by linarith
          rw [this]; exact hL1
        · have hsp : 0 < ca / cb - 1 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
          have hid : (ca / cb - 1) * (α * r + β) = (ca / cb - r) * (α * 1 + β) + (r - 1) * (α * (ca / cb) + β) := by ring
          have hnn : 0 ≤ (ca / cb - 1) * (α * r + β) := by
            have : 0 ≤ ca / cb - r := by linarith
            have : 0 ≤ r - 1 := by linarith
            nlinarith only [hid, hL1, hL2, ‹0 ≤ ca / cb - r›, ‹0 ≤ r - 1›]
          exact nonneg_of_mul_nonneg_right hnn hsp
      · by_cases heq : ca / cb = 1
        · have : r = 1 := by linarith
          rw [this]; exact hL1
        · have hsp : 0 < 1 - ca / cb := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
          have hid : (1 - ca / cb) * (α * r + β) = (1 - r) * (α * (ca / cb) + β) + (r - ca / cb) * (α * 1 + β) := by ring
          have hnn : 0 ≤ (1 - ca / cb) * (α * r + β) := by
            have : 0 ≤ 1 - r := by linarith
            have : 0 ≤ r - ca / cb := by linarith
            nlinarith only [hid, hL1, hL2, ‹0 ≤ 1 - r›, ‹0 ≤ r - ca / cb›]
          exact nonneg_of_mul_nonneg_right hnn hsp
    dsimp only [α, β] at hLr
    have : Q * (r / (ca * Ft7) + 1 / (cb * Ft7)) = Q / (ca * Ft7) * r + Q / (cb * Ft7) := by ring
    linarith only [hLr, this]
  have hQ_pos : 0 < Q := lt_of_le_of_lt (div_nonneg (by nlinarith) (le_of_lt hD_pos)) hQ_rew
  have hlt1 : r * ba + bb < Q * (r / (cax * FJ) + 1 / (cbx * FJ)) := (div_lt_iff₀ hD_pos).mp hQ_rew
  nlinarith only [hlt1, haff_r, hD_le, hQ_pos]

lemma sum_phi0_ge_quad {d : ℕ} (p : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (S : Finset (Fin (d + 1))) (hS_ne : S.Nonempty)
    {k_hi : ℝ} (hk_le : (S.card : ℝ) ≤ k_hi) :
    (3 / 2 : ℝ) * (∑ i ∈ S, p i) ^ 2 / k_hi ≤ ∑ i ∈ S, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hcs := sum_sq_div_ge S p (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hk_pos)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hdiv1 : ∑ i ∈ S, (p i) ^ 2 / (1 : ℝ) = ∑ i ∈ S, (p i) ^ 2 := Finset.sum_congr rfl (fun _ _ => div_one _)
  rw [hdiv1] at hcs
  have h1 : (∑ i ∈ S, p i) ^ 2 / k_hi ≤ ∑ i ∈ S, (p i) ^ 2 :=
    le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hk_pos hk_le) hcs
  have h2 : ∑ i ∈ S, (3 / 2 : ℝ) * (p i) ^ 2 ≤ ∑ i ∈ S, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h49 : 0 < 4 - 9 * p i := by linarith [hp_lt i]
    rw [le_div_iff₀ h49]; nlinarith only [sq_nonneg (p i), hp i]
  rw [← Finset.mul_sum] at h2
  have h3 : (3 / 2 : ℝ) * (∑ i ∈ S, p i) ^ 2 / k_hi = (3 / 2 : ℝ) * ((∑ i ∈ S, p i) ^ 2 / k_hi) := by ring
  linarith

lemma sum_phi0_ge_exact {d : ℕ} (p : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (S : Finset (Fin (d + 1))) (hS_ne : S.Nonempty)
    {k_hi : ℝ} (hk_le : (S.card : ℝ) ≤ k_hi) :
    6 * (∑ i ∈ S, p i) ^ 2 / (4 * k_hi - 9 * ∑ i ∈ S, p i) ≤
      ∑ i ∈ S, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
  have hV_pos : 0 < ∑ i ∈ S, (4 - 9 * p i) :=
    Finset.sum_pos (fun i _ => by linarith [hp_lt i]) hS_ne
  have hV_eq : ∑ i ∈ S, (4 - 9 * p i) = 4 * (S.card : ℝ) - 9 * ∑ i ∈ S, p i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hV_le : ∑ i ∈ S, (4 - 9 * p i) ≤ 4 * k_hi - 9 * ∑ i ∈ S, p i := by linarith
  have htitu := sum_sq_div_ge S p (fun i => 4 - 9 * p i) (fun i _ => by linarith [hp_lt i]) hV_pos
  have h1 : (∑ i ∈ S, p i) ^ 2 / (4 * k_hi - 9 * ∑ i ∈ S, p i) ≤ ∑ i ∈ S, (p i) ^ 2 / (4 - 9 * p i) :=
    le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hV_pos hV_le) htitu
  have hpull : ∑ i ∈ S, 6 * (p i) ^ 2 / (4 - 9 * p i) = 6 * ∑ i ∈ S, (p i) ^ 2 / (4 - 9 * p i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hpull, mul_div_assoc]
  linarith

lemma qtM_sub_ge_6sq {m : ℕ} (hm8 : 8 ≤ m) (hm12 : m ≤ 12)
    {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 161 / 1000) :
    6 * x ^ 2 ≤ qtM m x - x := by
  have hanti : qtM 12 x ≤ qtM m x := qtM_anti_m hm8 hm12 hx0 (by linarith)
  have h12 : 6 * x ^ 2 ≤ qtM 12 x - x := by
    unfold qtM; split_ifs with h
    · have h16 : 0 < 1 - 6 * x := by linarith
      have hid : x / (1 - 6 * x) - x - 6 * x ^ 2 = 36 * x ^ 3 / (1 - 6 * x) := by
        have h16r : 1 - x * 6 ≠ 0 := by linarith
        field_simp [ne_of_gt h16, h16r]; ring
      have hnn : 0 ≤ 36 * x ^ 3 / (1 - 6 * x) := by positivity
      linarith only [hid, hnn]
    · push_neg at h
      have hle : qMinM 12 x ≤ max x (qMinM 12 x) := le_max_right _ _
      have hq : 6 * x ^ 2 ≤ qMinM 12 x - x := by
        unfold qMinM
        have h1x : 0 < 1 - x := by linarith
        have hid : (((12 : ℕ) : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * ((12 : ℕ) : ℝ) * x + 6 * x - 8) /
              ((((12 : ℕ) : ℝ) - 6) ^ 2 * (1 - x)) - x - 6 * x ^ 2 =
            (216 * x ^ 3 - 612 * x ^ 2 + 162 * x - 8) / (36 * (1 - x)) := by
          field_simp [ne_of_gt h1x]; ring
        have hnum : 0 ≤ 216 * x ^ 3 - 612 * x ^ 2 + 162 * x - 8 := by
          have hx_lo : (1 / 12 : ℝ) ≤ x := by norm_num at h; linarith
          have hq2 : 0 ≤ -612 * x ^ 2 + 162 * x - 8 := by nlinarith only [hx_lo, hx_hi]
          have hc3 : 0 ≤ 216 * x ^ 3 := by positivity
          linarith only [hq2, hc3]
        have hnn : 0 ≤ (216 * x ^ 3 - 612 * x ^ 2 + 162 * x - 8) / (36 * (1 - x)) := by positivity
        linarith only [hid, hnn]
      linarith
  linarith

lemma qtM_ge_bt_t2 {m : ℕ} (hm13 : 13 ≤ m) (hm17 : m ≤ 17)
    {y : ℝ} (hy0 : 0 < y) (hy_hi : y ≤ 1 / 7) :
    1 + 5 * y ≤ qtM m y / y := by
  have hanti : qtM 17 y ≤ qtM m y := qtM_anti_m (by omega) hm17 (le_of_lt hy0) (by linarith)
  have h17 : (1 + 5 * y) * y ≤ qtM 17 y := by
    unfold qtM; split_ifs with h
    · rw [le_div_iff₀ (by linarith : 0 < 1 - 6 * y)]
      have h1 : y - (1 + 5 * y) * y * (1 - 6 * y) = y ^ 2 * (1 + 30 * y) := by ring
      have h2 : 0 ≤ y ^ 2 * (1 + 30 * y) := by positivity
      linarith only [h1, h2]
    · push_neg at h
      refine le_trans ?_ (le_max_right _ _)
      unfold qMinM
      have hden17 : 0 < (((17 : ℕ) : ℝ) - 6) ^ 2 * (1 - y) := by
        push_cast; have h1y : 0 < 1 - y := by linarith
        positivity
      rw [le_div_iff₀ hden17]
      have hy_lo : (1 / 17 : ℝ) ≤ y := by norm_num at h; linarith
      have hid : (((17 : ℕ) : ℝ) ^ 2 * y * (1 - 3 * y) + 4 * ((17 : ℕ) : ℝ) * y + 6 * y - 8) -
          (1 + 5 * y) * y * ((((17 : ℕ) : ℝ) - 6) ^ 2 * (1 - y)) =
          605 * y ^ 3 - 1351 * y ^ 2 + 242 * y - 8 := by ring
      have hnum : 0 ≤ 605 * y ^ 3 - 1351 * y ^ 2 + 242 * y - 8 := by
        have hcubic : 605 * y ^ 3 - 1351 * y ^ 2 + 242 * y - 8 =
            (1 / 7 - y) * (-605*y^2 + 8852*y/7 - 3006/49) +
            (605 * (1 / 7 : ℝ) ^ 3 - 1351 * (1 / 7) ^ 2 + 242 * (1 / 7) - 8) := by ring
        have hrem : 0 ≤ -605*y^2 + 8852*y/7 - 3006/49 := by
          have hprod : 0 ≤ (y - 1 / 17) * (1 / 7 - y) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [hprod, hy_lo, hy_hi]
        have h0 : 0 ≤ 605 * (1 / 7 : ℝ) ^ 3 - 1351 * (1 / 7) ^ 2 + 242 * (1 / 7) - 8 := by norm_num
        have hdiff : 0 ≤ 1 / 7 - y := by linarith
        nlinarith only [hcubic, hrem, h0, hdiff]
      linarith only [hid, hnum]
  exact (le_div_iff₀ hy0).mpr (le_trans h17 hanti)

lemma qtM_ge_bt_t3 {m : ℕ} (hm11 : 11 ≤ m) (hm12 : m ≤ 12)
    {y : ℝ} (hy0 : 0 < y) (hy_hi : y ≤ 151 / 1000) :
    1 + 6 * y + 27 * y ^ 2 ≤ qtM m y / y := by
  have hanti : qtM 12 y ≤ qtM m y := qtM_anti_m (by omega) hm12 (le_of_lt hy0) (by linarith)
  have h12 : (1 + 6 * y + 27 * y ^ 2) * y ≤ qtM 12 y := by
    unfold qtM; split_ifs with h
    · rw [le_div_iff₀ (by linarith : 0 < 1 - 6 * y)]
      have h1 : y - (1 + 6 * y + 27 * y ^ 2) * y * (1 - 6 * y) = 9 * y ^ 3 * (1 + 18 * y) := by ring
      have h2 : 0 ≤ 9 * y ^ 3 * (1 + 18 * y) := by positivity
      linarith only [h1, h2]
    · push_neg at h
      refine le_trans ?_ (le_max_right _ _)
      unfold qMinM
      have hden12 : 0 < (((12 : ℕ) : ℝ) - 6) ^ 2 * (1 - y) := by
        push_cast; have h1y : 0 < 1 - y := by linarith
        positivity
      rw [le_div_iff₀ hden12]
      have hy_lo : (1 / 12 : ℝ) ≤ y := by norm_num at h; linarith
      have hid : (((12 : ℕ) : ℝ) ^ 2 * y * (1 - 3 * y) + 4 * ((12 : ℕ) : ℝ) * y + 6 * y - 8) -
          (1 + 6 * y + 27 * y ^ 2) * y * ((((12 : ℕ) : ℝ) - 6) ^ 2 * (1 - y)) =
          972 * y ^ 4 - 756 * y ^ 3 - 612 * y ^ 2 + 162 * y - 8 := by ring
      have hnum : 0 ≤ 972 * y ^ 4 - 756 * y ^ 3 - 612 * y ^ 2 + 162 * y - 8 := by
        have h43 : (-92 : ℝ) * y ^ 2 ≤ 972 * y ^ 4 - 756 * y ^ 3 := by
          have : (-92 : ℝ) ≤ 972 * y ^ 2 - 756 * y := by nlinarith only [hy_lo, hy_hi]
          nlinarith only [this, sq_nonneg y]
        have hq2 : 0 ≤ -704 * y ^ 2 + 162 * y - 8 := by nlinarith only [hy_lo, hy_hi]
        linarith only [h43, hq2]
      linarith only [hid, hnum]
  exact (le_div_iff₀ hy0).mpr (le_trans h12 hanti)

lemma qtM_eq_lo {m : ℕ} {x : ℝ} (h : x ≤ 1 / (m : ℝ)) :
    qtM m x = x / (1 - 6 * x) := by
  unfold qtM; rw [if_pos h]

lemma qtM_eq_hi {m : ℕ} (hm8 : 8 ≤ m) (hm35 : m ≤ 35) {x : ℝ}
    (hlo : 1 / (m : ℝ) ≤ x) (hhi : x < 1 / 6) :
    qtM m x = qMinM m x := by
  unfold qtM; split_ifs with h
  · have hEq : x = 1 / (m : ℝ) := le_antisymm h hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm6_ne : (m : ℝ) - 6 ≠ 0 := by
      have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      linarith
    have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    have h1x_ne : 1 - (1 / (m : ℝ)) ≠ 0 := by
      have h1 : 1 - (1 / (m : ℝ)) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
      rw [h1]; exact div_ne_zero (by linarith) (ne_of_gt hm_pos)
    have h16_ne : 1 - 6 * (1 / (m : ℝ)) ≠ 0 := by
      have h1 : 1 - 6 * (1 / (m : ℝ)) = ((m : ℝ) - 6) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
      rw [h1]; exact div_ne_zero (by linarith) (ne_of_gt hm_pos)
    rw [hEq]; unfold qMinM
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hm_pos, hm6_ne, hm1_ne, h1x_ne, h16_ne]; ring
  · exact max_eq_right (qMinM_ge_self hm8 hm35 hlo (le_of_lt hhi))

lemma sum_dQm_ge {d : ℕ} (hd7 : 7 ≤ d) (hd11 : d ≤ 11)
    (p : Fin (d + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (Im : Finset (Fin (d + 1))) (kstar : Fin (d + 1)) (hkstar : kstar ∈ Im)
    (hrem_ne : (Im.erase kstar).Nonempty)
    {s_hi : ℝ} (hs_le : ((Im.erase kstar).card : ℝ) ≤ s_hi) :
    (qtM (d + 1) (p kstar) - p kstar) + 6 * ((∑ k ∈ Im, p k) - p kstar) ^ 2 / s_hi ≤
      ∑ k ∈ Im, (qtM (d + 1) (p k) - p k) := by
  rw [← Finset.add_sum_erase Im (fun k => qtM (d + 1) (p k) - p k) hkstar]
  have hS_p : ∑ k ∈ Im.erase kstar, p k = (∑ k ∈ Im, p k) - p kstar := by
    have := Finset.add_sum_erase Im p hkstar; linarith
  have hs_pos : (0 : ℝ) < ((Im.erase kstar).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hrem_ne
  have hcs := sum_sq_div_ge (Im.erase kstar) p (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hs_pos)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS_p] at hcs
  have hdiv1 : ∑ k ∈ Im.erase kstar, (p k) ^ 2 / (1 : ℝ) = ∑ k ∈ Im.erase kstar, (p k) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ => div_one _)
  rw [hdiv1] at hcs
  have hsq : ((∑ k ∈ Im, p k) - p kstar) ^ 2 / s_hi ≤ ∑ k ∈ Im.erase kstar, (p k) ^ 2 :=
    le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hs_pos hs_le) hcs
  have hterm : ∑ k ∈ Im.erase kstar, 6 * (p k) ^ 2 ≤ ∑ k ∈ Im.erase kstar, (qtM (d + 1) (p k) - p k) :=
    Finset.sum_le_sum (fun k _ => qtM_sub_ge_6sq (by omega) (by omega) (hp k) (hp_hi k))
  rw [← Finset.mul_sum] at hterm
  have : 6 * ((∑ k ∈ Im, p k) - p kstar) ^ 2 / s_hi = 6 * (((∑ k ∈ Im, p k) - p kstar) ^ 2 / s_hi) := by ring
  linarith

lemma sum_phi1_d7_ge (p : Fin 8 → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (S : Finset (Fin 8)) (hS_ne : S.Nonempty)
    {k_hi : ℝ} (hk_le : (S.card : ℝ) ≤ k_hi)
    (hP_lo : k_hi / 8 ≤ ∑ i ∈ S, p i) :
    (4 / 7 : ℝ) * (8 * (∑ i ∈ S, p i) - k_hi) ^ 2 / k_hi ≤
      ∑ i ∈ S, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hpt : ∀ i ∈ S, (4 / 7 : ℝ) * (max 0 (8 * p i - 1)) ^ 2 ≤
      phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i) := by
    intro i _
    have heq := phiVal_qtM_sub_eq_small_m (m := 8) (by omega) (by omega) (hp i) (hp_lt i)
    have hm8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [heq, hm8]
    by_cases h : 8 * p i - 1 ≤ 0
    · rw [max_eq_left h]; norm_num
    · push_neg at h
      rw [max_eq_right (le_of_lt h)]
      have h1x : 0 < 1 - p i := by linarith [hp_lt i]
      have h1x_le : 1 - p i ≤ 7 / 8 := by linarith
      have h1 : (4 / 7 : ℝ) ≤ 2 / ((8 - 6) ^ 2 * (1 - p i)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hsq : 0 ≤ (8 * p i - 1) ^ 2 := sq_nonneg _
      have hr : 2 * (8 * p i - 1) ^ 2 / ((8 - 6) ^ 2 * (1 - p i)) =
          (2 / ((8 - 6) ^ 2 * (1 - p i))) * (8 * p i - 1) ^ 2 := by ring
      rw [hr]; exact mul_le_mul_of_nonneg_right h1 hsq
  have hsum1 := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum1
  have hcs := sum_sq_div_ge S (fun i => max 0 (8 * p i - 1)) (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hk_pos)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hdiv1 : ∑ i ∈ S, (max 0 (8 * p i - 1)) ^ 2 / (1 : ℝ) = ∑ i ∈ S, (max 0 (8 * p i - 1)) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ => div_one _)
  rw [hdiv1] at hcs
  have hlin : 8 * (∑ i ∈ S, p i) - k_hi ≤ ∑ i ∈ S, max 0 (8 * p i - 1) := by
    have h1 : ∑ i ∈ S, (8 * p i - 1) ≤ ∑ i ∈ S, max 0 (8 * p i - 1) :=
      Finset.sum_le_sum (fun i _ => le_max_right _ _)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  have hsq_le : (8 * (∑ i ∈ S, p i) - k_hi) ^ 2 ≤ (∑ i ∈ S, max 0 (8 * p i - 1)) ^ 2 := by
    have h0 : 0 ≤ 8 * (∑ i ∈ S, p i) - k_hi := by linarith
    nlinarith only [h0, hlin]
  have hstep1 : (8 * (∑ i ∈ S, p i) - k_hi) ^ 2 / k_hi ≤ (∑ i ∈ S, max 0 (8 * p i - 1)) ^ 2 / (S.card : ℝ) :=
    le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hk_pos hk_le) (div_le_div_of_nonneg_right hsq_le (le_of_lt hk_pos))
  have hstep := le_trans hstep1 hcs
  have hmul : (4 / 7 : ℝ) * (8 * (∑ i ∈ S, p i) - k_hi) ^ 2 / k_hi =
      (4 / 7 : ℝ) * ((8 * (∑ i ∈ S, p i) - k_hi) ^ 2 / k_hi) := by ring
  linarith

lemma qt8_tan_sum_le (p : Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (S : Finset (Fin 8)) (hScard : S.card = 6)
    {a0 c0 c1 : ℝ} (hP_lo : 5 * (161 / 1000 : ℝ) + a0 ≤ ∑ i ∈ S, p i)
    (htan : ∀ x : ℝ, a0 ≤ x → x ≤ 161 / 1000 → qtM 8 x ≤ c0 + c1 * x) :
    ∑ i ∈ S, qtM 8 (p i) ≤ 6 * c0 + c1 * ∑ i ∈ S, p i := by
  have hpt : ∀ i ∈ S, qtM 8 (p i) ≤ c0 + c1 * p i := by
    intro i hi
    have hrem_card : (S.erase i).card = 5 := by rw [Finset.card_erase_of_mem hi, hScard]
    have hrem_le : ∑ j ∈ S.erase i, p j ≤ 5 * (161 / 1000 : ℝ) := by
      have h1 : ∑ j ∈ S.erase i, p j ≤ ∑ _j ∈ S.erase i, (161 / 1000 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hp_hi j)
      rw [Finset.sum_const, hrem_card, nsmul_eq_mul] at h1; norm_num at h1 ⊢; linarith
    have hadd := Finset.add_sum_erase S p hi
    exact htan (p i) (by linarith) (hp_hi i)
  calc ∑ i ∈ S, qtM 8 (p i) ≤ ∑ i ∈ S, (c0 + c1 * p i) := Finset.sum_le_sum hpt
    _ = (∑ _i ∈ S, c0) + c1 * ∑ i ∈ S, p i := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 6 * c0 + c1 * ∑ i ∈ S, p i := by rw [Finset.sum_const, hScard, nsmul_eq_mul]; norm_num

lemma phiVal_d7_B_bound (p : Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (Im Ip : Finset (Fin 8)) (hdisj : Disjoint Ip Im)
    (hpart : ∀ i : Fin 8, 0 < p i → i ∈ Ip ∨ i ∈ Im)
    (kstar : Fin 8) (hkstar : kstar ∈ Im)
    (hkstar_max : ∀ k ∈ Im, p k ≤ p kstar) (hyv_pos : 0 < p kstar) :
    ∑ i, phiVal (p i) (qtM 8 (p i)) ≤
      (67 / 10 : ℝ) * (∑ i ∈ Ip, p i) +
      (phiVal (p kstar) (qtM 8 (p kstar)) / p kstar) * (∑ k ∈ Im, p k) := by
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  have hsum_split : ∑ i, phiVal (p i) (qtM 8 (p i)) =
      (∑ i ∈ Ip, phiVal (p i) (qtM 8 (p i))) + (∑ k ∈ Im, phiVal (p k) (qtM 8 (p k))) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)).symm
    have hpi0 : p i = 0 := by
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    rw [hpi0]; unfold qtM; rw [if_pos (by norm_num)]; unfold phiVal; norm_num
  have hIp_le : ∑ i ∈ Ip, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * ∑ i ∈ Ip, p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsl := phiVal_qtM_le_slope (m := 8) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
    have hval : phiVal (161 / 1000 : ℝ) (qtM 8 (161 / 1000)) / (161 / 1000) ≤ 67 / 10 := by
      rw [qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num) (by norm_num)]
      unfold phiVal qMinM; norm_num
    exact le_trans hsl (mul_le_mul_of_nonneg_right hval (hp i))
  have hIm_le : ∑ k ∈ Im, phiVal (p k) (qtM 8 (p k)) ≤
      (phiVal (p kstar) (qtM 8 (p kstar)) / p kstar) * ∑ k ∈ Im, p k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    exact phiVal_qtM_le_slope (m := 8) (by omega) (by omega) (hp k) (hkstar_max k hk) hyv_pos (hp_lt kstar)
  linarith

lemma qt8_tan_a000 {x : ℝ} (hlo : (0 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (0 : ℝ) + (319 / 50 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a000_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a000_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a034 {x : ℝ} (hlo : (17 / 500 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a034_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a034_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a045 {x : ℝ} (hlo : (9 / 200 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a045_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a045_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a052 {x : ℝ} (hlo : (13 / 250 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a052_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a052_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a070 {x : ℝ} (hlo : (7 / 100 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a070_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a070_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a078 {x : ℝ} (hlo : (39 / 500 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a078_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a078_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith


end MathStudio.PS1D_ColumnN3_Exact
