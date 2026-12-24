import MathStudio.Solutions.PS1D_Part4

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact


lemma qt8_tan_a079 {x : ℝ} (hlo : (79 / 1000 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a079_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a079_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a086 {x : ℝ} (hlo : (43 / 500 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a086_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a086_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a088 {x : ℝ} (hlo : (11 / 125 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a088_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a088_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a093 {x : ℝ} (hlo : (93 / 1000 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a093_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a093_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a100 {x : ℝ} (hlo : (1 / 10 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-128 / 125 : ℝ) + (637 / 50 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have h16 : 0 < 1 - 6 * x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a100_lo hlo (by norm_num at h; linarith)
    rw [div_le_iff₀ h16]; linarith
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a100_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

lemma qt8_tan_a125 {x : ℝ} (hlo : (1 / 8 : ℝ) ≤ x) (hhi : x ≤ (161 / 1000 : ℝ)) :
    qtM 8 x ≤ (-297 / 250 : ℝ) + (69 / 5 : ℝ) * x := by
  unfold qtM; split_ifs with h
  ·
    have hx : x = 1 / 8 := by norm_num at h; linarith
    rw [hx]; norm_num
  · push_neg at h
    have hx_lo : (1 / 8 : ℝ) ≤ x := by norm_num at h; linarith
    rw [max_eq_right (qMinM_ge_self (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith))]
    unfold qMinM
    have h1x : 0 < 1 - x := by linarith
    have hc := PS1D_Wave3B_Certs.qt8_tan_a125_hi hx_lo hhi
    rw [div_le_iff₀ (by positivity : 0 < (((8 : ℕ) : ℝ) - 6) ^ 2 * (1 - x))]
    have h4 : (((8 : ℕ) : ℝ) - 6) ^ 2 = 4 := by norm_num
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h4, h8]; linarith

set_option maxHeartbeats 1600000 in
/-- Tier 2 of Lemma 8: `12 ≤ d ≤ 16`, `p_i ≤ 1 / 7`. -/
lemma lemma8_d12_16 {d : ℕ} (hd12 : 12 ≤ d) (hd16 : d ≤ 16)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 1 / 7) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  have hm8 : 8 ≤ d + 1 := by omega
  have hm13 : 13 ≤ d + 1 := by omega
  have hm17 : d + 1 ≤ 17 := by omega
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (by omega) p hp hp_sum hp_lt
  let qhat : Fin (d + 1) → ℝ := fun i => (1 - lam) * p i + lam * qtM (d + 1) (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds hm8 (hp i) (hp_lt i)).1; nlinarith only [hlam0, hlam1, this]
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
  have hg_nn : ∀ i, 0 < p i → 0 ≤ g i := by
    by_contra hneg; push_neg at hneg
    let Im := Finset.univ.filter (fun i => 0 < p i ∧ g i < 0)
    let Ip := Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i)
    have hIm_ne : Im.Nonempty := by
      rcases hneg with ⟨i0, hi0p, hi0g⟩; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0p, hi0g⟩⟩
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Finset.exists_max_image Im p hIm_ne
    obtain ⟨istar, histar, hlt⟩ := lemma8_eq1_eq2 p qhat g hp hp_lt hq_ge hMg Im Ip rfl rfl kstar hkstar hkstar_max
    have hdisj : Disjoint Ip Im := by
      rw [Finset.disjoint_left]; intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    have hpart : ∀ i : Fin (d + 1), 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
      by_cases hgi : 0 ≤ g i
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩
    have hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    let P := ∑ i ∈ Ip, p i
    let yv := p kstar
    have hyv_pos : 0 < yv := (Finset.mem_filter.mp hkstar).2.1
    have hyv_hi : yv ≤ 1 / 7 := hp_hi kstar
    have hyv_le_1P : yv ≤ 1 - P := by
      have := Finset.single_le_sum (fun k _ => hp k) hkstar; dsimp only [P, yv]; linarith
    have hP_le1 : P ≤ 1 := by have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k); dsimp only [P]; linarith
    by_cases hP_small : P ≤ 1 / 7
    · exact lemma8_small_P (by omega) p qhat lam hlam0 hlam1 hp hp_sum (fun i => by linarith [hp_hi i])
        (fun _ => rfl) Im Ip hdisj hpart_p (by linarith) kstar hkstar hyv_pos istar histar hlt
    push_neg at hP_small
    let Cm : ℝ := ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6)
    have hCm_lo : (17 / 11 : ℝ) ≤ Cm := by
      have hm_r : ((d + 1 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast hm17
      have hm_lo : (13 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hm13
      have hm6 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) - 6 := by linarith
      dsimp only [Cm]; rw [le_div_iff₀ hm6]; linarith
    have hCm_hi : Cm ≤ 13 / 7 := by
      have hm_r : (13 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hm13
      dsimp only [Cm]; rw [div_le_iff₀ (by linarith)]; linarith
    have hA_le : ∑ i, phiVal (p i) (p i) ≤ 4 / 3 := by
      have h1 := phiVal_self_sum_le p hp hp_sum (τ := 1 / 7) (by norm_num) hp_hi; linarith
    have hB_le : ∑ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ 26 / 10 := by
      have hpt : ∀ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ (26 / 10 : ℝ) * p i := by
        intro i
        have hanti : qtM (d + 1) (p i) ≤ qtM 13 (p i) := qtM_anti_m (by omega) hm13 (hp i) (hp_lt i)
        have hmon : phiVal (p i) (qtM (d + 1) (p i)) ≤ phiVal (p i) (qtM 13 (p i)) := by
          unfold phiVal; apply div_le_div_of_nonneg_right _ (by linarith [hp_lt i]); nlinarith [hp_lt i]
        have hsl := phiVal_qtM_le_slope (m := 13) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
        have hval : phiVal (1 / 7 : ℝ) (qtM 13 (1 / 7)) / (1 / 7) ≤ 26 / 10 := by
          rw [qtM_eq_hi (m := 13) (by omega) (by omega) (by norm_num) (by norm_num)]
          unfold phiVal qMinM; norm_num
        exact le_trans (le_trans hmon hsl) (mul_le_mul_of_nonneg_right hval (hp i))
      calc ∑ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ ∑ i, (26 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hpt i)
        _ = 26 / 10 := by rw [← Finset.mul_sum, hp_sum, mul_one]
    have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
        (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM (d + 1) (p i))) := by
      have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM (d + 1) (p i)) := by
        intro i; dsimp only [qhat]; unfold phiVal
        have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
        have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
        field_simp [h49, h49r]; ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlam_pos : 0 < lam := by
      by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
      have hge : Cm ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM (d + 1) (p i))) := by
        rw [← hPhi_lin]; exact hPhi_ge
      rw [h0] at hge; linarith
    have hR1 := lemma8_R1_identity (by omega) p qhat lam Cm hp hp_lt (fun _ => rfl) (hPhi_eq hlam_pos) Im Ip hdisj hpart
    have hphi0_nn : 0 ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (by positivity) (by linarith [hp_lt i]))
    have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i)) :=
      Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds hm8 (hp i) (hp_lt i)).2))
    have hQm_ge : 1 - P ≤ ∑ k ∈ Im, qhat k := by
      have : ∑ k ∈ Im, p k ≤ ∑ k ∈ Im, qhat k := Finset.sum_le_sum (fun k _ => hq_ge k); dsimp only [P]; linarith
    have hRHS_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤ Cm - 2 * (1 - P) := by
      have h1 : 0 ≤ (1 - lam) * ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := mul_nonneg (by linarith) hphi0_nn
      have h2 : 0 ≤ lam * ∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i)) := mul_nonneg hlam0 hphi1_nn
      linarith only [hR1, hQm_ge, h1, h2]
    have hbase_ge : (1 - 2 * (1 / 7 : ℝ) - 2 * yv) * (1 + 2 * (P - 1 / 7) / (1 - 2 * (1 / 7))) ≤
        (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
      have hS_p : ∑ k ∈ Ip.erase istar, p k = P - p istar := by
        have := Finset.add_sum_erase Ip p histar; dsimp only [P]; linarith
      have hF1 : 1 + 2 * (P - p istar) / (1 - 2 * p istar) ≤
          1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) := by
        have hstep1 : ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar) ≤
            ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k) :=
          Finset.sum_le_sum (fun k (_ : k ∈ Ip.erase istar) =>
            div_le_div_of_nonneg_left (hp k) (by linarith [hp_lt istar, hp_lt k]) (by linarith [hp k]))
        have hpull : ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar) = (P - p istar) / (1 - 2 * p istar) := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hS_p]
        rw [hpull] at hstep1; rw [mul_div_assoc]; linarith
      have hmono : (1 - 2 * (1 / 7 : ℝ) - 2 * yv) * (1 + 2 * (P - 1 / 7) / (1 - 2 * (1 / 7))) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) := by
        have hx0 := hp istar; have hx1 := hp_hi istar
        have hd1 : 0 < 1 - 2 * p istar := by linarith
        have hid : (1 - 2 * p istar - 2 * yv) * (1 + 2 * (P - p istar) / (1 - 2 * p istar)) -
            (1 - 2 * (1 / 7 : ℝ) - 2 * yv) * (1 + 2 * (P - 1 / 7) / (1 - 2 * (1 / 7))) =
            (1 / 7 - p istar) * (20 - 40 * p istar + 28 * yv * (2 * P - 1)) / (5 * (1 - 2 * p istar)) := by
          have hd1r : 1 - p istar * 2 ≠ 0 := by linarith
          field_simp [ne_of_gt hd1, hd1r]; ring
        have hnum : 0 ≤ 20 - 40 * p istar + 28 * yv * (2 * P - 1) := by
          nlinarith only [hx0, hx1, hyv_pos, hyv_hi, hP_small, hP_le1]
        have hnn : 0 ≤ (1 / 7 - p istar) * (20 - 40 * p istar + 28 * yv * (2 * P - 1)) / (5 * (1 - 2 * p istar)) := by
          have : 0 ≤ 1 / 7 - p istar := by linarith
          positivity
        linarith only [hid, hnn]
      have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
      nlinarith only [hmono, hF1, h12]
    have hbt_lam : (1 - lam) + lam * (1 + 5 * yv) ≤ qhat kstar / yv := by
      have h1 := qtM_ge_bt_t2 hm13 hm17 hyv_pos hyv_hi
      have h2 : qhat kstar / yv = (1 - lam) + lam * (qtM (d + 1) yv / yv) := by
        have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
      rw [h2]; nlinarith only [hlam0, h1]
    let L0 : ℝ := (1 - 2 * (1 / 7 : ℝ) - 2 * yv) * (1 + 2 * (P - 1 / 7) / (1 - 2 * (1 / 7)))
    let L1 : ℝ := (1 + 5 * yv) * L0
    let c0 : ℝ := 2 * (1 - P)
    let f1_0 : ℝ := L0 - (Cm - c0)
    let f1_1 : ℝ := L1 - (Cm - c0)
    have hbase_nn : 0 ≤ L0 := by
      dsimp only [L0]
      exact mul_nonneg (by linarith) (by norm_num; linarith)
    have hbt_pos : 0 ≤ (1 - lam) + lam * (1 + 5 * yv) := by nlinarith only [hlam0, hlam1, hyv_pos]
    have hmain_ineq : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hL : ((1 - lam) + lam * (1 + 5 * yv)) * L0 ≤
          (qhat kstar / yv) * ((1 - 2 * p istar - 2 * yv) *
            (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k))) :=
        le_trans (mul_le_mul_of_nonneg_right hbt_lam hbase_nn) (mul_le_mul_of_nonneg_left hbase_ge (le_trans hbt_pos hbt_lam))
      have hrew : (1 - lam) * f1_0 + lam * f1_1 = ((1 - lam) + lam * (1 + 5 * yv)) * L0 - (Cm - c0) := by
        dsimp only [f1_0, f1_1, L1]; ring
      dsimp only [L0, yv, c0] at hL hrew; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_le, hL, hrew]
    by_cases hP_cut : P ≤ 6 / 7
    ·
      have hf11_hi : 0 < L1 - (13 / 7 - c0) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_R1_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : L1 - (13 / 7 - c0) = (-28*P*yv^2 + 22*P*yv/5 - 6*yv^2 + 33*yv/35 + 4/7 : ℝ) := by
          dsimp only [L1, c0]; ring
        linarith only [hc, hid]
      have hf11 : 0 < f1_1 := by dsimp only [f1_1]; linarith only [hf11_hi, hCm_hi]
      have hcomb_lo : 0 < (26 / 10 - 17 / 11) * (L0 - (17 / 11 - c0)) + (17 / 11 - 4 / 3) * (L1 - (17 / 11 - c0)) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_lo_R1_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : (26 / 10 - 17 / 11) * (L0 - (17 / 11 - c0)) + (17 / 11 - 4 / 3) * (L1 - (17 / 11 - c0)) =
            (-196*P*yv^2/33 - 4102*P*yv/825 - 14*yv^2/11 - 293*yv/275 + 1292/1155 : ℝ) := by dsimp only [L0, L1, c0]; ring
        linarith only [hc, hid]
      have hcomb_hi : 0 < (26 / 10 - 13 / 7) * (L0 - (13 / 7 - c0)) + (13 / 7 - 4 / 3) * (L1 - (13 / 7 - c0)) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_R1_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : (26 / 10 - 13 / 7) * (L0 - (13 / 7 - c0)) + (13 / 7 - 4 / 3) * (L1 - (13 / 7 - c0)) =
            (-44*P*yv^2/3 - 974*P*yv/525 - 22*yv^2/7 - 487*yv/1225 + 76/105 : ℝ) := by dsimp only [L0, L1, c0]; ring
        linarith only [hc, hid]
      have hcomb := lemma8_comb_linear_Cm hCm_lo hCm_hi (by norm_num) hcomb_lo hcomb_hi
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by linarith) (by rw [← hPhi_lin]; exact hPhi_ge) hf11 hcomb
      linarith only [hpos, hmain_ineq]
    · push_neg at hP_cut
      have hf11_hi : 0 < L1 - (13 / 7 - c0) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_R2_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : L1 - (13 / 7 - c0) = (-28*P*yv^2 + 22*P*yv/5 - 6*yv^2 + 33*yv/35 + 4/7 : ℝ) := by
          dsimp only [L1, c0]; ring
        linarith only [hc, hid]
      have hf11 : 0 < f1_1 := by dsimp only [f1_1]; linarith only [hf11_hi, hCm_hi]
      have hcomb_lo : 0 < (26 / 10 - 17 / 11) * (L0 - (17 / 11 - c0)) + (17 / 11 - 4 / 3) * (L1 - (17 / 11 - c0)) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_lo_R2_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : (26 / 10 - 17 / 11) * (L0 - (17 / 11 - c0)) + (17 / 11 - 4 / 3) * (L1 - (17 / 11 - c0)) =
            (-196*P*yv^2/33 - 4102*P*yv/825 - 14*yv^2/11 - 293*yv/275 + 1292/1155 : ℝ) := by dsimp only [L0, L1, c0]; ring
        linarith only [hc, hid]
      have hcomb_hi : 0 < (26 / 10 - 13 / 7) * (L0 - (13 / 7 - c0)) + (13 / 7 - 4 / 3) * (L1 - (13 / 7 - c0)) := by
        have hc := PS1D_Wave3B_Certs.cert_t2_R2_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : (26 / 10 - 13 / 7) * (L0 - (13 / 7 - c0)) + (13 / 7 - 4 / 3) * (L1 - (13 / 7 - c0)) =
            (-44*P*yv^2/3 - 974*P*yv/525 - 22*yv^2/7 - 487*yv/1225 + 76/105 : ℝ) := by dsimp only [L0, L1, c0]; ring
        linarith only [hc, hid]
      have hcomb := lemma8_comb_linear_Cm hCm_lo hCm_hi (by norm_num) hcomb_lo hcomb_hi
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by linarith) (by rw [← hPhi_lin]; exact hPhi_ge) hf11 hcomb
      linarith only [hpos, hmain_ineq]
  intro i j hpi hpj _
  linarith [hg_nn i hpi, hg_nn j hpj]

set_option maxHeartbeats 1600000 in
/-- Tier 3 of Lemma 8: `10 ≤ d ≤ 11`, `p_i ≤ 151 / 1000`. -/
lemma lemma8_d10_11 {d : ℕ} (hd10 : 10 ≤ d) (hd11 : d ≤ 11)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 151 / 1000) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  have hm8 : 8 ≤ d + 1 := by omega
  have hm11 : 11 ≤ d + 1 := by omega
  have hm12 : d + 1 ≤ 12 := by omega
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (by omega) p hp hp_sum hp_lt
  let qhat : Fin (d + 1) → ℝ := fun i => (1 - lam) * p i + lam * qtM (d + 1) (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds hm8 (hp i) (hp_lt i)).1; nlinarith only [hlam0, hlam1, this]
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
  have hg_nn : ∀ i, 0 < p i → 0 ≤ g i := by
    by_contra hneg; push_neg at hneg
    let Im := Finset.univ.filter (fun i => 0 < p i ∧ g i < 0)
    let Ip := Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i)
    have hIm_ne : Im.Nonempty := by
      rcases hneg with ⟨i0, hi0p, hi0g⟩; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0p, hi0g⟩⟩
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Finset.exists_max_image Im p hIm_ne
    obtain ⟨istar, histar, hlt⟩ := lemma8_eq1_eq2 p qhat g hp hp_lt hq_ge hMg Im Ip rfl rfl kstar hkstar hkstar_max
    have hdisj : Disjoint Ip Im := by
      rw [Finset.disjoint_left]; intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    have hpart : ∀ i : Fin (d + 1), 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
      by_cases hgi : 0 ≤ g i
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩
    have hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    let P := ∑ i ∈ Ip, p i
    let yv := p kstar
    have hyv_pos : 0 < yv := (Finset.mem_filter.mp hkstar).2.1
    have hyv_hi : yv ≤ 151 / 1000 := hp_hi kstar
    have hyv_le_1P : yv ≤ 1 - P := by
      have := Finset.single_le_sum (fun k _ => hp k) hkstar; dsimp only [P, yv]; linarith
    have hP_le1 : P ≤ 1 := by have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k); dsimp only [P]; linarith
    by_cases hP_small : P ≤ 151 / 1000
    · exact lemma8_small_P (by omega) p qhat lam hlam0 hlam1 hp hp_sum (fun i => by linarith [hp_hi i])
        (fun _ => rfl) Im Ip hdisj hpart_p (by linarith) kstar hkstar hyv_pos istar histar hlt
    push_neg at hP_small
    have hcard_sum : Ip.card + Im.card ≤ d + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hIp_ne : Ip.Nonempty := ⟨istar, histar⟩
    have hIp_card_le : (Ip.card : ℝ) ≤ 11 := by
      have : 1 ≤ Im.card := Finset.card_pos.mpr hIm_ne
      exact_mod_cast (by omega : Ip.card ≤ 11)
    have hIm_card_le : (Im.card : ℝ) ≤ 11 := by
      have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
      exact_mod_cast (by omega : Im.card ≤ 11)
    have hyv_lo : (1 - P) / 11 ≤ yv := by
      have h1 : 1 - P ≤ (Im.card : ℝ) * yv := by
        have hsum_le : ∑ k ∈ Im, p k ≤ ∑ _k ∈ Im, yv := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le; dsimp only [P]; linarith
      nlinarith only [h1, hIm_card_le, hyv_pos]
    let Cm : ℝ := ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6)
    have hCm_lo : (2 : ℝ) ≤ Cm := by
      have hm_r : ((d + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hm12
      have hm_lo : (11 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hm11
      have hm6 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) - 6 := by linarith
      dsimp only [Cm]; rw [le_div_iff₀ hm6]; linarith
    have hCm_hi : Cm ≤ 11 / 5 := by
      have hm_r : (11 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hm11
      dsimp only [Cm]; rw [div_le_iff₀ (by linarith)]; linarith
    have hA_le : ∑ i, phiVal (p i) (p i) ≤ 7 / 5 := by
      have h1 := phiVal_self_sum_le p hp hp_sum (τ := 151 / 1000) (by norm_num) hp_hi; linarith
    have hB_le : ∑ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ 33 / 10 := by
      have hpt : ∀ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ (33 / 10 : ℝ) * p i := by
        intro i
        have hanti : qtM (d + 1) (p i) ≤ qtM 11 (p i) := qtM_anti_m (by omega) hm11 (hp i) (hp_lt i)
        have hmon : phiVal (p i) (qtM (d + 1) (p i)) ≤ phiVal (p i) (qtM 11 (p i)) := by
          unfold phiVal; apply div_le_div_of_nonneg_right _ (by linarith [hp_lt i]); nlinarith [hp_lt i]
        have hsl := phiVal_qtM_le_slope (m := 11) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
        have hval : phiVal (151 / 1000 : ℝ) (qtM 11 (151 / 1000)) / (151 / 1000) ≤ 33 / 10 := by
          rw [qtM_eq_hi (m := 11) (by omega) (by omega) (by norm_num) (by norm_num)]
          unfold phiVal qMinM; norm_num
        exact le_trans (le_trans hmon hsl) (mul_le_mul_of_nonneg_right hval (hp i))
      calc ∑ i, phiVal (p i) (qtM (d + 1) (p i)) ≤ ∑ i, (33 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hpt i)
        _ = 33 / 10 := by rw [← Finset.mul_sum, hp_sum, mul_one]
    have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
        (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM (d + 1) (p i))) := by
      have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM (d + 1) (p i)) := by
        intro i; dsimp only [qhat]; unfold phiVal
        have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
        have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
        field_simp [h49, h49r]; ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlam_pos : 0 < lam := by
      by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
      have hge : Cm ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM (d + 1) (p i))) := by
        rw [← hPhi_lin]; exact hPhi_ge
      rw [h0] at hge; linarith
    have hR1 := lemma8_R1_identity (by omega) p qhat lam Cm hp hp_lt (fun _ => rfl) (hPhi_eq hlam_pos) Im Ip hdisj hpart
    have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 11 + (3 / 2 : ℝ) * yv ^ 2 ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
      have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_card_le
      have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
      have h3 : 6 * (p kstar) ^ 2 / (4 - 9 * p kstar) ≤ ∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k) :=
        Finset.single_le_sum (f := fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) (fun k _ => div_nonneg (by positivity) (by linarith [hp_lt k])) hkstar
      have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
      linarith
    have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i)) :=
      Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds hm8 (hp i) (hp_lt i)).2))
    have hQm_ge : (1 - P) + lam * (6 * yv ^ 2) ≤ ∑ k ∈ Im, qhat k := by
      have hsub : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM (d + 1) (p k) - p k) := by
        have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM (d + 1) (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
      have hdq : 6 * yv ^ 2 ≤ ∑ k ∈ Im, (qtM (d + 1) (p k) - p k) := by
        have h1 := qtM_sub_ge_6sq (by omega) hm12 (le_of_lt hyv_pos) (by linarith)
        have h2 : qtM (d + 1) (p kstar) - p kstar ≤ ∑ k ∈ Im, (qtM (d + 1) (p k) - p k) :=
          Finset.single_le_sum (f := fun k => qtM (d + 1) (p k) - p k) (fun k _ => by linarith [(qtM_bounds hm8 (hp k) (hp_lt k)).1]) hkstar
        linarith
      rw [hsub]; nlinarith only [hlam0, hdq]
    have hRHS_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
        (1 - lam) * (Cm - (2 * (1 - P) + (3 / 2 : ℝ) * P ^ 2 / 11 + (3 / 2 : ℝ) * yv ^ 2)) +
        lam * (Cm - (2 * (1 - P) + 12 * yv ^ 2)) := by
      have h1 : (1 - lam) * ((3 / 2 : ℝ) * P ^ 2 / 11 + (3 / 2 : ℝ) * yv ^ 2) ≤
          (1 - lam) * ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := mul_le_mul_of_nonneg_left hphi0_ge (by linarith)
      have h2 : 0 ≤ lam * ∑ i, (phiVal (p i) (qtM (d + 1) (p i)) - qtM (d + 1) (p i)) := mul_nonneg hlam0 hphi1_nn
      linarith only [hR1, hQm_ge, h1, h2]
    have hbase_ge : (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 151 / 1000) / (1 - 2 * (151 / 1000) - 2 * (P - 151 / 1000) / 10)) ≤
        (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
      have hr_le : ((Ip.erase istar).card : ℝ) ≤ 10 := by
        rw [Finset.card_erase_of_mem histar]
        have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
        have : Ip.card ≤ 11 := by exact_mod_cast hIp_card_le
        exact_mod_cast (by omega : Ip.card - 1 ≤ 10)
      have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
      have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
        (by norm_num : (1 : ℝ) ≤ 10) (le_of_lt hP_small) hP_le1 (by linarith)
      have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
      dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
    have hbt_lam : (1 - lam) + lam * (1 + 6 * yv + 27 * yv ^ 2) ≤ qhat kstar / yv := by
      have h1 := qtM_ge_bt_t3 hm11 hm12 hyv_pos hyv_hi
      have h2 : qhat kstar / yv = (1 - lam) + lam * (qtM (d + 1) yv / yv) := by
        have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
      rw [h2]; nlinarith only [hlam0, h1]
    let L0 : ℝ := (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 151 / 1000) / (1 - 2 * (151 / 1000) - 2 * (P - 151 / 1000) / 10))
    let L1 : ℝ := (1 + 6 * yv + 27 * yv ^ 2) * L0
    let c0 : ℝ := 2 * (1 - P) + (3 / 2 : ℝ) * P ^ 2 / 11 + (3 / 2 : ℝ) * yv ^ 2
    let c1 : ℝ := 2 * (1 - P) + 12 * yv ^ 2
    let f1_0 : ℝ := L0 - (Cm - c0)
    let f1_1 : ℝ := L1 - (Cm - c1)
    have hbase_nn : 0 ≤ L0 := by
      dsimp only [L0]
      have hd : 0 < 1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10 := by linarith
      have h1 : 0 ≤ 1 - 2 * (151 / 1000 : ℝ) - 2 * yv := by linarith
      have h2 : 0 ≤ 2 * (P - 151 / 1000) / (1 - 2 * (151 / 1000) - 2 * (P - 151 / 1000) / 10) := div_nonneg (by linarith) (le_of_lt hd)
      exact mul_nonneg h1 (by linarith)
    have hbt_pos : 0 ≤ (1 - lam) + lam * (1 + 6 * yv + 27 * yv ^ 2) := by
      have : 0 ≤ 1 + 6 * yv + 27 * yv ^ 2 := by positivity
      nlinarith only [hlam0, hlam1, this]
    have hmain_ineq : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hL : ((1 - lam) + lam * (1 + 6 * yv + 27 * yv ^ 2)) * L0 ≤
          (qhat kstar / yv) * ((1 - 2 * p istar - 2 * yv) *
            (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k))) :=
        le_trans (mul_le_mul_of_nonneg_right hbt_lam hbase_nn) (mul_le_mul_of_nonneg_left hbase_ge (le_trans hbt_pos hbt_lam))
      have hrew : (1 - lam) * f1_0 + lam * f1_1 = ((1 - lam) + lam * (1 + 6 * yv + 27 * yv ^ 2)) * L0 -
          ((1 - lam) * (Cm - c0) + lam * (Cm - c1)) := by dsimp only [f1_0, f1_1, L1]; ring
      dsimp only [L0, yv, c0, c1] at hL hrew; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_le, hL, hrew]
    by_cases hP_cut : P ≤ 849 / 1000
    ·
      have hDF_pos : (0 : ℝ) < 1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10 := by linarith
      have hDF_ne : (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) ≠ 0 := ne_of_gt hDF_pos
      have hf11_hi : 0 < L1 - (11 / 5 - c1) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_R1_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hL0_m : L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) =
            (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) + 2 * (P - 151 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hid : (L1 - (11 / 5 - c1)) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (2*P^2/5 - 486*P*yv^3/5 + 24807*P*yv^2/2500 + 4923*P*yv/1250 - 4*P/25 - 57537*yv^3/2500 + 29140413*yv^2/2500000 + 1165657*yv/1250000 + 379619/2500000 : ℝ) := by
          calc (L1 - (11 / 5 - c1)) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = (1 + 6 * yv + 27 * yv ^ 2) * (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                (11 / 5 - c1) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (2*P^2/5 - 486*P*yv^3/5 + 24807*P*yv^2/2500 + 4923*P*yv/1250 - 4*P/25 - 57537*yv^3/2500 + 29140413*yv^2/2500000 + 1165657*yv/1250000 + 379619/2500000 : ℝ) := by rw [hL0_m]; dsimp only [c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hf11 : 0 < f1_1 := by dsimp only [f1_1]; linarith only [hf11_hi, hCm_hi]
      have hL0_m : L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) =
          (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) + 2 * (P - 151 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hcomb_lo : 0 < (33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1)) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_lo_R1_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1))) *
            (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*yv^3/25 + 34773*P*yv^2/6250 - 14481*P*yv/6250 - 19*P/50 - 172611*yv^3/12500 + 52585557*yv^2/6250000 - 3428779*yv/6250000 + 14130661/25000000 : ℝ) := by
          calc ((33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1))) *
                (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = ((33 / 10 - 2) + (2 - 7 / 5) * (1 + 6 * yv + 27 * yv ^ 2)) *
                  (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                ((33 / 10 - 2) * (2 - c0) + (2 - 7 / 5) * (2 - c1)) *
                  (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*yv^3/25 + 34773*P*yv^2/6250 - 14481*P*yv/6250 - 19*P/50 - 172611*yv^3/12500 + 52585557*yv^2/6250000 - 3428779*yv/6250000 + 14130661/25000000 : ℝ) := by rw [hL0_m]; dsimp only [c0, c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hcomb_hi : 0 < (33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1)) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_R1_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1))) *
            (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (-3*P^3/100 + 86923*P^2/100000 - 1944*P*yv^3/25 + 95103*P*yv^2/12500 - 2529*P*yv/3125 - 38*P/125 - 57537*yv^3/3125 + 131580777*yv^2/12500000 - 598811*yv/3125000 + 7212761/25000000 : ℝ) := by
          calc ((33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1))) *
                (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = ((33 / 10 - 11 / 5) + (11 / 5 - 7 / 5) * (1 + 6 * yv + 27 * yv ^ 2)) *
                  (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                ((33 / 10 - 11 / 5) * (11 / 5 - c0) + (11 / 5 - 7 / 5) * (11 / 5 - c1)) *
                  (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (-3*P^3/100 + 86923*P^2/100000 - 1944*P*yv^3/25 + 95103*P*yv^2/12500 - 2529*P*yv/3125 - 38*P/125 - 57537*yv^3/3125 + 131580777*yv^2/12500000 - 598811*yv/3125000 + 7212761/25000000 : ℝ) := by rw [hL0_m]; dsimp only [c0, c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hcomb := lemma8_comb_linear_Cm hCm_lo hCm_hi (by norm_num) hcomb_lo hcomb_hi
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by linarith) (by rw [← hPhi_lin]; exact hPhi_ge) hf11 hcomb
      linarith only [hpos, hmain_ineq]
    · push_neg at hP_cut
      have hDF_pos : (0 : ℝ) < 1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10 := by linarith
      have hDF_ne : (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) ≠ 0 := ne_of_gt hDF_pos
      have hf11_hi : 0 < L1 - (11 / 5 - c1) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_R2_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hL0_m : L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) =
            (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) + 2 * (P - 151 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hid : (L1 - (11 / 5 - c1)) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (2*P^2/5 - 486*P*yv^3/5 + 24807*P*yv^2/2500 + 4923*P*yv/1250 - 4*P/25 - 57537*yv^3/2500 + 29140413*yv^2/2500000 + 1165657*yv/1250000 + 379619/2500000 : ℝ) := by
          calc (L1 - (11 / 5 - c1)) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = (1 + 6 * yv + 27 * yv ^ 2) * (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                (11 / 5 - c1) * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (2*P^2/5 - 486*P*yv^3/5 + 24807*P*yv^2/2500 + 4923*P*yv/1250 - 4*P/25 - 57537*yv^3/2500 + 29140413*yv^2/2500000 + 1165657*yv/1250000 + 379619/2500000 : ℝ) := by rw [hL0_m]; dsimp only [c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hf11 : 0 < f1_1 := by dsimp only [f1_1]; linarith only [hf11_hi, hCm_hi]
      have hL0_m : L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) =
          (1 - 2 * (151 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) + 2 * (P - 151 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hcomb_lo : 0 < (33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1)) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_lo_R2_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1))) *
            (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*yv^3/25 + 34773*P*yv^2/6250 - 14481*P*yv/6250 - 19*P/50 - 172611*yv^3/12500 + 52585557*yv^2/6250000 - 3428779*yv/6250000 + 14130661/25000000 : ℝ) := by
          calc ((33 / 10 - 2) * (L0 - (2 - c0)) + (2 - 7 / 5) * (L1 - (2 - c1))) *
                (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = ((33 / 10 - 2) + (2 - 7 / 5) * (1 + 6 * yv + 27 * yv ^ 2)) *
                  (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                ((33 / 10 - 2) * (2 - c0) + (2 - 7 / 5) * (2 - c1)) *
                  (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*yv^3/25 + 34773*P*yv^2/6250 - 14481*P*yv/6250 - 19*P/50 - 172611*yv^3/12500 + 52585557*yv^2/6250000 - 3428779*yv/6250000 + 14130661/25000000 : ℝ) := by rw [hL0_m]; dsimp only [c0, c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hcomb_hi : 0 < (33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1)) := by
        have hc := PS1D_Wave3B_Certs.cert_t3_R2_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1))) *
            (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) = (-3*P^3/100 + 86923*P^2/100000 - 1944*P*yv^3/25 + 95103*P*yv^2/12500 - 2529*P*yv/3125 - 38*P/125 - 57537*yv^3/3125 + 131580777*yv^2/12500000 - 598811*yv/3125000 + 7212761/25000000 : ℝ) := by
          calc ((33 / 10 - 11 / 5) * (L0 - (11 / 5 - c0)) + (11 / 5 - 7 / 5) * (L1 - (11 / 5 - c1))) *
                (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)
              = ((33 / 10 - 11 / 5) + (11 / 5 - 7 / 5) * (1 + 6 * yv + 27 * yv ^ 2)) *
                  (L0 * (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10)) -
                ((33 / 10 - 11 / 5) * (11 / 5 - c0) + (11 / 5 - 7 / 5) * (11 / 5 - c1)) *
                  (1 - 2 * (151 / 1000 : ℝ) - 2 * (P - 151 / 1000) / 10) := by dsimp only [L1]; ring
            _ = (-3*P^3/100 + 86923*P^2/100000 - 1944*P*yv^3/25 + 95103*P*yv^2/12500 - 2529*P*yv/3125 - 38*P/125 - 57537*yv^3/3125 + 131580777*yv^2/12500000 - 598811*yv/3125000 + 7212761/25000000 : ℝ) := by rw [hL0_m]; dsimp only [c0, c1]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt hDF_pos)
      have hcomb := lemma8_comb_linear_Cm hCm_lo hCm_hi (by norm_num) hcomb_lo hcomb_hi
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by linarith) (by rw [← hPhi_lin]; exact hPhi_ge) hf11 hcomb
      linarith only [hpos, hmain_ineq]
  intro i j hpi hpj _
  linarith [hg_nn i hpi, hg_nn j hpj]


end MathStudio.PS1D_ColumnN3_Exact
