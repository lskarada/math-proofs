import MathStudio.Solutions.PS1D_Part6b

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km2_lam
    (p qhat : Fin 8 → ℝ) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (hq_def : ∀ i, qhat i = (1 - lam) * p i + lam * qtM 8 (p i))
    (Im Ip : Finset (Fin 8)) (hdisj : Disjoint Ip Im)
    (hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1)
    (hIp_card6 : Ip.card = 6) (hIm_card2 : Im.card = 2)
    (kstar : Fin 8) (hkstar : kstar ∈ Im)
    (hPlo : (839 / 1000 : ℝ) ≤ ∑ i ∈ Ip, p i) (hPhi : ∑ i ∈ Ip, p i ≤ 966 / 1000)
    (hyv_pos : 0 < p kstar) (hyv_lo : (1 - ∑ i ∈ Ip, p i) / 2 ≤ p kstar)
    (hyv_hi : p kstar ≤ 1 / 8) (hyv_le_1P : p kstar ≤ 1 - ∑ i ∈ Ip, p i)
    (hR1 : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) =
      4 - 2 * (∑ k ∈ Im, qhat k) -
      (1 - lam) * (∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i)) -
      lam * (∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))))
    (hlt_base : (qhat kstar / p kstar) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * p kstar) *
        (1 + 2 * (∑ i ∈ Ip, p i - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (∑ i ∈ Ip, p i - 161 / 1000) / 5))) <
      (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k)) : False := by
  let P := ∑ i ∈ Ip, p i
  let yv := p kstar
  have hPlo' : (839 / 1000 : ℝ) ≤ P := hPlo
  have hPhi' : P ≤ 966 / 1000 := hPhi
  have hyv_pos' : 0 < yv := hyv_pos
  have hyv_lo' : (1 - P) / 2 ≤ yv := hyv_lo
  have hyv_hi' : yv ≤ 1 / 8 := hyv_hi
  have hyv_le_1P' : yv ≤ 1 - P := hyv_le_1P
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  have hqt_eq : qtM 8 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
  have hbt_eq : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
    have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; rw [hq_def kstar, hqt_eq]; dsimp only [yv]; rw [lemma8_qhat_div hpk_ne, lemma8_lo_bt hpk_ne]
  have hqsub_eq : qtM 8 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by
    rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))
  have hL_lt_raw : ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 < (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) := by
    rw [← hbt_eq]; exact hlt_base
  have hrem_ne : (Im.erase kstar).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have : (Im.erase kstar).card = 0 := by rw [he]; simp
    rw [Finset.card_erase_of_mem hkstar, hIm_card2] at this; omega
  have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 1 := by
    rw [Finset.card_erase_of_mem hkstar, hIm_card2]; norm_num
  have hdQm_ge' : 6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
    have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
    have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
    rw [hSm, div_one] at h1; dsimp only [yv] at hqsub_eq ⊢; linarith
  have hphi0_ge : 6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2) ≤
      ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
    have hIp_ne : Ip.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := sum_phi0_ge_exact p hp hp_lt Ip hIp_ne (by rw [hIp_card6]; norm_num : (Ip.card : ℝ) ≤ 6)
    have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos']
    have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
    have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
      have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
    rw [hSrem, div_one] at h3
    have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
    have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
        ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
    norm_num at h1; linarith
  have hphi1_ge : (2 / 21 : ℝ) * (8 * P - 6) ^ 2 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
    have hIp_ne : Ip.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne (k_hi := 6) (by rw [hIp_card6]; norm_num) (by linarith)
    have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
        ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
    linarith
  let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
      have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
    have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
    have h2 := mul_le_mul_of_nonneg_left hphi1_ge hlam0
    have h3 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
    have hrew : (1 - lam) * f1_0 + lam * f1_1 =
        ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
        ((1 - lam) * (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2))) +
         lam * (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) := by
      dsimp only [f1_0, f1_1]; ring
    linarith only [hL_lt_raw, hR1, hQm_eq, h1, h2, h3, hrew]
  by_cases hP_0 : P ≤ (857 / 1000 : ℝ)
  ·
    by_cases hyv_m : yv ≤ (5/16 - P/4 : ℝ)
    ·
      have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P :=
        qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a034 hx0 hx1)
      have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
          lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
        have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
          have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
            (1 - lam) * (2 * P - 1) + lam * (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
          have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
          linarith only [hQp_eq, hQm_eq, h1, h2]
        have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
            lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (2 * P - 1) + lam * (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
        linarith only [hL_lt_raw, hR2_le, hrew]
      exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_839_857_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
    · push_neg at hyv_m
      have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P :=
        qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a034 hx0 hx1)
      have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
          lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
        have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
          have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
            (1 - lam) * (2 * P - 1) + lam * (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
          have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
          linarith only [hQp_eq, hQm_eq, h1, h2]
        have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
            lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (2 * P - 1) + lam * (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
        linarith only [hL_lt_raw, hR2_le, hrew]
      exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_839_857_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
  · push_neg at hP_0
    by_cases hP_1 : P ≤ (7 / 8 : ℝ)
    ·
      by_cases hyv_m : yv ≤ (5/16 - P/4 : ℝ)
      ·
        have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P :=
          qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a052 hx0 hx1)
        have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
            lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
          have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
            have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
            have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
          have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
              (1 - lam) * (2 * P - 1) + lam * (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
            have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
            linarith only [hQp_eq, hQm_eq, h1, h2]
          have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
              lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (2 * P - 1) + lam * (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
          linarith only [hL_lt_raw, hR2_le, hrew]
        exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_857_875_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
      · push_neg at hyv_m
        have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P :=
          qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a052 hx0 hx1)
        have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
            lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
          have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
            have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
            have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
          have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
              (1 - lam) * (2 * P - 1) + lam * (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
            have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
            linarith only [hQp_eq, hQm_eq, h1, h2]
          have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
              lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (2 * P - 1) + lam * (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
          linarith only [hL_lt_raw, hR2_le, hrew]
        exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_857_875_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
    · push_neg at hP_1
      by_cases hP_2 : P ≤ (883 / 1000 : ℝ)
      ·
        by_cases hyv_m : yv ≤ (3/4 - 3*P/4 : ℝ)
        ·
          have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P :=
            qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a070 hx0 hx1)
          have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
              lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
            have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
              have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
              have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
            have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                (1 - lam) * (2 * P - 1) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
              have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
              have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
              linarith only [hQp_eq, hQm_eq, h1, h2]
            have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (2 * P - 1) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
            linarith only [hL_lt_raw, hR2_le, hrew]
          exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_875_883_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
        · push_neg at hyv_m
          have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P :=
            qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a070 hx0 hx1)
          have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
              lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
            have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
              have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
              have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
            have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                (1 - lam) * (2 * P - 1) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
              have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
              have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
              linarith only [hQp_eq, hQm_eq, h1, h2]
            have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (2 * P - 1) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
            linarith only [hL_lt_raw, hR2_le, hrew]
          exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_875_883_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
      · push_neg at hP_2
        by_cases hP_3 : P ≤ (891 / 1000 : ℝ)
        ·
          by_cases hyv_m : yv ≤ (3/4 - 3*P/4 : ℝ)
          ·
            have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P :=
              qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a078 hx0 hx1)
            have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
              have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
              have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                  (1 - lam) * (2 * P - 1) + lam * (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                linarith only [hQp_eq, hQm_eq, h1, h2]
              have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                  lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                  ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                  ((1 - lam) * (2 * P - 1) + lam * (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
              linarith only [hL_lt_raw, hR2_le, hrew]
            exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_883_891_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
          · push_neg at hyv_m
            have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P :=
              qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a078 hx0 hx1)
            have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
              have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
              have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                  (1 - lam) * (2 * P - 1) + lam * (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                linarith only [hQp_eq, hQm_eq, h1, h2]
              have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                  lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                  ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                  ((1 - lam) * (2 * P - 1) + lam * (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
              linarith only [hL_lt_raw, hR2_le, hrew]
            exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_883_891_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
        · push_neg at hP_3
          by_cases hP_4 : P ≤ (449 / 500 : ℝ)
          ·
            by_cases hyv_m : yv ≤ (3/4 - 3*P/4 : ℝ)
            ·
              have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P :=
                qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a086 hx0 hx1)
              have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                  lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                  have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                  have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                    (1 - lam) * (2 * P - 1) + lam * (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                  have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                  have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                  linarith only [hQp_eq, hQm_eq, h1, h2]
                have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                    lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                    ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                    ((1 - lam) * (2 * P - 1) + lam * (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                linarith only [hL_lt_raw, hR2_le, hrew]
              exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_891_898_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
            · push_neg at hyv_m
              have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P :=
                qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a086 hx0 hx1)
              have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                  lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                  have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                  have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                    (1 - lam) * (2 * P - 1) + lam * (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                  have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                  have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                  linarith only [hQp_eq, hQm_eq, h1, h2]
                have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                    lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                    ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                    ((1 - lam) * (2 * P - 1) + lam * (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                linarith only [hL_lt_raw, hR2_le, hrew]
              exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_891_898_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
          · push_neg at hP_4
            by_cases hP_5 : P ≤ (181 / 200 : ℝ)
            ·
              by_cases hyv_m : yv ≤ (3/4 - 3*P/4 : ℝ)
              ·
                have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P :=
                  qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a093 hx0 hx1)
                have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                    lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                  have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                    have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                    have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                  have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                      (1 - lam) * (2 * P - 1) + lam * (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                    have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                    have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                    linarith only [hQp_eq, hQm_eq, h1, h2]
                  have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                      lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                      ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                      ((1 - lam) * (2 * P - 1) + lam * (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                  linarith only [hL_lt_raw, hR2_le, hrew]
                exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_898_905_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
              · push_neg at hyv_m
                have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P :=
                  qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a093 hx0 hx1)
                have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                    lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                  have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                    have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                    have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                  have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                      (1 - lam) * (2 * P - 1) + lam * (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                    have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                    have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                    linarith only [hQp_eq, hQm_eq, h1, h2]
                  have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                      lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                      ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                      ((1 - lam) * (2 * P - 1) + lam * (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                  linarith only [hL_lt_raw, hR2_le, hrew]
                exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_898_905_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
            · push_neg at hP_5
              by_cases hP_6 : P ≤ (93 / 100 : ℝ)
              ·
                by_cases hyv_m : yv ≤ (3/4 - 3*P/4 : ℝ)
                ·
                  have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P :=
                    qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a100 hx0 hx1)
                  have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                      lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                    have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                      have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                      have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                    have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                        (1 - lam) * (2 * P - 1) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                      have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                      have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                      linarith only [hQp_eq, hQm_eq, h1, h2]
                    have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                        lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                        ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                        ((1 - lam) * (2 * P - 1) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                    linarith only [hL_lt_raw, hR2_le, hrew]
                  exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_905_930_a hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
                · push_neg at hyv_m
                  have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P :=
                    qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a100 hx0 hx1)
                  have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                      lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                    have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                      have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                      have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                    have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                        (1 - lam) * (2 * P - 1) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                      have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                      have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                      linarith only [hQp_eq, hQm_eq, h1, h2]
                    have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                        lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                        ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                        ((1 - lam) * (2 * P - 1) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                    linarith only [hL_lt_raw, hR2_le, hrew]
                  exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_905_930_b hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt
              · push_neg at hP_6
                have hq1p : ∑ i ∈ Ip, qtM 8 (p i) ≤ 6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P :=
                  qt8_tan_sum_le p hp hp_hi Ip hIp_card6 (by linarith) (fun x hx0 hx1 => qt8_tan_a125 hx0 hx1)
                have hf2_lt : (1 - lam) * (L0 - (2 * P - 1)) +
                    lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0 := by
                  have hQp_eq : ∑ i ∈ Ip, qhat i = (1 - lam) * P + lam * ∑ i ∈ Ip, qtM 8 (p i) := by
                    have h1 : ∀ i ∈ Ip, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
                    have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by rw [hq_def k]; ring
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
                  have hR2_le : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
                      (1 - lam) * (2 * P - 1) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2)) := by
                    have h1 := mul_le_mul_of_nonneg_left hq1p hlam0
                    have h2 := mul_le_mul_of_nonneg_left hdQm_ge' hlam0
                    linarith only [hQp_eq, hQm_eq, h1, h2]
                  have hrew : (1 - lam) * (L0 - (2 * P - 1)) +
                      lam * ((1 / (1 - 6 * yv)) * L0 - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) =
                      ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                      ((1 - lam) * (2 * P - 1) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) := by ring
                  linarith only [hL_lt_raw, hR2_le, hrew]
                exact PS1D_Wave3B_Dispatch.lemma8_cell_d7_km2_lam_930_966 hlam0 hlam1 (by linarith) (by linarith) (by linarith) (by linarith) hf1_lt hf2_lt


end MathStudio.PS1D_ColumnN3_Exact
