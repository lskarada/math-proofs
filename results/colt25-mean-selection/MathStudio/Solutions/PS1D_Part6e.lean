import MathStudio.Solutions.PS1D_Part6d

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km4_comb {lam P yv qhat_k A B phi1_tot : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P))
    (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (89 / 250 : ℝ) ≤ P) (hPhi : P ≤ (161 / 250 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 4 ≤ yv) (hyv_hi : yv ≤ 161 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 8 yv)
    (hphi1_nn : 0 ≤ phi1_tot)
    (hphi1_fn : (4 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 4) ^ 2 / 4 ≤ phi1_tot)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 3))) <
      (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
      lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - phi1_tot)) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3 := by linarith
  have hDF_ne : (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 3))
  by_cases hP_0 : P ≤ (1 / 2 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 8 yv = qMinM 8 yv := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 8 yv / yv = qMinM 8 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 8 yv - yv = qMinM 8 yv - yv := by rw [hqt_eq]
    have hphi_sl : phiVal yv (qtM 8 yv) / yv = 16 - (3 / 2 : ℝ) / yv := by
      rw [hqt_eq]; unfold phiVal
      have h49 : 4 - 9 * yv ≠ 0 := by linarith
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne; push_cast at hqm
      rw [div_eq_iff (ne_of_gt hyv_pos), div_eq_iff h49]
      have h1 : 3 * (1 - yv) * qMinM 8 yv = 3 * (qMinM 8 yv * (1 - yv)) := by ring
      rw [h1, hqm, sub_mul, div_mul_cancel₀ _ (ne_of_gt hyv_pos)]; ring
    have hphi1_lb : (0 : ℝ) ≤ phi1_tot := hphi1_nn
    have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
    let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
    let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - (0 : ℝ))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
          ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
           lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - (0 : ℝ))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      have hlam_phi1 : lam * (0 : ℝ) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
    have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) =
        (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) + 2 * (P - 161 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
      calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km4_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv)) = (8*P^3*yv^2/3 - 8*P^3*yv/3 + 16*P^2*yv^3/3 - 5678*P^2*yv^2/375 + 1226*P^2*yv/125 + 8*P*yv^4/3 + 22048*P*yv^3/125 - 15407*P*yv^2/125 + 16399*P*yv/750 - 226*P/125 - 1178*yv^4/375 - 7469*yv^3/375 - 101009*yv^2/12500 + 2487971*yv/300000 - 15707/25000 : ℝ) := by
        calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv))
            = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
              ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_1]; ring
          _ = (8*P^3*yv^2/3 - 8*P^3*yv/3 + 16*P^2*yv^3/3 - 5678*P^2*yv^2/375 + 1226*P^2*yv/125 + 8*P*yv^4/3 + 22048*P*yv^3/125 - 15407*P*yv^2/125 + 16399*P*yv/750 - 226*P/125 - 1178*yv^4/375 - 7469*yv^3/375 - 101009*yv^2/12500 + 2487971*yv/300000 - 15707/25000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km4_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv)) = (-217*P^4*yv^2/40 + 63*P^4*yv/10 - 7*P^4/8 - 31*P^3*yv^3/5 + 2767439*P^3*yv^2/60000 - 336223*P^3*yv/7500 + 19623*P^3/4000 - 62*P^2*yv^4/5 + 187277*P^2*yv^3/7500 - 27637*P^2*yv^2/375 + 1316743*P^2*yv/20000 - 3767*P^2/800 + 140777*P*yv^4/3750 + 263931*P*yv^3/625 - 158313949*P*yv^2/500000 + 22249333*P*yv/375000 - 531859*P/100000 - 50654*yv^4/1875 - 37639*yv^3/3750 - 564243*yv^2/15625 + 9351229*yv/750000 - 168869/500000 : ℝ) := by
        have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
        calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv))
            = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
              (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                  (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
                (4 - 7 / 5) *
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
          _ = (-217*P^4*yv^2/40 + 63*P^4*yv/10 - 7*P^4/8 - 31*P^3*yv^3/5 + 2767439*P^3*yv^2/60000 - 336223*P^3*yv/7500 + 19623*P^3/4000 - 62*P^2*yv^4/5 + 187277*P^2*yv^3/7500 - 27637*P^2*yv^2/375 + 1316743*P^2*yv/20000 - 3767*P^2/800 + 140777*P*yv^4/3750 + 263931*P*yv^3/625 - 158313949*P*yv^2/500000 + 22249333*P*yv/375000 - 531859*P/100000 - 50654*yv^4/1875 - 37639*yv^3/3750 - 564243*yv^2/15625 + 9351229*yv/750000 - 168869/500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hyv_cut : yv ≤ 1 / 8
    ·
      have hDbt_pos : 0 < 1 - 6 * yv := by linarith
      have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 8 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
      have hbt_eq : qtM 8 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
      have hqsub_eq : qtM 8 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
      have hphi_sl : phiVal yv (qtM 8 yv) / yv = 1 / (1 - 6 * yv) := by
        rw [hqt_eq]; unfold phiVal
        have h49 : 4 - 9 * yv ≠ 0 := by linarith
        apply eq_div_of_mul_eq hDbt_ne
        rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hyv_pos), one_mul, div_mul_eq_mul_div, div_eq_iff h49]
        have h1 : (yv + 3 * (1 - yv) * (yv / (1 - 6 * yv))) * (1 - 6 * yv) = yv * (1 - 6 * yv) + 3 * (1 - yv) * yv := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDbt_ne]
        linarith only [h1, show yv * (1 - 6 * yv) + 3 * (1 - yv) * yv = 1 * yv * (4 - 9 * yv) by ring]
      have hphi1_lb : (8 * P - 4) ^ 2 / (2 * 4) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (4 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 4) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
             lam * (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 4) ^ 2 / (2 * 4)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km4_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * (1 - 6 * yv)) = (48*P^3*yv - 8*P^3 + 32*P^2*yv^2 - 50204*P^2*yv/375 + 2678*P^2/125 + 16*P*yv^3 - 30136*P*yv^2/375 + 41162*P*yv/375 - 5962*P/375 - 2356*yv^3/125 + 18848*yv^2/375 - 19543*yv/750 + 518321/150000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_1]; ring
            _ = (48*P^3*yv - 8*P^3 + 32*P^2*yv^2 - 50204*P^2*yv/375 + 2678*P^2/125 + 16*P*yv^3 - 30136*P*yv^2/375 + 41162*P*yv/375 - 5962*P/375 - 2356*yv^3/125 + 18848*yv^2/375 - 19543*yv/750 + 518321/150000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km4_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * (1 - 6 * yv) ^ 2) = (-1407*P^4*yv^2/10 + 217*P^4*yv/5 - 133*P^4/40 - 804*P^3*yv^3/5 + 164723*P^3*yv^2/5000 + 53437*P^3*yv/2500 - 74663*P^3/20000 - 1608*P^2*yv^4/5 - 373111*P^2*yv^3/625 + 1081552*P^2*yv^2/625 - 8110939*P^2*yv/15000 + 90129*P^2/2000 + 200778*P*yv^4/625 + 552736*P*yv^3/625 - 740717837*P*yv^2/375000 + 107359097*P*yv/187500 - 67356803*P/1500000 + 42408*yv^4/625 - 325366*yv^3/625 + 5483941*yv^2/9375 - 28650107*yv/187500 + 4340929/375000 : ℝ) := by
          calc ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * (1 - 6 * yv) ^ 2)
              = ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) * (1 - 6 * yv) +
                  (4 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - 6 * yv)) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
                ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) * (1 - 6 * yv) +
                  (4 - 7 / 5) * (1 - 6 * yv) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
            _ = (-1407*P^4*yv^2/10 + 217*P^4*yv/5 - 133*P^4/40 - 804*P^3*yv^3/5 + 164723*P^3*yv^2/5000 + 53437*P^3*yv/2500 - 74663*P^3/20000 - 1608*P^2*yv^4/5 - 373111*P^2*yv^3/625 + 1081552*P^2*yv^2/625 - 8110939*P^2*yv/15000 + 90129*P^2/2000 + 200778*P*yv^4/625 + 552736*P*yv^3/625 - 740717837*P*yv^2/375000 + 107359097*P*yv/187500 - 67356803*P/1500000 + 42408*yv^4/625 - 325366*yv^3/625 + 5483941*yv^2/9375 - 28650107*yv/187500 + 4340929/375000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos (sq_pos_of_pos hDbt_pos)))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]
    · push_neg at hyv_cut
      have h1y_pos : 0 < 1 - yv := by linarith
      have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
      have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
      have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 8 yv = qMinM 8 yv := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
      have hbt_eq : qtM 8 yv / yv = qMinM 8 yv / yv := by rw [hqt_eq]
      have hqsub_eq : qtM 8 yv - yv = qMinM 8 yv - yv := by rw [hqt_eq]
      have hphi_sl : phiVal yv (qtM 8 yv) / yv = 16 - (3 / 2 : ℝ) / yv := by
        rw [hqt_eq]; unfold phiVal
        have h49 : 4 - 9 * yv ≠ 0 := by linarith
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne; push_cast at hqm
        rw [div_eq_iff (ne_of_gt hyv_pos), div_eq_iff h49]
        have h1 : 3 * (1 - yv) * qMinM 8 yv = 3 * (qMinM 8 yv * (1 - yv)) := by ring
        rw [h1, hqm, sub_mul, div_mul_cancel₀ _ (ne_of_gt hyv_pos)]; ring
      have hphi1_lb : (8 * P - 4) ^ 2 / (2 * 4) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (4 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 4) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
      let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
             lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 4) ^ 2 / (2 * 4)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
        calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km4_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv)) = (8*P^3*yv^2 - 8*P^3*yv + 16*P^2*yv^3/3 - 10034*P^2*yv^2/375 + 2678*P^2*yv/125 + 8*P*yv^4/3 + 22048*P*yv^3/125 - 2891*P*yv^2/25 + 10687*P*yv/750 - 226*P/125 - 1178*yv^4/375 - 7469*yv^3/375 - 361927*yv^2/37500 + 2959171*yv/300000 - 15707/25000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv))
              = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_1]; ring
            _ = (8*P^3*yv^2 - 8*P^3*yv + 16*P^2*yv^3/3 - 10034*P^2*yv^2/375 + 2678*P^2*yv/125 + 8*P*yv^4/3 + 22048*P*yv^3/125 - 2891*P*yv^2/25 + 10687*P*yv/750 - 226*P/125 - 1178*yv^4/375 - 7469*yv^3/375 - 361927*yv^2/37500 + 2959171*yv/300000 - 15707/25000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km4_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv)) = (-217*P^4*yv^2/40 + 63*P^4*yv/10 - 7*P^4/8 - 31*P^3*yv^3/5 + 1199813*P^3*yv^2/20000 - 146741*P^3*yv/2500 + 19623*P^3/4000 - 62*P^2*yv^4/5 + 187277*P^2*yv^3/7500 - 194813*P^2*yv^2/1875 + 76831*P^2*yv/800 - 3767*P^2/800 + 140777*P*yv^4/3750 + 263931*P*yv^3/625 - 148413149*P*yv^2/500000 + 14823733*P*yv/375000 - 531859*P/100000 - 50654*yv^4/1875 - 37639*yv^3/3750 - 1884154*yv^2/46875 + 12414029*yv/750000 - 168869/500000 : ℝ) := by
          have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
          calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) * ((1 - yv) * yv))
              = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                  (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3)) -
                (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
                  (4 - 7 / 5) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3) - ((8 * P - 4) ^ 2 / (2 * 4))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
            _ = (-217*P^4*yv^2/40 + 63*P^4*yv/10 - 7*P^4/8 - 31*P^3*yv^3/5 + 1199813*P^3*yv^2/20000 - 146741*P^3*yv/2500 + 19623*P^3/4000 - 62*P^2*yv^4/5 + 187277*P^2*yv^3/7500 - 194813*P^2*yv^2/1875 + 76831*P^2*yv/800 - 3767*P^2/800 + 140777*P*yv^4/3750 + 263931*P*yv^3/625 - 148413149*P*yv^2/500000 + 14823733*P*yv/375000 - 531859*P/100000 - 50654*yv^4/1875 - 37639*yv^3/3750 - 1884154*yv^2/46875 + 12414029*yv/750000 - 168869/500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]



set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km3_comb {lam P yv qhat_k A B phi1_tot : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P))
    (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (517 / 1000 : ℝ) ≤ P) (hPhi : P ≤ (161 / 200 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 3 ≤ yv) (hyv_hi : yv ≤ 161 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 8 yv)
    (hphi1_nn : 0 ≤ phi1_tot)
    (hphi1_fn : (5 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 5) ^ 2 / 5 ≤ phi1_tot)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 4))) <
      (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
      lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - phi1_tot)) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4 := by linarith
  have hDF_ne : (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 4))
  by_cases hP_0 : P ≤ (5 / 8 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 8 yv = qMinM 8 yv := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 8 yv / yv = qMinM 8 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 8 yv - yv = qMinM 8 yv - yv := by rw [hqt_eq]
    have hphi_sl : phiVal yv (qtM 8 yv) / yv = 16 - (3 / 2 : ℝ) / yv := by
      rw [hqt_eq]; unfold phiVal
      have h49 : 4 - 9 * yv ≠ 0 := by linarith
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne; push_cast at hqm
      rw [div_eq_iff (ne_of_gt hyv_pos), div_eq_iff h49]
      have h1 : 3 * (1 - yv) * qMinM 8 yv = 3 * (qMinM 8 yv * (1 - yv)) := by ring
      rw [h1, hqm, sub_mul, div_mul_cancel₀ _ (ne_of_gt hyv_pos)]; ring
    have hphi1_lb : (0 : ℝ) ≤ phi1_tot := hphi1_nn
    have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
    let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
    let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - (0 : ℝ))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
          ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
           lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - (0 : ℝ))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      have hlam_phi1 : lam * (0 : ℝ) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
    have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) =
        (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) + 2 * (P - 161 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
      calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km3_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv)) = (3*P^3*yv^2 - 3*P^3*yv + 6*P^2*yv^3 - 17551*P^2*yv^2/1000 + 11551*P^2*yv/1000 + 3*P*yv^4 + 86449*P*yv^3/500 - 24419*P*yv^2/200 + 42629*P*yv/2000 - 1017*P/500 - 4551*yv^4/1000 - 7871*yv^3/500 - 1429557*yv^2/125000 + 18585297*yv/2000000 - 295947/500000 : ℝ) := by
        calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv))
            = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
              ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_1]; ring
          _ = (3*P^3*yv^2 - 3*P^3*yv + 6*P^2*yv^3 - 17551*P^2*yv^2/1000 + 11551*P^2*yv/1000 + 3*P*yv^4 + 86449*P*yv^3/500 - 24419*P*yv^2/200 + 42629*P*yv/2000 - 1017*P/500 - 4551*yv^4/1000 - 7871*yv^3/500 - 1429557*yv^2/125000 + 18585297*yv/2000000 - 295947/500000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km3_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv)) = (-1953*P^4*yv^2/400 + 567*P^4*yv/100 - 63*P^4/80 - 279*P^3*yv^3/40 + 18352701*P^3*yv^2/400000 - 4351389*P^3*yv/100000 + 368571*P^3/80000 - 837*P^2*yv^4/80 + 1056243*P^2*yv^3/40000 - 3416339*P^2*yv^2/40000 + 5984293*P^2*yv/80000 - 427101*P^2/80000 + 2973729*P*yv^4/80000 + 16422511*P*yv^3/40000 - 3004110929*P*yv^2/10000000 + 237206737*P*yv/5000000 - 2373771*P/500000 - 323121*yv^4/10000 + 499139*yv^3/80000 - 516137121*yv^2/10000000 + 183726081*yv/10000000 - 2803287/5000000 : ℝ) := by
        have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
        calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv))
            = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
              (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                  (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
                (4 - 7 / 5) *
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
          _ = (-1953*P^4*yv^2/400 + 567*P^4*yv/100 - 63*P^4/80 - 279*P^3*yv^3/40 + 18352701*P^3*yv^2/400000 - 4351389*P^3*yv/100000 + 368571*P^3/80000 - 837*P^2*yv^4/80 + 1056243*P^2*yv^3/40000 - 3416339*P^2*yv^2/40000 + 5984293*P^2*yv/80000 - 427101*P^2/80000 + 2973729*P*yv^4/80000 + 16422511*P*yv^3/40000 - 3004110929*P*yv^2/10000000 + 237206737*P*yv/5000000 - 2373771*P/500000 - 323121*yv^4/10000 + 499139*yv^3/80000 - 516137121*yv^2/10000000 + 183726081*yv/10000000 - 2803287/5000000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hyv_cut : yv ≤ 1 / 8
    ·
      have hDbt_pos : 0 < 1 - 6 * yv := by linarith
      have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 8 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
      have hbt_eq : qtM 8 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
      have hqsub_eq : qtM 8 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
      have hphi_sl : phiVal yv (qtM 8 yv) / yv = 1 / (1 - 6 * yv) := by
        rw [hqt_eq]; unfold phiVal
        have h49 : 4 - 9 * yv ≠ 0 := by linarith
        apply eq_div_of_mul_eq hDbt_ne
        rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hyv_pos), one_mul, div_mul_eq_mul_div, div_eq_iff h49]
        have h1 : (yv + 3 * (1 - yv) * (yv / (1 - 6 * yv))) * (1 - 6 * yv) = yv * (1 - 6 * yv) + 3 * (1 - yv) * yv := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDbt_ne]
        linarith only [h1, show yv * (1 - 6 * yv) + 3 * (1 - yv) * yv = 1 * yv * (4 - 9 * yv) by ring]
      have hphi1_lb : (8 * P - 5) ^ 2 / (2 * 5) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (5 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 5) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
             lam * (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 5) ^ 2 / (2 * 5)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km3_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * (1 - 6 * yv)) = (186*P^3*yv/5 - 31*P^3/5 + 36*P^2*yv^2 - 321081*P^2*yv/2500 + 102027*P^2/5000 + 18*P*yv^3 - 24903*P*yv^2/250 + 32931*P*yv/250 - 473*P/25 - 13653*yv^3/500 + 13653*yv^2/200 - 79113*yv/2000 + 5226197/1000000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_1]; ring
            _ = (186*P^3*yv/5 - 31*P^3/5 + 36*P^2*yv^2 - 321081*P^2*yv/2500 + 102027*P^2/5000 + 18*P*yv^3 - 24903*P*yv^2/250 + 32931*P*yv/250 - 473*P/25 - 13653*yv^3/500 + 13653*yv^2/200 - 79113*yv/2000 + 5226197/1000000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km3_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * (1 - 6 * yv) ^ 2) = (-12663*P^4*yv^2/100 + 1953*P^4*yv/50 - 1197*P^4/400 - 1809*P^3*yv^3/10 + 16527771*P^3*yv^2/100000 - 1116951*P^3*yv/50000 - 12151*P^3/400000 - 5427*P^2*yv^4/20 - 6381747*P^2*yv^3/10000 + 9568899*P^2*yv^2/6250 - 94807971*P^2*yv/200000 + 3964209*P^2/100000 + 5856759*P*yv^4/20000 + 5508477*P*yv^3/5000 - 22093668711*P*yv^2/10000000 + 3177482091*P*yv/5000000 - 249355823*P/5000000 + 450549*yv^4/2500 - 15494067*yv^3/20000 + 798912657*yv^2/1000000 - 257168499*yv/1250000 + 77723231/5000000 : ℝ) := by
          calc ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * (1 - 6 * yv) ^ 2)
              = ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) * (1 - 6 * yv) +
                  (4 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - 6 * yv)) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
                ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * (1 - 6 * yv) +
                  (4 - 7 / 5) * (1 - 6 * yv) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
            _ = (-12663*P^4*yv^2/100 + 1953*P^4*yv/50 - 1197*P^4/400 - 1809*P^3*yv^3/10 + 16527771*P^3*yv^2/100000 - 1116951*P^3*yv/50000 - 12151*P^3/400000 - 5427*P^2*yv^4/20 - 6381747*P^2*yv^3/10000 + 9568899*P^2*yv^2/6250 - 94807971*P^2*yv/200000 + 3964209*P^2/100000 + 5856759*P*yv^4/20000 + 5508477*P*yv^3/5000 - 22093668711*P*yv^2/10000000 + 3177482091*P*yv/5000000 - 249355823*P/5000000 + 450549*yv^4/2500 - 15494067*yv^3/20000 + 798912657*yv^2/1000000 - 257168499*yv/1250000 + 77723231/5000000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos (sq_pos_of_pos hDbt_pos)))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]
    · push_neg at hyv_cut
      have h1y_pos : 0 < 1 - yv := by linarith
      have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
      have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
      have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 8 yv = qMinM 8 yv := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
      have hbt_eq : qtM 8 yv / yv = qMinM 8 yv / yv := by rw [hqt_eq]
      have hqsub_eq : qtM 8 yv - yv = qMinM 8 yv - yv := by rw [hqt_eq]
      have hphi_sl : phiVal yv (qtM 8 yv) / yv = 16 - (3 / 2 : ℝ) / yv := by
        rw [hqt_eq]; unfold phiVal
        have h49 : 4 - 9 * yv ≠ 0 := by linarith
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne; push_cast at hqm
        rw [div_eq_iff (ne_of_gt hyv_pos), div_eq_iff h49]
        have h1 : 3 * (1 - yv) * qMinM 8 yv = 3 * (qMinM 8 yv * (1 - yv)) := by ring
        rw [h1, hqm, sub_mul, div_mul_cancel₀ _ (ne_of_gt hyv_pos)]; ring
      have hphi1_lb : (8 * P - 5) ^ 2 / (2 * 5) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (5 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 5) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
      let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
             lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 5) ^ 2 / (2 * 5)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
        calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km3_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv)) = (31*P^3*yv^2/5 - 31*P^3*yv/5 + 6*P^2*yv^3 - 132027*P^2*yv^2/5000 + 102027*P^2*yv/5000 + 3*P*yv^4 + 86449*P*yv^3/500 - 114777*P*yv^2/1000 + 27993*P*yv/2000 - 1017*P/500 - 4551*yv^4/1000 - 7871*yv^3/500 - 6666353*yv^2/500000 + 22377797*yv/2000000 - 295947/500000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv))
              = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_1]; ring
            _ = (31*P^3*yv^2/5 - 31*P^3*yv/5 + 6*P^2*yv^3 - 132027*P^2*yv^2/5000 + 102027*P^2*yv/5000 + 3*P*yv^4 + 86449*P*yv^3/500 - 114777*P*yv^2/1000 + 27993*P*yv/2000 - 1017*P/500 - 4551*yv^4/1000 - 7871*yv^3/500 - 6666353*yv^2/500000 + 22377797*yv/2000000 - 295947/500000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km3_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv)) = (-1953*P^4*yv^2/400 + 567*P^4*yv/100 - 63*P^4/80 - 279*P^3*yv^3/40 + 21680701*P^3*yv^2/400000 - 5183389*P^3*yv/100000 + 368571*P^3/80000 - 837*P^2*yv^4/80 + 1056243*P^2*yv^3/40000 - 21685983*P^2*yv^2/200000 + 39130041*P^2*yv/400000 - 427101*P^2/80000 + 2973729*P*yv^4/80000 + 16422511*P*yv^3/40000 - 2813842929*P*yv^2/10000000 + 142072737*P*yv/5000000 - 2373771*P/500000 - 323121*yv^4/10000 + 499139*yv^3/80000 - 565439621*yv^2/10000000 + 233028581*yv/10000000 - 2803287/5000000 : ℝ) := by
          have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
          calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) * ((1 - yv) * yv))
              = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                  (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4)) -
                (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
                  (4 - 7 / 5) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2) - ((8 * P - 5) ^ 2 / (2 * 5))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
            _ = (-1953*P^4*yv^2/400 + 567*P^4*yv/100 - 63*P^4/80 - 279*P^3*yv^3/40 + 21680701*P^3*yv^2/400000 - 5183389*P^3*yv/100000 + 368571*P^3/80000 - 837*P^2*yv^4/80 + 1056243*P^2*yv^3/40000 - 21685983*P^2*yv^2/200000 + 39130041*P^2*yv/400000 - 427101*P^2/80000 + 2973729*P*yv^4/80000 + 16422511*P*yv^3/40000 - 2813842929*P*yv^2/10000000 + 142072737*P*yv/5000000 - 2373771*P/500000 - 323121*yv^4/10000 + 499139*yv^3/80000 - 565439621*yv^2/10000000 + 233028581*yv/10000000 - 2803287/5000000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
