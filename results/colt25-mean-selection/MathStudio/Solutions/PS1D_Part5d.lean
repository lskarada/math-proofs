import MathStudio.Solutions.PS1D_Part5c

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km3 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (263 / 500 : ℝ) ≤ P) (hPhi : P ≤ (237 / 250 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 3 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 5))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 5))
  by_cases hP_0 : P ≤ (2 / 3 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km3_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
          _ = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km3_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
          _ = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hP_1 : P ≤ (421 / 500 : ℝ)
    ·
      by_cases hyv_cut : yv ≤ 1 / 9
      ·
        have hDbt_pos : 0 < 1 - 6 * yv := by linarith
        have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
        have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
        have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
               lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
              _ = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * (1 - 6 * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
              _ = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
        linarith only [hpos, hmain]
      · push_neg at hyv_cut
        have h1y_pos : 0 < 1 - yv := by linarith
        have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
        have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
        have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
        have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
        have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
        let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
               lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
        push_cast at hbt_m
        have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
          have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
          calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
            _ = _ := by rw [hqm]
        push_cast at hqs_m
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
                = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
              _ = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
                = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * ((1 - yv) * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
              _ = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
        linarith only [hpos, hmain]
    · push_neg at hP_1
      by_cases hP_2 : P ≤ (8 / 9 : ℝ)
      ·
        by_cases hyv_cut : yv ≤ 1 / 9
        ·
          have hDbt_pos : 0 < 1 - 6 * yv := by linarith
          have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
          have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
          have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
          have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
          let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
          let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
            have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
                 lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
          have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
              (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
          have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km3_4_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by
              calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                  = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                    ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
                _ = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km3_4_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by
              calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                    ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                  = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                    ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * (1 - 6 * yv) +
                     (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
                _ = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
          linarith only [hpos, hmain]
        · push_neg at hyv_cut
          have h1y_pos : 0 < 1 - yv := by linarith
          have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
          have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
          have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
          have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
          have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
          have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
          let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
          let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
              rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
            have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
              rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
                ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
                 lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
          have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
              (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
          push_cast at hbt_m
          have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
            have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
            calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
              _ = _ := by rw [hqm]
          push_cast at hqs_m
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km3_5_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by
              calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
                  = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                    ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
                _ = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 9302*P^2*yv^2/625 + 6302*P^2*yv/625 + 12*P*yv^4/5 + 56896*P*yv^3/625 - 107228*P*yv^2/1875 + 6808*P*yv/1125 - 608*P/625 - 2802*yv^4/625 - 53*yv^3/25 - 12677689*yv^2/937500 + 20264287*yv/2812500 - 20482/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km3_5_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv)) = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by
              calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                    ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * ((1 - yv) * yv))
                  = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                      (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                    ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * ((1 - yv) * yv) +
                     (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
                _ = (114*P^3*yv^2/25 - 114*P^3*yv/25 + 219*P^2*yv^3/25 - 89869*P^2*yv^2/3125 + 62494*P^2*yv/3125 + 273*P*yv^4/50 + 458426*P*yv^3/3125 - 1717619*P*yv^2/18750 + 200392*P*yv/28125 - 4864*P/3125 - 127491*yv^4/12500 + 40049*yv^3/12500 - 1190672*yv^2/46875 + 16485161*yv/1406250 - 163856/390625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
          linarith only [hpos, hmain]
      · push_neg at hP_2
        have hDbt_pos : 0 < 1 - 6 * yv := by linarith
        have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
        have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
        have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2)))
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
               lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 2))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_6_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_1]; ring
              _ = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 40812*P^2*yv/625 + 6302*P^2/625 + 72*P*yv^3/5 - 56124*P*yv^2/625 + 53332*P*yv/625 - 7104*P/625 - 16812*yv^3/625 + 8406*yv^2/125 - 20153*yv/625 + 1259669/312500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km3_6_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv)) = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) * (1 - 6 * yv))
                = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) * (1 - 6 * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 2)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
              _ = (684*P^3*yv/25 - 114*P^3/25 + 1314*P^2*yv^2/25 - 402339*P^2*yv/3125 + 62494*P^2/3125 + 819*P*yv^3/25 - 808263*P*yv^2/6250 + 37303*P*yv/250 - 64824*P/3125 - 382473*yv^3/6250 + 1650519*yv^2/12500 - 44007313*yv/781250 + 5190749/781250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
        linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
