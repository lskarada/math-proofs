import MathStudio.Solutions.PS1D_Part5d

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km4 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (46 / 125 : ℝ) ≤ P) (hPhi : P ≤ (79 / 100 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 4 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 4))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 4))
  by_cases hP_0 : P ≤ (5 / 9 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km4_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv)) = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 3013*P^2*yv^2/250 + 2013*P^2*yv/250 + 2*P*yv^4 + 11862*P*yv^3/125 - 46601*P*yv^2/750 + 19007*P*yv/2250 - 114*P/125 - 763*yv^4/250 - 3191*yv^3/500 - 7152647*yv^2/750000 + 13288001*yv/2250000 - 8493/31250 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_1]; ring
          _ = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 3013*P^2*yv^2/250 + 2013*P^2*yv/250 + 2*P*yv^4 + 11862*P*yv^3/125 - 46601*P*yv^2/750 + 19007*P*yv/2250 - 114*P/125 - 763*yv^4/250 - 3191*yv^3/500 - 7152647*yv^2/750000 + 13288001*yv/2250000 - 8493/31250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km4_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv)) = (98*P^3*yv^2/25 - 98*P^3*yv/25 + 73*P^2*yv^3/10 - 149887*P^2*yv^2/6250 + 52131*P^2*yv/3125 + 5*P*yv^4 + 765801*P*yv^3/5000 - 75539*P*yv^2/750 + 526171*P*yv/45000 - 912*P/625 - 763*yv^4/100 - 22409*yv^3/5000 - 339473*yv^2/18750 + 10477003*yv/1125000 - 33972/78125 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
          _ = (98*P^3*yv^2/25 - 98*P^3*yv/25 + 73*P^2*yv^3/10 - 149887*P^2*yv^2/6250 + 52131*P^2*yv/3125 + 5*P*yv^4 + 765801*P*yv^3/5000 - 75539*P*yv^2/750 + 526171*P*yv/45000 - 912*P/625 - 763*yv^4/100 - 22409*yv^3/5000 - 339473*yv^2/18750 + 10477003*yv/1125000 - 33972/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hyv_cut : yv ≤ 1 / 9
    ·
      have hDbt_pos : 0 < 1 - 6 * yv := by linarith
      have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
      have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
      have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 3))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
             lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 3))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km4_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * (1 - 6 * yv)) = (12*P^3*yv - 2*P^3 + 24*P^2*yv^2 - 6539*P^2*yv/125 + 2013*P^2/250 + 12*P*yv^3 - 8578*P*yv^2/125 + 15471*P*yv/250 - 1013*P/125 - 2289*yv^3/125 + 6104*yv^2/125 - 5183*yv/250 + 648687/250000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_1]; ring
            _ = (12*P^3*yv - 2*P^3 + 24*P^2*yv^2 - 6539*P^2*yv/125 + 2013*P^2/250 + 12*P*yv^3 - 8578*P*yv^2/125 + 15471*P*yv/250 - 1013*P/125 - 2289*yv^3/125 + 6104*yv^2/125 - 5183*yv/250 + 648687/250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km4_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * (1 - 6 * yv)) = (588*P^3*yv/25 - 98*P^3/25 + 219*P^2*yv^2/5 - 671197*P^2*yv/6250 + 52131*P^2/3125 + 30*P*yv^3 - 232097*P*yv^2/2500 + 534141*P*yv/5000 - 73949*P/5000 - 2289*yv^3/50 + 123467*yv^2/1250 - 22084799*yv/625000 + 2509527/625000 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * (1 - 6 * yv))
              = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) * (1 - 6 * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
            _ = (588*P^3*yv/25 - 98*P^3/25 + 219*P^2*yv^2/5 - 671197*P^2*yv/6250 + 52131*P^2/3125 + 30*P*yv^3 - 232097*P*yv^2/2500 + 534141*P*yv/5000 - 73949*P/5000 - 2289*yv^3/50 + 123467*yv^2/1250 - 22084799*yv/625000 + 2509527/625000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3)))
      let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
             lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
        calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km4_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv)) = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 3013*P^2*yv^2/250 + 2013*P^2*yv/250 + 2*P*yv^4 + 11862*P*yv^3/125 - 46601*P*yv^2/750 + 19007*P*yv/2250 - 114*P/125 - 763*yv^4/250 - 3191*yv^3/500 - 7152647*yv^2/750000 + 13288001*yv/2250000 - 8493/31250 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv))
              = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_1]; ring
            _ = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 3013*P^2*yv^2/250 + 2013*P^2*yv/250 + 2*P*yv^4 + 11862*P*yv^3/125 - 46601*P*yv^2/750 + 19007*P*yv/2250 - 114*P/125 - 763*yv^4/250 - 3191*yv^3/500 - 7152647*yv^2/750000 + 13288001*yv/2250000 - 8493/31250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km4_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv)) = (98*P^3*yv^2/25 - 98*P^3*yv/25 + 73*P^2*yv^3/10 - 149887*P^2*yv^2/6250 + 52131*P^2*yv/3125 + 5*P*yv^4 + 765801*P*yv^3/5000 - 75539*P*yv^2/750 + 526171*P*yv/45000 - 912*P/625 - 763*yv^4/100 - 22409*yv^3/5000 - 339473*yv^2/18750 + 10477003*yv/1125000 - 33972/78125 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) * ((1 - yv) * yv))
              = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) * ((1 - yv) * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 3)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 4) := by dsimp only [f1_0, f1_1]; ring
            _ = (98*P^3*yv^2/25 - 98*P^3*yv/25 + 73*P^2*yv^3/10 - 149887*P^2*yv^2/6250 + 52131*P^2*yv/3125 + 5*P*yv^4 + 765801*P*yv^3/5000 - 75539*P*yv^2/750 + 526171*P*yv/45000 - 912*P/625 - 763*yv^4/100 - 22409*yv^3/5000 - 339473*yv^2/18750 + 10477003*yv/1125000 - 33972/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km5 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (21 / 100 : ℝ) ≤ P) (hPhi : P ≤ (79 / 125 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 5 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 3))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 3))
  by_cases hP_0 : P ≤ (4 / 9 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km5_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv)) = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 4388*P^2*yv^2/375 + 2888*P^2*yv/375 + 2*P*yv^4 + 35974*P*yv^3/375 - 4618*P*yv^2/75 + 9418*P*yv/1125 - 304*P/375 - 296*yv^4/125 - 3143*yv^3/375 - 99969*yv^2/12500 + 612181*yv/112500 - 2698/9375 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_1]; ring
          _ = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 4388*P^2*yv^2/375 + 2888*P^2*yv/375 + 2*P*yv^4 + 35974*P*yv^3/375 - 4618*P*yv^2/75 + 9418*P*yv/1125 - 304*P/375 - 296*yv^4/125 - 3143*yv^3/375 - 99969*yv^2/12500 + 612181*yv/112500 - 2698/9375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km5_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv)) = (41*P^3*yv^2/10 - 41*P^3*yv/10 + 73*P^2*yv^3/10 - 44977*P^2*yv^2/1875 + 62579*P^2*yv/3750 + 109*P*yv^4/20 + 1155551*P*yv^3/7500 - 748771*P*yv^2/7500 + 10691*P*yv/900 - 2432*P/1875 - 4033*yv^4/625 - 14956*yv^3/1875 - 38151*yv^2/2500 + 945151*yv/112500 - 21584/46875 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
          _ = (41*P^3*yv^2/10 - 41*P^3*yv/10 + 73*P^2*yv^3/10 - 44977*P^2*yv^2/1875 + 62579*P^2*yv/3750 + 109*P*yv^4/20 + 1155551*P*yv^3/7500 - 748771*P*yv^2/7500 + 10691*P*yv/900 - 2432*P/1875 - 4033*yv^4/625 - 14956*yv^3/1875 - 38151*yv^2/2500 + 945151*yv/112500 - 21584/46875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hyv_cut : yv ≤ 1 / 9
    ·
      have hDbt_pos : 0 < 1 - 6 * yv := by linarith
      have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
      have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
      have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
      have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 4))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
             lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 4))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km5_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * (1 - 6 * yv)) = (12*P^3*yv - 2*P^3 + 24*P^2*yv^2 - 6276*P^2*yv/125 + 2888*P^2/375 + 12*P*yv^3 - 7802*P*yv^2/125 + 19484*P*yv/375 - 842*P/125 - 1776*yv^3/125 + 5032*yv^2/125 - 5683*yv/375 + 71341/37500 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_1]; ring
            _ = (12*P^3*yv - 2*P^3 + 24*P^2*yv^2 - 6276*P^2*yv/125 + 2888*P^2/375 + 12*P*yv^3 - 7802*P*yv^2/125 + 19484*P*yv/375 - 842*P/125 - 1776*yv^3/125 + 5032*yv^2/125 - 5683*yv/375 + 71341/37500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km5_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * (1 - 6 * yv)) = (123*P^3*yv/5 - 41*P^3/10 + 219*P^2*yv^2/5 - 134283*P^2*yv/1250 + 62579*P^2/3750 + 327*P*yv^3/10 - 212773*P*yv^2/2500 + 167608*P*yv/1875 - 30733*P/2500 - 24198*yv^3/625 + 52307*yv^2/625 - 2361157*yv/93750 + 513497/187500 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * (1 - 6 * yv))
              = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) * (1 - 6 * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
            _ = (123*P^3*yv/5 - 41*P^3/10 + 219*P^2*yv^2/5 - 134283*P^2*yv/1250 + 62579*P^2/3750 + 327*P*yv^3/10 - 212773*P*yv^2/2500 + 167608*P*yv/1875 - 30733*P/2500 - 24198*yv^3/625 + 52307*yv^2/625 - 2361157*yv/93750 + 513497/187500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
      let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
             lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
        calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km5_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv)) = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 4388*P^2*yv^2/375 + 2888*P^2*yv/375 + 2*P*yv^4 + 35974*P*yv^3/375 - 4618*P*yv^2/75 + 9418*P*yv/1125 - 304*P/375 - 296*yv^4/125 - 3143*yv^3/375 - 99969*yv^2/12500 + 612181*yv/112500 - 2698/9375 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv))
              = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_1]; ring
            _ = (2*P^3*yv^2 - 2*P^3*yv + 4*P^2*yv^3 - 4388*P^2*yv^2/375 + 2888*P^2*yv/375 + 2*P*yv^4 + 35974*P*yv^3/375 - 4618*P*yv^2/75 + 9418*P*yv/1125 - 304*P/375 - 296*yv^4/125 - 3143*yv^3/375 - 99969*yv^2/12500 + 612181*yv/112500 - 2698/9375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km5_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv)) = (41*P^3*yv^2/10 - 41*P^3*yv/10 + 73*P^2*yv^3/10 - 44977*P^2*yv^2/1875 + 62579*P^2*yv/3750 + 109*P*yv^4/20 + 1155551*P*yv^3/7500 - 748771*P*yv^2/7500 + 10691*P*yv/900 - 2432*P/1875 - 4033*yv^4/625 - 14956*yv^3/1875 - 38151*yv^2/2500 + 945151*yv/112500 - 21584/46875 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) * ((1 - yv) * yv))
              = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) * ((1 - yv) * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 3) := by dsimp only [f1_0, f1_1]; ring
            _ = (41*P^3*yv^2/10 - 41*P^3*yv/10 + 73*P^2*yv^3/10 - 44977*P^2*yv^2/1875 + 62579*P^2*yv/3750 + 109*P*yv^4/20 + 1155551*P*yv^3/7500 - 748771*P*yv^2/7500 + 10691*P*yv/900 - 2432*P/1875 - 4033*yv^4/625 - 14956*yv^3/1875 - 38151*yv^2/2500 + 945151*yv/112500 - 21584/46875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]




end MathStudio.PS1D_ColumnN3_Exact
