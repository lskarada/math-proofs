import MathStudio.Solutions.PS1D_Part5b

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km2 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (171 / 250 : ℝ) ≤ P) (hPhi : P ≤ (1 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 2 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 6))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 6))
  by_cases hP_0 : P ≤ (7 / 9 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km2_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
          _ = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km2_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
          _ = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
               lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
              _ = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * (1 - 6 * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
              _ = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
        let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
               lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
        push_cast at hbt_m
        have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
          have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
          calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
            _ = _ := by rw [hqm]
        push_cast at hqs_m
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
                = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
              _ = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
                = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * ((1 - yv) * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
              _ = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
          let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
          let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
            have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
                 lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
          have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
              (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
          have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km2_4_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by
              calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                  = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                    ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
                _ = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km2_4_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by
              calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                    ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                  = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                    ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * (1 - 6 * yv) +
                     (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
                _ = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
          let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
          let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
              rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
            have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
              rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
                ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
                 lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
          have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
              (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
          push_cast at hbt_m
          have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
            have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
            calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
              _ = _ := by rw [hqm]
          push_cast at hqs_m
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km2_5_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by
              calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
                  = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                    ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
                _ = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 1913*P^2*yv^2/75 + 1313*P^2*yv/75 + 4*P*yv^4 + 5824*P*yv^3/75 - 907*P*yv^2/25 - 829*P*yv/225 - 76*P/75 - 221*yv^4/25 + 8197*yv^3/750 - 9895577*yv^2/375000 + 12908191*yv/1125000 - 11989/46875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d8_km2_5_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv)) = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by
              calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                    ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * ((1 - yv) * yv))
                  = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                      (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                    ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * ((1 - yv) * yv) +
                     (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                      (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
                _ = (52*P^3*yv^2/7 - 52*P^3*yv/7 + 73*P^2*yv^3/5 - 25139*P^2*yv^2/525 + 17474*P^2*yv/525 + 41*P*yv^4/5 + 184001*P*yv^3/1500 - 6674*P*yv^2/125 - 48479*P*yv/4500 - 608*P/375 - 9061*yv^4/500 + 10109*yv^3/375 - 916771*yv^2/18750 + 10990823*yv/562500 - 95912/234375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
          linarith only [hpos, hmain]
      · push_neg at hP_2
        have hDbt_pos : 0 < 1 - 6 * yv := by linarith
        have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
        have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
        have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
        let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
               lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) + 2 * (P - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_6_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_1]; ring
              _ = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 2826*P^2*yv/25 + 1313*P^2/75 + 24*P*yv^3 - 4052*P*yv^2/25 + 2389*P*yv/15 - 542*P/25 - 1326*yv^3/25 + 3094*yv^2/25 - 25178*yv/375 + 3146651/375000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km2_6_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv)) = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) * (1 - 6 * yv))
                = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6)) -
                  ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * (1 - 6 * yv) +
                   (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 6) := by dsimp only [f1_0, f1_1]; ring
              _ = (312*P^3*yv/7 - 52*P^3/7 + 438*P^2*yv^2/5 - 37503*P^2*yv/175 + 17474*P^2/525 + 246*P*yv^3/5 - 64949*P*yv^2/250 + 425809*P*yv/1500 - 19783*P/500 - 27183*yv^3/250 + 587371*yv^2/2500 - 112503827*yv/937500 + 13693721/937500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
        linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
