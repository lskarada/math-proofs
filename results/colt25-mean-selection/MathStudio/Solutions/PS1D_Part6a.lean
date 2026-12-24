import MathStudio.Solutions.PS1D_Part5e

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km6 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (79 / 500 : ℝ) ≤ P) (hPhi : P ≤ (237 / 500 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 6 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 2))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 2))
  by_cases hP_0 : P ≤ (1 / 3 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km6_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv)) = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 8513*P^2*yv^2/625 + 5513*P^2*yv/625 + 12*P*yv^4/5 + 59224*P*yv^3/625 - 103439*P*yv^2/1875 + 32501*P*yv/5625 - 76*P/125 - 1263*yv^4/625 - 11647*yv^3/1250 - 2992963*yv^2/375000 + 6225829*yv/1125000 - 4997/15625 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_1]; ring
          _ = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 8513*P^2*yv^2/625 + 5513*P^2*yv/625 + 12*P*yv^4/5 + 59224*P*yv^3/625 - 103439*P*yv^2/1875 + 32501*P*yv/5625 - 76*P/125 - 1263*yv^4/625 - 11647*yv^3/1250 - 2992963*yv^2/375000 + 6225829*yv/1125000 - 4997/15625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km6_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv)) = (132*P^3*yv^2/25 - 132*P^3*yv/25 + 219*P^2*yv^3/25 - 89893*P^2*yv^2/3125 + 62518*P^2*yv/3125 + 177*P*yv^4/25 + 1874801*P*yv^3/12500 - 829024*P*yv^2/9375 + 876979*P*yv/112500 - 608*P/625 - 74517*yv^4/12500 - 58607*yv^3/6250 - 284243*yv^2/18750 + 4748177*yv/562500 - 39976/78125 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
          _ = (132*P^3*yv^2/25 - 132*P^3*yv/25 + 219*P^2*yv^3/25 - 89893*P^2*yv^2/3125 + 62518*P^2*yv/3125 + 177*P*yv^4/25 + 1874801*P*yv^3/12500 - 829024*P*yv^2/9375 + 876979*P*yv/112500 - 608*P/625 - 74517*yv^4/12500 - 58607*yv^3/6250 - 284243*yv^2/18750 + 4748177*yv/562500 - 39976/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 5))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
             lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 5))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km6_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * (1 - 6 * yv)) = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 36078*P^2*yv/625 + 5513*P^2/625 + 72*P*yv^3/5 - 42156*P*yv^2/625 + 30997*P*yv/625 - 4026*P/625 - 7578*yv^3/625 + 22734*yv^2/625 - 7604*yv/625 + 192323/125000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_1]; ring
            _ = (72*P^3*yv/5 - 12*P^3/5 + 144*P^2*yv^2/5 - 36078*P^2*yv/625 + 5513*P^2/625 + 72*P*yv^3/5 - 42156*P*yv^2/625 + 30997*P*yv/625 - 4026*P/625 - 7578*yv^3/625 + 22734*yv^2/625 - 7604*yv/625 + 192323/125000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km6_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * (1 - 6 * yv)) = (792*P^3*yv/25 - 132*P^3/25 + 1314*P^2*yv^2/25 - 402483*P^2*yv/3125 + 62518*P^2/3125 + 1062*P*yv^3/25 - 634347*P*yv^2/6250 + 1080473*P*yv/12500 - 146949*P/12500 - 223551*yv^3/6250 + 971811*yv^2/12500 - 6184171*yv/312500 + 640133/312500 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * (1 - 6 * yv))
              = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) * (1 - 6 * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
            _ = (792*P^3*yv/25 - 132*P^3/25 + 1314*P^2*yv^2/25 - 402483*P^2*yv/3125 + 62518*P^2/3125 + 1062*P*yv^3/25 - 634347*P*yv^2/6250 + 1080473*P*yv/12500 - 146949*P/12500 - 223551*yv^3/6250 + 971811*yv^2/12500 - 6184171*yv/312500 + 640133/312500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
      let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
             lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
        calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km6_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv)) = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 8513*P^2*yv^2/625 + 5513*P^2*yv/625 + 12*P*yv^4/5 + 59224*P*yv^3/625 - 103439*P*yv^2/1875 + 32501*P*yv/5625 - 76*P/125 - 1263*yv^4/625 - 11647*yv^3/1250 - 2992963*yv^2/375000 + 6225829*yv/1125000 - 4997/15625 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv))
              = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_1]; ring
            _ = (12*P^3*yv^2/5 - 12*P^3*yv/5 + 24*P^2*yv^3/5 - 8513*P^2*yv^2/625 + 5513*P^2*yv/625 + 12*P*yv^4/5 + 59224*P*yv^3/625 - 103439*P*yv^2/1875 + 32501*P*yv/5625 - 76*P/125 - 1263*yv^4/625 - 11647*yv^3/1250 - 2992963*yv^2/375000 + 6225829*yv/1125000 - 4997/15625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km6_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv)) = (132*P^3*yv^2/25 - 132*P^3*yv/25 + 219*P^2*yv^3/25 - 89893*P^2*yv^2/3125 + 62518*P^2*yv/3125 + 177*P*yv^4/25 + 1874801*P*yv^3/12500 - 829024*P*yv^2/9375 + 876979*P*yv/112500 - 608*P/625 - 74517*yv^4/12500 - 58607*yv^3/6250 - 284243*yv^2/18750 + 4748177*yv/562500 - 39976/78125 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) * ((1 - yv) * yv))
              = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) * ((1 - yv) * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
            _ = (132*P^3*yv^2/25 - 132*P^3*yv/25 + 219*P^2*yv^3/25 - 89893*P^2*yv^2/3125 + 62518*P^2*yv/3125 + 177*P*yv^4/25 + 1874801*P*yv^3/12500 - 829024*P*yv^2/9375 + 876979*P*yv/112500 - 608*P/625 - 74517*yv^4/12500 - 58607*yv^3/6250 - 284243*yv^2/18750 + 4748177*yv/562500 - 39976/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]

set_option maxHeartbeats 1600000 in
lemma lemma8_d8_km7 {lam P yv qhat_k A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 48 / 10) (hPhi_ge : (3 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (79 / 500 : ℝ) ≤ P) (hPhi : P ≤ (79 / 250 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 7 ≤ yv) (hyv_hi : yv ≤ 158 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 9 yv) (hqk_ge : yv ≤ qhat_k)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 1))) <
      (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) +
      lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6))) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1 := by linarith
  have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 1))
  by_cases hP_0 : P ≤ (2 / 9 : ℝ)
  ·
    have h1y_pos : 0 < 1 - yv := by linarith
    have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
    have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
    have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
    have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
    have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
    have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
    let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6)))
    let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
        rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
          ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) +
           lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
    have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) =
        (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) + 2 * (P - 158 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
      calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km7_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv)) = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 22*P^2*yv^2 + 14*P^2*yv + 4*P*yv^4 + 88*P*yv^3 - 92*P*yv^2/3 - 40*P*yv/9 - 2*yv^4 - 1133*yv^3/125 - 2061521*yv^2/187500 + 3843143*yv/562500 - 6498/15625 : ℝ) := by
        calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv))
            = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
              ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_1]; ring
          _ = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 22*P^2*yv^2 + 14*P^2*yv + 4*P*yv^4 + 88*P*yv^3 - 92*P*yv^2/3 - 40*P*yv/9 - 2*yv^4 - 1133*yv^3/125 - 2061521*yv^2/187500 + 3843143*yv/562500 - 6498/15625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d8_km7_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
          ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv)) = (10*P^3*yv^2 - 10*P^3*yv + 73*P^2*yv^3/5 - 239*P^2*yv^2/5 + 166*P^2*yv/5 + 127*P*yv^4/10 + 659*P*yv^3/5 - 1337*P*yv^2/30 - 401*P*yv/45 - 127*yv^4/20 - 799*yv^3/100 - 191683*yv^2/9375 + 2931679*yv/281250 - 51984/78125 : ℝ) := by
        calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv))
            = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
              ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) * ((1 - yv) * yv) +
               (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
          _ = (10*P^3*yv^2 - 10*P^3*yv + 73*P^2*yv^3/5 - 239*P^2*yv^2/5 + 166*P^2*yv/5 + 127*P*yv^4/10 + 659*P*yv^3/5 - 1337*P*yv^2/30 - 401*P*yv/45 - 127*yv^4/20 - 799*yv^3/100 - 191683*yv^2/9375 + 2931679*yv/281250 - 51984/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 6))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) +
             lam * (3 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 6))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km7_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * (1 - 6 * yv)) = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 92*P^2*yv + 14*P^2 + 24*P*yv^3 - 100*P*yv^2 + 60*P*yv - 8*P - 12*yv^3 + 38*yv^2 - 1421*yv/125 + 91741/62500 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_1]; ring
            _ = (24*P^3*yv - 4*P^3 + 48*P^2*yv^2 - 92*P^2*yv + 14*P^2 + 24*P*yv^3 - 100*P*yv^2 + 60*P*yv - 8*P - 12*yv^3 + 38*yv^2 - 1421*yv/125 + 91741/62500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km7_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * (1 - 6 * yv)) = (60*P^3*yv - 10*P^3 + 438*P^2*yv^2/5 - 1069*P^2*yv/5 + 166*P^2/5 + 381*P*yv^3/5 - 365*P*yv^2/2 + 219*P*yv/2 - 73*P/5 - 381*yv^3/10 + 210311*yv^2/2500 - 2891257*yv/156250 + 287611/156250 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * (1 - 6 * yv))
              = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) * (1 - 6 * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
            _ = (60*P^3*yv - 10*P^3 + 438*P^2*yv^2/5 - 1069*P^2*yv/5 + 166*P^2/5 + 381*P*yv^3/5 - 365*P*yv^2/2 + 219*P*yv/2 - 73*P/5 - 381*yv^3/10 + 210311*yv^2/2500 - 2891257*yv/156250 + 287611/156250 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      let f1_0 : ℝ := L0 - (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6)))
      let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
          rw [← hbt_eq']; exact div_nonneg (by linarith) (le_of_lt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
            ((1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) +
             lam * (3 - 2 * (1 - P) - 2 * ((qMinM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew]
      have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) =
          (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) + 2 * (P - 158 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
        calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km7_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv)) = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 22*P^2*yv^2 + 14*P^2*yv + 4*P*yv^4 + 88*P*yv^3 - 92*P*yv^2/3 - 40*P*yv/9 - 2*yv^4 - 1133*yv^3/125 - 2061521*yv^2/187500 + 3843143*yv/562500 - 6498/15625 : ℝ) := by
          calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv))
              = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
                ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_1]; ring
            _ = (4*P^3*yv^2 - 4*P^3*yv + 8*P^2*yv^3 - 22*P^2*yv^2 + 14*P^2*yv + 4*P*yv^4 + 88*P*yv^3 - 92*P*yv^2/3 - 40*P*yv/9 - 2*yv^4 - 1133*yv^3/125 - 2061521*yv^2/187500 + 3843143*yv/562500 - 6498/15625 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d8_km7_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
            ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv)) = (10*P^3*yv^2 - 10*P^3*yv + 73*P^2*yv^3/5 - 239*P^2*yv^2/5 + 166*P^2*yv/5 + 127*P*yv^4/10 + 659*P*yv^3/5 - 1337*P*yv^2/30 - 401*P*yv/45 - 127*yv^4/20 - 799*yv^3/100 - 191683*yv^2/9375 + 2931679*yv/281250 - 51984/78125 : ℝ) := by
          calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                ((1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) * ((1 - yv) * yv))
              = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1)) -
                ((48 / 10 - 3) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) * ((1 - yv) * yv) +
                 (3 - 7 / 5) * ((3 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 6)) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (158 / 1000 : ℝ) - 2 * (P - 158 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
            _ = (10*P^3*yv^2 - 10*P^3*yv + 73*P^2*yv^3/5 - 239*P^2*yv^2/5 + 166*P^2*yv/5 + 127*P*yv^4/10 + 659*P*yv^3/5 - 1337*P*yv^2/30 - 401*P*yv/45 - 127*yv^4/20 - 799*yv^3/100 - 191683*yv^2/9375 + 2931679*yv/281250 - 51984/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
