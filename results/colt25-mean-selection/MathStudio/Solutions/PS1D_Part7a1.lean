import MathStudio.Solutions.PS1D_Part6e

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact


set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km2_comb {lam P yv qhat_k A B phi1_tot : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P))
    (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (339 / 500 : ℝ) ≤ P) (hPhi : P ≤ (7 / 8 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 2 ≤ yv) (hyv_hi : yv ≤ 161 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hnot_lo : P ≤ 839 / 1000 ∨ 1 / 8 < yv)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 8 yv)
    (hphi1_nn : 0 ≤ phi1_tot)
    (hphi1_fn : (6 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 6) ^ 2 / 6 ≤ phi1_tot)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) <
      (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
      lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - phi1_tot)) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5 := by linarith
  have hDF_ne : (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))
  by_cases hP_0 : P ≤ (3 / 4 : ℝ)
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
    let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
    let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - (0 : ℝ))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
          ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
           lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - (0 : ℝ))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      have hlam_phi1 : lam * (0 : ℝ) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
    have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) =
        (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) + 2 * (P - 161 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
      calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km2_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (24*P^3*yv^2/5 - 24*P^3*yv/5 + 48*P^2*yv^3/5 - 18068*P^2*yv^2/625 + 12068*P^2*yv/625 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 64094*P*yv^2/625 + 309*P*yv/25 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 7495593*yv^2/312500 + 33510739*yv/2500000 - 356289/625000 : ℝ) := by
        calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
            = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
              ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_1]; ring
          _ = (24*P^3*yv^2/5 - 24*P^3*yv/5 + 48*P^2*yv^3/5 - 18068*P^2*yv^2/625 + 12068*P^2*yv/625 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 64094*P*yv^2/625 + 309*P*yv/25 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 7495593*yv^2/312500 + 33510739*yv/2500000 - 356289/625000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km2_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 201633*P^3*yv^2/3125 - 742017*P^3*yv/12500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 7889*P^2*yv^2/50 + 384677*P^2*yv/3125 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2462045123*P*yv^2/12500000 - 14510553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 165762669*yv^2/1562500 + 239311811*yv/6250000 - 16911363/12500000 : ℝ) := by
        have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
        calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
            = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
              (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                  (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
                (4 - 7 / 5) *
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
          _ = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 201633*P^3*yv^2/3125 - 742017*P^3*yv/12500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 7889*P^2*yv^2/50 + 384677*P^2*yv/3125 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2462045123*P*yv^2/12500000 - 14510553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 165762669*yv^2/1562500 + 239311811*yv/6250000 - 16911363/12500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · push_neg at hP_0
    by_cases hP_1 : P ≤ (839 / 1000 : ℝ)
    ·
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
        have hphi1_lb : (8 * P - 6) ^ 2 / (2 * 6) ≤ phi1_tot := by
          have h1 := hphi1_fn (by linarith : (6 : ℝ) / 8 ≤ P)
          have hsq : 0 ≤ (8 * P - 6) ^ 2 := sq_nonneg _
          linarith only [h1, hsq]
        have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
        let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
               lam * (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          have hlam_phi1 : lam * ((8 * P - 6) ^ 2 / (2 * 6)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
        have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) =
            (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) + 2 * (P - 161 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d7_km2_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * (1 - 6 * yv)) = (208*P^3*yv/5 - 104*P^3/15 + 288*P^2*yv^2/5 - 105256*P^2*yv/625 + 49628*P^2/1875 + 144*P*yv^3/5 - 108816*P*yv^2/625 + 129292*P*yv/625 - 18348*P/625 - 33408*yv^3/625 + 77952*yv^2/625 - 95707*yv/1250 + 12420289/1250000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_1]; ring
              _ = (208*P^3*yv/5 - 104*P^3/15 + 288*P^2*yv^2/5 - 105256*P^2*yv/625 + 49628*P^2/1875 + 144*P*yv^3/5 - 108816*P*yv^2/625 + 129292*P*yv/625 - 18348*P/625 - 33408*yv^3/625 + 77952*yv^2/625 - 95707*yv/1250 + 12420289/1250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d7_km2_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * (1 - 6 * yv) ^ 2) = (-4221*P^4*yv^2/25 + 1302*P^4*yv/25 - 399*P^4/100 - 7236*P^3*yv^3/25 + 1052772*P^3*yv^2/3125 - 204314*P^3*yv/3125 + 53977*P^3/18750 - 7236*P^2*yv^4/25 - 1817748*P^2*yv^3/3125 + 5132127*P^2*yv^2/3125 - 329203*P^2*yv/625 + 845341*P^2/18750 + 814752*P*yv^4/3125 + 5631579*P*yv^3/3125 - 9678041733*P*yv^2/3125000 + 344578187*P*yv/390625 - 869215527*P/12500000 + 1603584*yv^4/3125 - 968328*yv^3/625 + 109029249*yv^2/78125 - 544516963*yv/1562500 + 81539711/3125000 : ℝ) := by
            calc ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * (1 - 6 * yv) ^ 2)
                = ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) * (1 - 6 * yv) +
                    (4 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - 6 * yv)) *
                    (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                  ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) *
                      (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) * (1 - 6 * yv) +
                    (4 - 7 / 5) * (1 - 6 * yv) *
                      ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
              _ = (-4221*P^4*yv^2/25 + 1302*P^4*yv/25 - 399*P^4/100 - 7236*P^3*yv^3/25 + 1052772*P^3*yv^2/3125 - 204314*P^3*yv/3125 + 53977*P^3/18750 - 7236*P^2*yv^4/25 - 1817748*P^2*yv^3/3125 + 5132127*P^2*yv^2/3125 - 329203*P^2*yv/625 + 845341*P^2/18750 + 814752*P*yv^4/3125 + 5631579*P*yv^3/3125 - 9678041733*P*yv^2/3125000 + 344578187*P*yv/390625 - 869215527*P/12500000 + 1603584*yv^4/3125 - 968328*yv^3/625 + 109029249*yv^2/78125 - 544516963*yv/1562500 + 81539711/3125000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
        have hphi1_lb : (8 * P - 6) ^ 2 / (2 * 6) ≤ phi1_tot := by
          have h1 := hphi1_fn (by linarith : (6 : ℝ) / 8 ≤ P)
          have hsq : 0 ≤ (8 * P - 6) ^ 2 := sq_nonneg _
          linarith only [h1, hsq]
        have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
        let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
        let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
            rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
              ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
               lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          have hlam_phi1 : lam * ((8 * P - 6) ^ 2 / (2 * 6)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
          dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
        have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) =
            (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) + 2 * (P - 161 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
        push_cast at hbt_m
        have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
          have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
          calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
            _ = _ := by rw [hqm]
        push_cast at hqs_m
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d7_km2_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (104*P^3*yv^2/15 - 104*P^3*yv/15 + 48*P^2*yv^3/5 - 67628*P^2*yv^2/1875 + 49628*P^2*yv/1875 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 59632*P*yv^2/625 + 3263*P*yv/625 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 8191593*yv^2/312500 + 39078739*yv/2500000 - 356289/625000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
                = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                    (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_1]; ring
              _ = (104*P^3*yv^2/15 - 104*P^3*yv/15 + 48*P^2*yv^3/5 - 67628*P^2*yv^2/1875 + 49628*P^2*yv/1875 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 59632*P*yv^2/625 + 3263*P*yv/625 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 8191593*yv^2/312500 + 39078739*yv/2500000 - 356289/625000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d7_km2_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
          have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 656899*P^3*yv^2/9375 - 2434051*P^3*yv/37500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 3307399*P^2*yv^2/18750 + 1328543*P^2*yv/9375 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2230021123*P*yv^2/12500000 - 72516553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 174810669*yv^2/1562500 + 275503811*yv/6250000 - 16911363/12500000 : ℝ) := by
            have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
            calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
                = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                    (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                    (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                  (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                      (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
                    (4 - 7 / 5) *
                      ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                    (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
              _ = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 656899*P^3*yv^2/9375 - 2434051*P^3*yv/37500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 3307399*P^2*yv^2/18750 + 1328543*P^2*yv/9375 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2230021123*P*yv^2/12500000 - 72516553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 174810669*yv^2/1562500 + 275503811*yv/6250000 - 16911363/12500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
        linarith only [hpos, hmain]
    · push_neg at hP_1
      have hyv_gt18 : 1 / 8 < yv := hnot_lo.resolve_left (by linarith)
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
      have hphi1_lb : (8 * P - 6) ^ 2 / (2 * 6) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (6 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 6) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1)))
      let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
             lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 6) ^ 2 / (2 * 6)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
        calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km2_4_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (104*P^3*yv^2/15 - 104*P^3*yv/15 + 48*P^2*yv^3/5 - 67628*P^2*yv^2/1875 + 49628*P^2*yv/1875 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 59632*P*yv^2/625 + 3263*P*yv/625 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 8191593*yv^2/312500 + 39078739*yv/2500000 - 356289/625000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
              = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_1]; ring
            _ = (104*P^3*yv^2/15 - 104*P^3*yv/15 + 48*P^2*yv^3/5 - 67628*P^2*yv^2/1875 + 49628*P^2*yv/1875 + 24*P*yv^4/5 + 99364*P*yv^3/625 - 59632*P*yv^2/625 + 3263*P*yv/625 - 1356*P/625 - 5568*yv^4/625 - 1688*yv^3/625 - 8191593*yv^2/312500 + 39078739*yv/2500000 - 356289/625000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km2_4_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv)) = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 656899*P^3*yv^2/9375 - 2434051*P^3*yv/37500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 3307399*P^2*yv^2/18750 + 1328543*P^2*yv/9375 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2230021123*P*yv^2/12500000 - 72516553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 174810669*yv^2/1562500 + 275503811*yv/6250000 - 16911363/12500000 : ℝ) := by
          have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
          calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) * ((1 - yv) * yv))
              = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                  (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5)) -
                (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
                  (4 - 7 / 5) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 1) - ((8 * P - 6) ^ 2 / (2 * 6))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5) := by dsimp only [f1_0, f1_1]; ring
            _ = (-651*P^4*yv^2/100 + 189*P^4*yv/25 - 21*P^4/20 - 279*P^3*yv^3/25 + 656899*P^3*yv^2/9375 - 2434051*P^3*yv/37500 + 14997*P^3/2500 - 279*P^2*yv^4/25 + 170103*P^2*yv^3/3125 - 3307399*P^2*yv^2/18750 + 1328543*P^2*yv/9375 - 10737*P^2/1250 + 148728*P*yv^4/3125 + 4273021*P*yv^3/12500 - 2230021123*P*yv^2/12500000 - 72516553*P*yv/3125000 - 5323533*P/2500000 - 155904*yv^4/3125 + 187066*yv^3/3125 - 174810669*yv^2/1562500 + 275503811*yv/6250000 - 16911363/12500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
