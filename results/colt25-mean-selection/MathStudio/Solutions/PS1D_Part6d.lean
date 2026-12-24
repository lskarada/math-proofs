import MathStudio.Solutions.PS1D_Part6c

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km6_comb {lam P yv qhat_k A B phi1_tot : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P))
    (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (161 / 1000 : ℝ) ≤ P) (hPhi : P ≤ (161 / 500 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 6 ≤ yv) (hyv_hi : yv ≤ 161 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 8 yv)
    (hphi1_nn : 0 ≤ phi1_tot)
    (hphi1_fn : (2 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 2) ^ 2 / 2 ≤ phi1_tot)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 1))) <
      (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
      lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - phi1_tot)) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1 := by linarith
  have hDF_ne : (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 1))
  by_cases hP_0 : P ≤ (1 / 4 : ℝ)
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
    let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
    let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - (0 : ℝ))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
          ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
           lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - (0 : ℝ))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      have hlam_phi1 : lam * (0 : ℝ) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
    have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) =
        (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) + 2 * (P - 161 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
      calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km6_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv)) = (24*P^3*yv^2/5 - 24*P^3*yv/5 + 48*P^2*yv^3/5 - 128*P^2*yv^2/5 + 16*P^2*yv + 24*P*yv^4/5 + 844*P*yv^3/5 - 76*P*yv^2 + 2*P*yv/5 - 12*yv^4/5 - 2714*yv^3/125 - 802677*yv^2/62500 + 5416971*yv/500000 - 114921/125000 : ℝ) := by
        calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv))
            = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
              ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_1]; ring
          _ = (24*P^3*yv^2/5 - 24*P^3*yv/5 + 48*P^2*yv^3/5 - 128*P^2*yv^2/5 + 16*P^2*yv + 24*P*yv^4/5 + 844*P*yv^3/5 - 76*P*yv^2 + 2*P*yv/5 - 12*yv^4/5 - 2714*yv^3/125 - 802677*yv^2/62500 + 5416971*yv/500000 - 114921/125000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km6_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv)) = (-1953*P^4*yv^2/100 + 567*P^4*yv/25 - 63*P^4/20 - 279*P^3*yv^3/25 + 21753*P^3*yv^2/200 - 11013*P^3*yv/100 + 501*P^3/40 - 837*P^2*yv^4/25 + 4749*P^2*yv^3/50 - 4379*P^2*yv^2/25 + 24367*P^2*yv/200 - 327*P^2/40 + 3621*P*yv^4/50 + 827623*P*yv^3/2500 - 413025347*P*yv^2/2500000 + 12250883*P*yv/625000 - 1530237*P/500000 - 696*yv^4/25 - 10849*yv^3/1250 - 14879241*yv^2/312500 + 17947479*yv/1250000 - 1324707/2500000 : ℝ) := by
        have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
        calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv))
            = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
              (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                  (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
                (4 - 7 / 5) *
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
          _ = (-1953*P^4*yv^2/100 + 567*P^4*yv/25 - 63*P^4/20 - 279*P^3*yv^3/25 + 21753*P^3*yv^2/200 - 11013*P^3*yv/100 + 501*P^3/40 - 837*P^2*yv^4/25 + 4749*P^2*yv^3/50 - 4379*P^2*yv^2/25 + 24367*P^2*yv/200 - 327*P^2/40 + 3621*P*yv^4/50 + 827623*P*yv^3/2500 - 413025347*P*yv^2/2500000 + 12250883*P*yv/625000 - 1530237*P/500000 - 696*yv^4/25 - 10849*yv^3/1250 - 14879241*yv^2/312500 + 17947479*yv/1250000 - 1324707/2500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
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
      have hphi1_lb : (8 * P - 2) ^ 2 / (2 * 2) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (2 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 2) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
             lam * (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 2) ^ 2 / (2 * 2)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km6_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * (1 - 6 * yv)) = (1104*P^3*yv/5 - 184*P^3/5 + 288*P^2*yv^2/5 - 1488*P^2*yv/5 + 48*P^2 + 144*P*yv^3/5 - 576*P*yv^2/5 + 120*P*yv - 88*P/5 - 72*yv^3/5 + 216*yv^2/5 - 3639*yv/250 + 464921/250000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_1]; ring
            _ = (1104*P^3*yv/5 - 184*P^3/5 + 288*P^2*yv^2/5 - 1488*P^2*yv/5 + 48*P^2 + 144*P*yv^3/5 - 576*P*yv^2/5 + 120*P*yv - 88*P/5 - 72*yv^3/5 + 216*yv^2/5 - 3639*yv/250 + 464921/250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km6_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * (1 - 6 * yv) ^ 2) = (-12663*P^4*yv^2/25 + 3906*P^4*yv/25 - 1197*P^4/100 - 7236*P^3*yv^3/25 - 15453*P^3*yv^2/10 + 14703*P^3*yv/25 - 10751*P^3/200 - 21708*P^2*yv^4/25 - 594*P^2*yv^3/25 + 97011*P^2*yv^2/25 - 32643*P^2*yv/25 + 11061*P^2/100 + 12582*P*yv^4/25 + 534933*P*yv^3/625 - 1464811137*P*yv^2/625000 + 108732861*P*yv/156250 - 138074503*P/2500000 - 864*yv^4/25 - 44262*yv^3/125 + 6725736*yv^2/15625 - 35338107*yv/312500 + 5347579/625000 : ℝ) := by
          calc ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * (1 - 6 * yv) ^ 2)
              = ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) * (1 - 6 * yv) +
                  (4 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - 6 * yv)) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
                ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) * (1 - 6 * yv) +
                  (4 - 7 / 5) * (1 - 6 * yv) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
            _ = (-12663*P^4*yv^2/25 + 3906*P^4*yv/25 - 1197*P^4/100 - 7236*P^3*yv^3/25 - 15453*P^3*yv^2/10 + 14703*P^3*yv/25 - 10751*P^3/200 - 21708*P^2*yv^4/25 - 594*P^2*yv^3/25 + 97011*P^2*yv^2/25 - 32643*P^2*yv/25 + 11061*P^2/100 + 12582*P*yv^4/25 + 534933*P*yv^3/625 - 1464811137*P*yv^2/625000 + 108732861*P*yv/156250 - 138074503*P/2500000 - 864*yv^4/25 - 44262*yv^3/125 + 6725736*yv^2/15625 - 35338107*yv/312500 + 5347579/625000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      have hphi1_lb : (8 * P - 2) ^ 2 / (2 * 2) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (2 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 2) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5)))
      let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
             lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 2) ^ 2 / (2 * 2)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
        calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km6_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv)) = (184*P^3*yv^2/5 - 184*P^3*yv/5 + 48*P^2*yv^3/5 - 288*P^2*yv^2/5 + 48*P^2*yv + 24*P*yv^4/5 + 844*P*yv^3/5 - 66*P*yv^2 - 48*P*yv/5 - 12*yv^4/5 - 2714*yv^3/125 - 865177*yv^2/62500 + 5916971*yv/500000 - 114921/125000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv))
              = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_1]; ring
            _ = (184*P^3*yv^2/5 - 184*P^3*yv/5 + 48*P^2*yv^3/5 - 288*P^2*yv^2/5 + 48*P^2*yv + 24*P*yv^4/5 + 844*P*yv^3/5 - 66*P*yv^2 - 48*P*yv/5 - 12*yv^4/5 - 2714*yv^3/125 - 865177*yv^2/62500 + 5916971*yv/500000 - 114921/125000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km6_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv)) = (-1953*P^4*yv^2/100 + 567*P^4*yv/25 - 63*P^4/20 - 279*P^3*yv^3/25 + 38393*P^3*yv^2/200 - 19333*P^3*yv/100 + 501*P^3/40 - 837*P^2*yv^4/25 + 4749*P^2*yv^3/50 - 6459*P^2*yv^2/25 + 41007*P^2*yv/200 - 327*P^2/40 + 3621*P*yv^4/50 + 827623*P*yv^3/2500 - 348025347*P*yv^2/2500000 - 3999117*P*yv/625000 - 1530237*P/500000 - 696*yv^4/25 - 10849*yv^3/1250 - 15691741*yv^2/312500 + 21197479*yv/1250000 - 1324707/2500000 : ℝ) := by
          have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
          calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) * ((1 - yv) * yv))
              = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                  (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1)) -
                (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
                  (4 - 7 / 5) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 5) - ((8 * P - 2) ^ 2 / (2 * 2))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 1) := by dsimp only [f1_0, f1_1]; ring
            _ = (-1953*P^4*yv^2/100 + 567*P^4*yv/25 - 63*P^4/20 - 279*P^3*yv^3/25 + 38393*P^3*yv^2/200 - 19333*P^3*yv/100 + 501*P^3/40 - 837*P^2*yv^4/25 + 4749*P^2*yv^3/50 - 6459*P^2*yv^2/25 + 41007*P^2*yv/200 - 327*P^2/40 + 3621*P*yv^4/50 + 827623*P*yv^3/2500 - 348025347*P*yv^2/2500000 - 3999117*P*yv/625000 - 1530237*P/500000 - 696*yv^4/25 - 10849*yv^3/1250 - 15691741*yv^2/312500 + 21197479*yv/1250000 - 1324707/2500000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km5_comb {lam P yv qhat_k A B phi1_tot : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P))
    (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hPlo : (39 / 200 : ℝ) ≤ P) (hPhi : P ≤ (483 / 1000 : ℝ))
    (hyv_pos : 0 < yv) (hyv_lo : (1 - P) / 5 ≤ yv) (hyv_hi : yv ≤ 161 / 1000) (hyv_le_1P : yv ≤ 1 - P)
    (hqk_def : qhat_k = (1 - lam) * yv + lam * qtM 8 yv)
    (hphi1_nn : 0 ≤ phi1_tot)
    (hphi1_fn : (3 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 3) ^ 2 / 3 ≤ phi1_tot)
    (hL_lt : (qhat_k / yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
        (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 2))) <
      (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
      lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - phi1_tot)) : False := by
  have hDF_pos : (0 : ℝ) < 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2 := by linarith
  have hDF_ne : (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) ≠ 0 := ne_of_gt hDF_pos
  let L0 : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
      (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 2))
  by_cases hP_0 : P ≤ (3 / 8 : ℝ)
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
    let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
    let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - (0 : ℝ))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
        rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
          ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
           lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - (0 : ℝ))) := by dsimp only [f1_0, f1_1]; ring
      rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
      have hlam_phi1 : lam * (0 : ℝ) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
      dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
    have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) =
        (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) + 2 * (P - 161 / 1000)) :=
      lemma8_L0_mul hDF_ne
    have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
    push_cast at hbt_m
    have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
      have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
      calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
        _ = _ := by rw [hqm]
    push_cast at hqs_m
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km5_1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv)) = (3*P^3*yv^2 - 3*P^3*yv + 6*P^2*yv^3 - 16517*P^2*yv^2/1000 + 10517*P^2*yv/1000 + 3*P*yv^4 + 87983*P*yv^3/500 - 56899*P*yv^2/500 + 17577*P*yv/1000 - 339*P/250 - 2517*yv^4/1000 - 21683*yv^3/1000 - 994281*yv^2/125000 + 8489413*yv/1000000 - 175263/250000 : ℝ) := by
        calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv))
            = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
              ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_1]; ring
          _ = (3*P^3*yv^2 - 3*P^3*yv + 6*P^2*yv^3 - 16517*P^2*yv^2/1000 + 10517*P^2*yv/1000 + 3*P*yv^4 + 87983*P*yv^3/500 - 56899*P*yv^2/500 + 17577*P*yv/1000 - 339*P/250 - 2517*yv^4/1000 - 21683*yv^3/1000 - 994281*yv^2/125000 + 8489413*yv/1000000 - 175263/250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
      exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
    have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km5_1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
      have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv)) = (-651*P^4*yv^2/80 + 189*P^4*yv/20 - 21*P^4/16 - 279*P^3*yv^3/40 + 4704189*P^3*yv^2/80000 - 1167321*P^3*yv/20000 + 104619*P^3/16000 - 279*P^2*yv^4/16 + 1563081*P^2*yv^3/40000 - 728213*P^2*yv^2/8000 + 5969573*P^2*yv/80000 - 83721*P^2/16000 + 718881*P*yv^4/16000 + 3257521*P*yv^3/8000 - 726220333*P*yv^2/2500000 + 275089221*P*yv/5000000 - 10076997*P/2000000 - 254217*yv^4/10000 - 1214369*yv^3/80000 - 333404193*yv^2/10000000 + 108938873*yv/10000000 - 3034617/10000000 : ℝ) := by
        have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
        calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv))
            = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
              (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                  (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
                (4 - 7 / 5) *
                  ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - (0 : ℝ)) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
          _ = (-651*P^4*yv^2/80 + 189*P^4*yv/20 - 21*P^4/16 - 279*P^3*yv^3/40 + 4704189*P^3*yv^2/80000 - 1167321*P^3*yv/20000 + 104619*P^3/16000 - 279*P^2*yv^4/16 + 1563081*P^2*yv^3/40000 - 728213*P^2*yv^2/8000 + 5969573*P^2*yv/80000 - 83721*P^2/16000 + 718881*P*yv^4/16000 + 3257521*P*yv^3/8000 - 726220333*P*yv^2/2500000 + 275089221*P*yv/5000000 - 10076997*P/2000000 - 254217*yv^4/10000 - 1214369*yv^3/80000 - 333404193*yv^2/10000000 + 108938873*yv/10000000 - 3034617/10000000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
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
      have hphi1_lb : (8 * P - 3) ^ 2 / (2 * 3) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (3 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 3) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
      let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
             lam * (4 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 3) ^ 2 / (2 * 3)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
      have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km5_2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * (1 - 6 * yv)) = (82*P^3*yv - 41*P^3/3 + 36*P^2*yv^2 - 85399*P^2*yv/500 + 82399*P^2/3000 + 18*P*yv^3 - 20301*P*yv^2/250 + 52289*P*yv/500 - 7623*P/500 - 7551*yv^3/500 + 42789*yv^2/1000 - 18653*yv/1000 + 1224013/500000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * (1 - 6 * yv))
              = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_1]; ring
            _ = (82*P^3*yv - 41*P^3/3 + 36*P^2*yv^2 - 85399*P^2*yv/500 + 82399*P^2/3000 + 18*P*yv^3 - 20301*P*yv^2/250 + 52289*P*yv/500 - 7623*P/500 - 7551*yv^3/500 + 42789*yv^2/1000 - 18653*yv/1000 + 1224013/500000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km5_2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * (1 - 6 * yv) ^ 2) = (-4221*P^4*yv^2/20 + 651*P^4*yv/10 - 399*P^4/80 - 1809*P^3*yv^3/10 - 5140581*P^3*yv^2/20000 + 1261561*P^3*yv/10000 - 3131717*P^3/240000 - 1809*P^2*yv^4/4 - 4638249*P^2*yv^3/10000 + 1129653*P^2*yv^2/500 - 29087537*P^2*yv/40000 + 457019*P^2/7500 + 1474551*P*yv^4/4000 + 201501*P*yv^3/250 - 19739682663*P*yv^2/10000000 + 2886497953*P*yv/5000000 - 454000893*P/10000000 + 22653*yv^4/2500 - 8023887*yv^3/20000 + 473512581*yv^2/1000000 - 77648071*yv/625000 + 47017073/5000000 : ℝ) := by
          calc ((((67 / 10 : ℝ) * P + (1 / (1 - 6 * yv)) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * (1 - 6 * yv) ^ 2)
              = ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) * (1 - 6 * yv) +
                  (4 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - 6 * yv)) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
                ((((67 / 10 : ℝ) * P - 4) * (1 - 6 * yv) + ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (1 - P)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) * (1 - 6 * yv) +
                  (4 - 7 / 5) * (1 - 6 * yv) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3))) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
            _ = (-4221*P^4*yv^2/20 + 651*P^4*yv/10 - 399*P^4/80 - 1809*P^3*yv^3/10 - 5140581*P^3*yv^2/20000 + 1261561*P^3*yv/10000 - 3131717*P^3/240000 - 1809*P^2*yv^4/4 - 4638249*P^2*yv^3/10000 + 1129653*P^2*yv^2/500 - 29087537*P^2*yv/40000 + 457019*P^2/7500 + 1474551*P*yv^4/4000 + 201501*P*yv^3/250 - 19739682663*P*yv^2/10000000 + 2886497953*P*yv/5000000 - 454000893*P/10000000 + 22653*yv^4/2500 - 8023887*yv^3/20000 + 473512581*yv^2/1000000 - 77648071*yv/625000 + 47017073/5000000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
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
      have hphi1_lb : (8 * P - 3) ^ 2 / (2 * 3) ≤ phi1_tot := by
        have h1 := hphi1_fn (by linarith : (3 : ℝ) / 8 ≤ P)
        have hsq : 0 ≤ (8 * P - 3) ^ 2 := sq_nonneg _
        linarith only [h1, hsq]
      have hB_le' : B ≤ ((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) := by rw [← hphi_sl]; exact hB_le
      let f1_0 : ℝ := L0 - (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4)))
      let f1_1 : ℝ := (qMinM 8 yv / yv) * L0 - (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3)))
      have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
        have hbt_eq' : qhat_k / yv = (1 - lam) + lam * (qMinM 8 yv / yv) := by
          rw [← hbt_eq, hqk_def]; exact lemma8_qhat_div (ne_of_gt hyv_pos)
        have hrew : (1 - lam) * f1_0 + lam * f1_1 =
            ((1 - lam) + lam * (qMinM 8 yv / yv)) * L0 -
            ((1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
             lam * (4 - 2 * (1 - P) - 2 * ((qMinM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3)))) := by dsimp only [f1_0, f1_1]; ring
        rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
        have hlam_phi1 : lam * ((8 * P - 3) ^ 2 / (2 * 3)) ≤ lam * phi1_tot := mul_le_mul_of_nonneg_left hphi1_lb hlam0
        dsimp only [L0] at hrew; linarith only [hL_lt, hrew, hlam_phi1]
      have hL0_m : L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) =
          (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) + 2 * (P - 161 / 1000)) :=
        lemma8_L0_mul hDF_ne
      have hbt_m : (qMinM 8 yv / yv) * ((1 - yv) * yv) = (((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
      push_cast at hbt_m
      have hqs_m : (qMinM 8 yv - yv) * ((1 - yv) * yv) = (((((8 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((8 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
        have hqm := lemma8_qMinM_mul (m := 8) h1y_ne
        calc (qMinM 8 yv - yv) * ((1 - yv) * yv) = (qMinM 8 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
          _ = _ := by rw [hqm]
      push_cast at hqs_m
      have hf11 : 0 < f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km5_3_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv)) = (41*P^3*yv^2/3 - 41*P^3*yv/3 + 6*P^2*yv^3 - 100399*P^2*yv^2/3000 + 82399*P^2*yv/3000 + 3*P*yv^4 + 87983*P*yv^3/500 - 52793*P*yv^2/500 + 1873*P*yv/200 - 339*P/250 - 2517*yv^4/1000 - 21683*yv^3/1000 - 2303187*yv^2/250000 + 9747913*yv/1000000 - 175263/250000 : ℝ) := by
          calc f1_1 * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv))
              = ((qMinM 8 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
                ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_1]; ring
            _ = (41*P^3*yv^2/3 - 41*P^3*yv/3 + 6*P^2*yv^3 - 100399*P^2*yv^2/3000 + 82399*P^2*yv/3000 + 3*P*yv^4 + 87983*P*yv^3/500 - 52793*P*yv^2/500 + 1873*P*yv/200 - 339*P/250 - 2517*yv^4/1000 - 21683*yv^3/1000 - 2303187*yv^2/250000 + 9747913*yv/1000000 - 175263/250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hcomb : 0 < (((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
        have hc := PS1D_Wave3B_Certs.cert_d7_km5_3_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
        have hid : ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv)) = (-651*P^4*yv^2/80 + 189*P^4*yv/20 - 21*P^4/16 - 279*P^3*yv^3/40 + 20768567*P^3*yv^2/240000 - 5165963*P^3*yv/60000 + 104619*P^3/16000 - 279*P^2*yv^4/16 + 1563081*P^2*yv^3/40000 - 16211387*P^2*yv^2/120000 + 28485103*P^2*yv/240000 - 83721*P^2/16000 + 718881*P*yv^4/16000 + 3257521*P*yv^3/8000 - 672842333*P*yv^2/2500000 + 168333221*P*yv/5000000 - 10076997*P/2000000 - 254217*yv^4/10000 - 1214369*yv^3/80000 - 366125193*yv^2/10000000 + 141659873*yv/10000000 - 3034617/10000000 : ℝ) := by
          have h32_m : ((3 / 2 : ℝ) / yv) * yv = 3 / 2 := div_mul_cancel₀ _ (ne_of_gt hyv_pos)
          calc ((((67 / 10 : ℝ) * P + (16 - (3 / 2 : ℝ) / yv) * (1 - P)) - 4) * f1_0 + (4 - 7 / 5) * f1_1) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) * ((1 - yv) * yv))
              = (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) +
                  (4 - 7 / 5) * ((qMinM 8 yv / yv) * ((1 - yv) * yv))) *
                  (L0 * (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2)) -
                (((((67 / 10 : ℝ) * P + 16 * (1 - P) - 4) * yv - (((3 / 2 : ℝ) / yv) * yv) * (1 - P)) * (1 - yv)) *
                    (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
                  (4 - 7 / 5) *
                    ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 4) - ((8 * P - 3) ^ 2 / (2 * 3))) * ((1 - yv) * yv) - 2 * ((qMinM 8 yv - yv) * ((1 - yv) * yv)))) *
                  (1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 2) := by dsimp only [f1_0, f1_1]; ring
            _ = (-651*P^4*yv^2/80 + 189*P^4*yv/20 - 21*P^4/16 - 279*P^3*yv^3/40 + 20768567*P^3*yv^2/240000 - 5165963*P^3*yv/60000 + 104619*P^3/16000 - 279*P^2*yv^4/16 + 1563081*P^2*yv^3/40000 - 16211387*P^2*yv^2/120000 + 28485103*P^2*yv/240000 - 83721*P^2/16000 + 718881*P*yv^4/16000 + 3257521*P*yv^3/8000 - 672842333*P*yv^2/2500000 + 168333221*P*yv/5000000 - 10076997*P/2000000 - 254217*yv^4/10000 - 1214369*yv^3/80000 - 366125193*yv^2/10000000 + 141659873*yv/10000000 - 3034617/10000000 : ℝ) := by rw [h32_m, hbt_m, hL0_m, hqs_m]; ring
        exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
      have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le' (by norm_num) hPhi_ge hf11 hcomb
      linarith only [hpos, hmain]


end MathStudio.PS1D_ColumnN3_Exact
